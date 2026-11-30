/* ================================================================
   CAT DIGIT INTELLIGENCE LAB  ·  v1.0
   CAT = Clinton's Automated Trading
   Digit Options research · strategy discovery · simulation · planning · paper / live execution

   Connection route is IDENTICAL to Psychic Winner Manual Pro:
     Deriv OAuth 2.0 (Authorization Code + PKCE) → token exchange (direct or via your TOKEN_PROXY / proxy.js)
     → REST  GET  {REST}/trading/v1/options/accounts
     → REST  POST {REST}/trading/v1/options/accounts/{id}/otp   → data.url
     → WebSocket(data.url)  (single-use OTP, re-issued on every reconnect)

   File layout (one file, two layers):
     1. CatEngine()  — pure quant engine (no DOM). Runs inside a Web Worker for heavy jobs.
     2. App          — connection, market data, payouts, execution, UI.
================================================================ */
"use strict";

/* ---------- CONFIG (sellers edit this block) ---------- */
const CFG = {
    APP_ID: "356M1zGmtJYh68AXTidql",                       // your registered Deriv App ID (= OAuth client_id). Empty = the login card asks for it.
    REDIRECT_URI: "https://gunnsxx.github.io/CAT-Digit-Intelligence-Lab/",                 // "" = this page's own URL. Must match the URL registered with Deriv EXACTLY.
    SCOPE: "trade",                   // space-separated; only scopes your app is registered for
    AUTH_URL: "https://auth.deriv.com/oauth2/auth",
    TOKEN_URL: "https://auth.deriv.com/oauth2/token",
    TOKEN_PROXY: "https://cat-digit-intelligence-lab.clintonpanashejochore.workers.dev/",                  // optional backend that forwards the code exchange (see token-proxy.js)
    REST: "https://api.derivws.com"
};

/*ENGINE-START*/
function CatEngine() {
    "use strict";
    const VERSION = "1.0";

    /* ---------------- math ---------------- */
    const clamp = (v, a, b) => Math.min(b, Math.max(a, v));
    const mean = a => { let s = 0; for (const x of a) s += x; return a.length ? s / a.length : 0; };
    const std = a => { const n = a.length; if (n < 2) return 0; const m = mean(a); let v = 0; for (const x of a) v += (x - m) ** 2; return Math.sqrt(v / (n - 1)); };
    const median = a => { if (!a.length) return 0; const s = Array.from(a).sort((x, y) => x - y), m = s.length >> 1; return s.length % 2 ? s[m] : (s[m - 1] + s[m]) / 2; };
    const quant = (a, p) => { if (!a.length) return 0; const s = Array.from(a).sort((x, y) => x - y); return s[clamp(Math.floor(p * (s.length - 1)), 0, s.length - 1)]; };
    const pc = (v, d = 1) => Number.isFinite(v) ? `${(v * 100).toFixed(d)}%` : "—";
    const sg = (v, d = 1) => Number.isFinite(v) ? `${v >= 0 ? "+" : ""}${(v * 100).toFixed(d)}%` : "—";
    function lgamma(x) {
        const c = [0.99999999999980993, 676.5203681218851, -1259.1392167224028, 771.32342877765313, -176.61502916214059, 12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7];
        if (x < 0.5) return Math.log(Math.PI / Math.abs(Math.sin(Math.PI * x))) - lgamma(1 - x);
        x -= 1; let a = c[0]; const t = x + 7.5;
        for (let i = 1; i < 9; i++) a += c[i] / (x + i);
        return 0.5 * Math.log(2 * Math.PI) + (x + 0.5) * Math.log(t) - t + Math.log(a);
    }
    function gammaP(s, x) {                                   // regularised lower incomplete gamma
        if (x <= 0) return 0;
        if (x < s + 1) {
            let sum = 1 / s, del = sum, ap = s;
            for (let n = 0; n < 1000; n++) { ap++; del *= x / ap; sum += del; if (Math.abs(del) < Math.abs(sum) * 1e-13) break; }
            return sum * Math.exp(-x + s * Math.log(x) - lgamma(s));
        }
        let b = x + 1 - s, c = 1e300, d = 1 / b, h = d;
        for (let i = 1; i < 1000; i++) {
            const an = -i * (i - s); b += 2; d = an * d + b; if (Math.abs(d) < 1e-300) d = 1e-300;
            c = b + an / c; if (Math.abs(c) < 1e-300) c = 1e-300; d = 1 / d; const del = d * c; h *= del; if (Math.abs(del - 1) < 1e-13) break;
        }
        return 1 - Math.exp(-x + s * Math.log(x) - lgamma(s)) * h;
    }
    const chi2Sf = (x, k) => clamp(1 - gammaP(k / 2, x / 2), 0, 1);
    const erf = x => { const s = Math.sign(x); x = Math.abs(x); const t = 1 / (1 + 0.3275911 * x); return s * (1 - (((((1.061405429 * t - 1.453152027) * t) + 1.421413741) * t - 0.284496736) * t + 0.254829592) * t * Math.exp(-x * x)); };
    const Phi = z => 0.5 * (1 + erf(z / Math.SQRT2));
    function binomSf(k, n, p) {                               // P(X >= k), X ~ Bin(n, p)
        if (k <= 0) return 1; if (k > n) return 0;
        p = clamp(p, 1e-12, 1 - 1e-12);
        const lp = Math.log(p), lq = Math.log(1 - p), base = lgamma(n + 1); let s = 0;
        for (let i = k; i <= n; i++) { const t = base - lgamma(i + 1) - lgamma(n - i + 1) + i * lp + (n - i) * lq; if (t > -745) s += Math.exp(t); }
        return clamp(s, 0, 1);
    }
    function wilson(w, n, z = 1.96) {
        if (!n) return [0, 1];
        const p = w / n, d = 1 + z * z / n, c = (p + z * z / (2 * n)) / d, h = z * Math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d;
        return [clamp(c - h, 0, 1), clamp(c + h, 0, 1)];
    }
    function rng(seed) { let a = (seed >>> 0) || 1; return () => { a |= 0; a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }
    function gauss(R) { let u = 0, v = 0; while (!u) u = R(); while (!v) v = R(); return Math.sqrt(-2 * Math.log(u)) * Math.cos(2 * Math.PI * v); }

    /* ---------------- contract registry (add a contract here — nothing else changes) ---------------- */
    const R09 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9];
    const CONTRACTS = {
        DIGITMATCH: { short: "MATCH", barriers: R09, win: (d, b) => d === b, p0: () => 0.1, text: b => `final digit equals ${b}` },
        DIGITDIFF: { short: "DIFF", barriers: R09, win: (d, b) => d !== b, p0: () => 0.9, text: b => `final digit is not ${b}` },
        DIGITOVER: { short: "OVER", barriers: [0, 1, 2, 3, 4, 5, 6, 7, 8], win: (d, b) => d > b, p0: b => (9 - b) / 10, text: b => `final digit is greater than ${b}` },
        DIGITUNDER: { short: "UNDER", barriers: [1, 2, 3, 4, 5, 6, 7, 8, 9], win: (d, b) => d < b, p0: b => b / 10, text: b => `final digit is less than ${b}` },
        DIGITODD: { short: "ODD", barriers: [null], win: d => d % 2 === 1, p0: () => 0.5, text: () => "final digit is odd", experimental: true },
        DIGITEVEN: { short: "EVEN", barriers: [null], win: d => d % 2 === 0, p0: () => 0.5, text: () => "final digit is even", experimental: true }
    };
    const cLabel = (c, b) => `${CONTRACTS[c] ? CONTRACTS[c].short : c}${b == null || b === "" ? "" : " " + b}`;
    const estRatio = (c, b, margin = 0.04) => (1 - margin) / CONTRACTS[c].p0(b);
    function targets(o = {}) {
        const out = [];
        for (const c of Object.keys(CONTRACTS)) {
            const C = CONTRACTS[c];
            if (C.experimental && !o.experimental) continue;
            if (o.contract && o.contract !== c) continue;
            for (const b of C.barriers) { if (o.barrier != null && o.barrier !== "" && b !== Number(o.barrier)) continue; out.push([c, b]); }
        }
        return out;
    }
    const REG = ["NEUTRAL", "WEAK_UP", "STRONG_UP", "WEAK_DOWN", "STRONG_DOWN", "CONSOLIDATION", "BREAKOUT", "REVERSAL"];
    const FEAT = {
        always: { label: "Fixed entry", tag: "FIXED" }, dist: { label: "Distribution", tag: "DISTRIBUTION" }, trans: { label: "Transition", tag: "TRANSITION" },
        seq: { label: "Sequence", tag: "SEQUENCE" }, trend: { label: "Trend", tag: "TREND" }, mom: { label: "Momentum", tag: "MOMENTUM" },
        vol: { label: "Volatility", tag: "VOLATILITY" }, streak: { label: "Streak", tag: "STREAK" }, gap: { label: "Digit gap", tag: "GAP" },
        regime: { label: "Regime", tag: "REGIME" }, digit: { label: "Current digit", tag: "DIGIT" }
    };
    const MART_MODES = ["OFF", "IMMEDIATE_NEXT_TICK", "SKIP_ONE", "NEXT_VALID_SIGNAL", "REGIME_RESET"];
    const WARM = 20;

    /* ---------------- deterministic digit extraction ---------------- */
    function decimalsOf(v) {
        const s = String(v);
        if (/e/i.test(s)) { const [m, e] = s.split(/e/i); return Math.max(0, (m.split(".")[1] || "").length - Number(e)); }
        return (s.split(".")[1] || "").length;
    }
    function inferDec(vals) { let m = 0; const N = Math.min(vals.length, 500); for (let i = vals.length - N; i < vals.length; i++) m = Math.max(m, decimalsOf(vals[i])); return Math.min(m, 8); }
    // integer arithmetic on the instrument's real precision: JSON drops trailing zeros (123.40 → 123.4), so string tricks are wrong
    function digitOf(q, dec) { if (!Number.isFinite(q)) return -1; return Math.round(Math.abs(q) * Math.pow(10, dec)) % 10; }
    function mkDS(sym, q, e, dec) {
        const n = q.length, Q = new Float64Array(n), Ep = new Float64Array(n), D = new Uint8Array(n);
        for (let i = 0; i < n; i++) { Q[i] = Number(q[i]); Ep[i] = Number(e[i]); D[i] = digitOf(Q[i], dec); }
        return { sym, dec, n, q: Q, e: Ep, d: D };
    }
    const sliceDS = (ds, a, b = ds.n) => ({ sym: ds.sym, dec: ds.dec, n: b - a, q: ds.q.slice(a, b), e: ds.e.slice(a, b), d: ds.d.slice(a, b) });

    /* ---------------- digit distribution ---------------- */
    function digitStats(d) {
        const n = d.length, c = new Array(10).fill(0);
        for (const x of d) c[x]++;
        const e = n / 10, sd = Math.sqrt(n * 0.09) || 1, pct = c.map(v => (n ? v / n : 0));
        let chi = 0; for (let k = 0; k < 10; k++) chi += e ? (c[k] - e) ** 2 / e : 0;
        let H = 0; pct.forEach(p => { if (p > 0) H -= p * Math.log2(p); });
        const rN = Math.max(10, Math.round(n * 0.25)), rc = new Array(10).fill(0), oc = new Array(10).fill(0);
        for (let i = 0; i < n; i++) (i >= n - rN ? rc : oc)[d[i]]++;
        const oN = Math.max(1, n - rN), accel = rc.map((v, k) => v / Math.min(rN, n) - oc[k] / oN);
        const K = n >= 100 ? 5 : n >= 40 ? 2 : 1, chunk = Math.floor(n / K), sl = [];
        for (let k = 0; k < K; k++) { const cc = new Array(10).fill(0); for (let i = k * chunk; i < (k + 1) * chunk; i++) cc[d[i]]++; sl.push(cc.map(v => v / Math.max(1, chunk))); }
        const sdev = Array.from({ length: 10 }, (_, k) => std(sl.map(x => x[k])));
        const stab = K > 1 ? clamp(1 - mean(sdev) / 0.1, 0, 1) : null;
        const zc = 2.807;                                    // two-sided 5% with a Bonferroni correction across 10 digits
        const z = c.map(v => (v - e) / sd), p = z.map(x => 2 * (1 - Phi(Math.abs(x))));
        const status = z.map((x, k) => (Math.abs(x) >= zc ? "SUPPORTED" : Math.abs(pct[k] - 0.1) >= 0.02 || Math.abs(x) >= 1.645 ? "OBSERVED" : "NEUTRAL"));
        const role = z.map((x, k) => (pct[k] > 0.1 && x >= 1 ? "DOMINANT" : pct[k] < 0.1 && x <= -1 ? "RARE" : "NEUTRAL"));
        const trend = accel.map(a => (a > 0.03 ? "ACCELERATING" : a < -0.03 ? "DECLINING" : "STEADY"));
        const S = Math.min(12, Math.max(2, Math.floor(n / 10))), heat = [], hs = Math.floor(n / S);
        for (let k = 0; k < S && hs > 0; k++) { const cc = new Array(10).fill(0); for (let i = k * hs; i < (k + 1) * hs; i++) cc[d[i]]++; heat.push(cc.map(v => v / hs)); }
        const conc = pct.reduce((s, x) => s + x * x, 0) * 10;
        const order = R09.slice().sort((a, b) => c[b] - c[a]);
        return {
            n, counts: c, pct, dev: pct.map(x => x - 0.1), z, p, status, role, trend, accel, chi, chiP: n ? chi2Sf(chi, 9) : 1, ent: H / Math.log2(10), conc, stab, heat, zc,
            dominant: order.filter(k => role[k] === "DOMINANT"), rare: order.slice().reverse().filter(k => role[k] === "RARE"), order
        };
    }
    function transitions(d) {
        const M = Array.from({ length: 10 }, () => new Array(10).fill(0)), row = new Array(10).fill(0), col = new Array(10).fill(0);
        let N = 0;
        for (let i = 1; i < d.length; i++) { M[d[i - 1]][d[i]]++; row[d[i - 1]]++; col[d[i]]++; N++; }
        let chi = 0, diag = 0; const cells = [];
        for (let a = 0; a < 10; a++) {
            diag += M[a][a];
            for (let b = 0; b < 10; b++) {
                const E = N ? row[a] * col[b] / N : 0; if (E > 0) chi += (M[a][b] - E) ** 2 / E;
                if (row[a] >= 5) cells.push({ a, b, c: M[a][b], p: M[a][b] / row[a], z: (M[a][b] - row[a] * 0.1) / Math.sqrt(row[a] * 0.09) });
            }
        }
        cells.sort((x, y) => Math.abs(y.z) - Math.abs(x.z));
        return { M, P: M.map((r, a) => r.map(v => (row[a] ? v / row[a] : 0))), row, N, chi, p: N > 50 ? chi2Sf(chi, 81) : 1, diag: N ? diag / N : 0, top: cells.slice(0, 8) };
    }
    function seqStats(d) {
        const n = d.length, grams = {};
        [2, 3, 4].forEach(k => {
            if (n < (k === 4 ? 1000 : k === 3 ? 200 : 30)) return;
            const m = new Map();
            for (let i = k - 1; i < n; i++) { let key = ""; for (let j = i - k + 1; j <= i; j++) key += d[j]; m.set(key, (m.get(key) || 0) + 1); }
            const N = n - k + 1, e = N / 10 ** k;
            grams[k] = { N, e, distinct: m.size, top: [...m].sort((a, b) => b[1] - a[1]).slice(0, 10).map(([p, c]) => ({ p, c, e, z: (c - e) / Math.sqrt(e) })) };
        });
        let rep = 0, alt = 0, asc = 0, desc = 0, rep2 = 0, rep2n = 0, maxRun = 1, run = 1;
        for (let i = 1; i < n; i++) {
            if (d[i] === d[i - 1]) { rep++; run++; maxRun = Math.max(maxRun, run); } else run = 1;
            if (i >= 2) {
                if (d[i] === d[i - 2] && d[i] !== d[i - 1]) alt++;
                if (d[i] - d[i - 1] === 1 && d[i - 1] - d[i - 2] === 1) asc++;
                if (d[i - 1] - d[i] === 1 && d[i - 2] - d[i - 1] === 1) desc++;
                if (d[i - 1] === d[i - 2]) { rep2n++; if (d[i] === d[i - 1]) rep2++; }
            }
        }
        const z = (o, e, p) => (e > 0 ? (o - e) / Math.sqrt(e * (1 - p)) : 0);
        return {
            grams, maxRun,
            repeat: { o: rep, e: (n - 1) * 0.1, z: z(rep, (n - 1) * 0.1, 0.1) },
            alternate: { o: alt, e: Math.max(0, n - 2) * 0.09, z: z(alt, Math.max(0, n - 2) * 0.09, 0.09) },
            ascending: { o: asc, e: Math.max(0, n - 2) * 0.008, z: z(asc, Math.max(0, n - 2) * 0.008, 0.008) },
            descending: { o: desc, e: Math.max(0, n - 2) * 0.008, z: z(desc, Math.max(0, n - 2) * 0.008, 0.008) },
            postRepeat: { n: rep2n, p: rep2n ? rep2 / rep2n : 0 }
        };
    }
    function findPattern(d, pat) {
        const p = String(pat).replace(/[^0-9]/g, ""), L = p.length, next = new Array(10).fill(0);
        if (!L) return null;
        let c = 0;
        for (let i = L - 1; i < d.length; i++) {
            let ok = true; for (let j = 0; j < L; j++) if (d[i - L + 1 + j] !== Number(p[j])) { ok = false; break; }
            if (ok) { c++; if (i + 1 < d.length) next[d[i + 1]]++; }
        }
        const N = Math.max(0, d.length - L + 1), e = N / 10 ** L, nn = next.reduce((s, x) => s + x, 0);
        return { pat: p, c, e, z: e > 0 ? (c - e) / Math.sqrt(e) : 0, next, nextN: nn, nextP: next.map(x => (nn ? x / nn : 0)) };
    }
    function gapStats(d) {
        const n = d.length;
        return R09.map(k => {
            const gs = []; let last = -1;
            for (let i = 0; i < n; i++) if (d[i] === k) { if (last >= 0) gs.push(i - last); last = i; }
            const cur = last < 0 ? n : n - 1 - last;
            return { k, cur, avg: gs.length ? mean(gs) : null, med: gs.length ? median(gs) : null, min: gs.length ? Math.min(...gs) : null, max: gs.length ? Math.max(...gs) : null, recent: gs.slice(-6), pLong: Math.pow(0.9, cur), seen: last >= 0 };
        });
    }
    function streakStats(d) {
        const n = d.length;
        const mk = (name, f) => {
            let cur = 0, max = 0, runs = [], c = 0, tot = 0, cont = 0;
            for (let i = 0; i < n; i++) {
                if (f(d[i])) { c++; max = Math.max(max, c); } else { if (c) runs.push(c); c = 0; }
                if (i >= 3 && f(d[i - 1]) && f(d[i - 2]) && f(d[i - 3])) { tot++; if (f(d[i])) cont++; }
            }
            cur = c; if (c) runs.push(c);
            return { name, cur, max, avg: runs.length ? mean(runs) : 0, after3: tot, cont: tot ? cont / tot : null };
        };
        return [mk("HIGH (5–9)", x => x >= 5), mk("LOW (0–4)", x => x < 5), mk("ODD", x => x % 2 === 1), mk("EVEN", x => x % 2 === 0)];
    }

    /* ---------------- tick features (causal: index i only ever uses ticks 0..i) ---------------- */
    function buildBase(ds) {
        if (ds._base) return ds._base;
        const q = ds.q, n = ds.n, sig = new Float64Array(n), trend = new Float64Array(n), mom = new Float64Array(n), volR = new Float64Array(n).fill(1), reg = new Uint8Array(n), rngZ = new Float64Array(n);
        let s20 = 0, ss20 = 0, s100 = 0, ss100 = 0;
        const dif = i => q[i] - q[i - 1];
        for (let i = 1; i < n; i++) {
            const x = dif(i); s20 += x; ss20 += x * x; s100 += x; ss100 += x * x;
            if (i > 20) { const y = dif(i - 20); s20 -= y; ss20 -= y * y; }
            if (i > 100) { const y = dif(i - 100); s100 -= y; ss100 -= y * y; }
            const a = Math.min(i, 20), b = Math.min(i, 100);
            const v20 = a > 1 ? Math.max(0, (ss20 - s20 * s20 / a) / (a - 1)) : 0, v100 = b > 1 ? Math.max(0, (ss100 - s100 * s100 / b) / (b - 1)) : 0;
            const d20 = Math.sqrt(v20), d100 = Math.sqrt(v100);
            sig[i] = d100 || d20 || 1e-9; volR[i] = d100 > 0 ? d20 / d100 : 1;
        }
        sig[0] = sig[1] || 1e-9;
        const M = 20, xm = (M - 1) / 2; let sxx = 0; for (let k = 0; k < M; k++) sxx += (k - xm) ** 2;
        for (let i = M - 1; i < n; i++) {
            let sxy = 0; for (let k = 0; k < M; k++) sxy += (k - xm) * q[i - M + 1 + k];
            trend[i] = (sxy / sxx) * (M - 1) / (sig[i] * Math.sqrt(M - 1));
        }
        for (let i = 10; i < n; i++) mom[i] = (q[i] - q[i - 10]) / (sig[i] * Math.sqrt(10));
        for (let i = 0; i < n; i++) {
            const t = trend[i], m = mom[i];
            let code = 0;
            if (i >= 50) {
                let hi = -Infinity, lo = Infinity; for (let j = i - 50; j < i; j++) { if (q[j] > hi) hi = q[j]; if (q[j] < lo) lo = q[j]; }
                rngZ[i] = (hi - lo) / (sig[i] * Math.sqrt(50));
                const brk = q[i] > hi || q[i] < lo;
                if (brk && Math.abs(m) >= 1.5) code = 6;
                else if (Math.sign(t) !== Math.sign(m) && Math.abs(t) >= 1.2 && Math.abs(m) >= 1.2) code = 7;
                else if (t >= 2) code = 2; else if (t >= 0.8) code = 1; else if (t <= -2) code = 4; else if (t <= -0.8) code = 3;
                else if (rngZ[i] < 1.6 && Math.abs(t) < 0.5) code = 5;
            } else if (i >= M) { code = t >= 2 ? 2 : t >= 0.8 ? 1 : t <= -2 ? 4 : t <= -0.8 ? 3 : 0; }
            reg[i] = code;
        }
        ds._base = { sig, trend, mom, volR, reg, rngZ };
        return ds._base;
    }
    function buildCF(ds, c, b, o = {}) {
        const key = `${c}|${b}`; ds._cf = ds._cf || {};
        if (ds._cf[key]) return ds._cf[key];
        const C = CONTRACTS[c], d = ds.d, n = ds.n, p0 = C.p0(b), sp = Math.sqrt(p0 * (1 - p0));
        const W = new Uint8Array(n); for (let i = 0; i < n; i++) W[i] = C.win(d[i], b) ? 1 : 0;
        const dist = {};
        [25, 50, 100].forEach(w => {
            const z = new Float32Array(n); let s = 0;
            for (let i = 0; i < n; i++) { s += W[i]; if (i >= w) s -= W[i - w]; const m = Math.min(i + 1, w); z[i] = (s / m - p0) / (sp / Math.sqrt(m)); }
            dist[w] = z;
        });
        const L = o.transL || 1000, tMin = o.transMin || 12, sMin = o.seqMin || 8;
        const trans = new Float32Array(n).fill(NaN), seq = new Float32Array(n).fill(NaN);
        const tc = new Float64Array(10), tw = new Float64Array(10), sc = new Float64Array(100), sw = new Float64Array(100);
        for (let i = 0; i < n; i++) {
            if (i >= 1) { tc[d[i - 1]]++; tw[d[i - 1]] += W[i]; }
            if (i >= 2) { const k = d[i - 2] * 10 + d[i - 1]; sc[k]++; sw[k] += W[i]; }
            const r = i - L;                                  // rolling window of transitions (r = transition index leaving)
            if (r >= 1) { tc[d[r - 1]]--; tw[d[r - 1]] -= W[r]; }
            if (r >= 2) { const k = d[r - 2] * 10 + d[r - 1]; sc[k]--; sw[k] -= W[r]; }
            const a = d[i]; if (tc[a] >= tMin) trans[i] = (tw[a] / tc[a] - p0) / (sp / Math.sqrt(tc[a]));
            if (i >= 1) { const k = d[i - 1] * 10 + d[i]; if (sc[k] >= sMin) seq[i] = (sw[k] / sc[k] - p0) / (sp / Math.sqrt(sc[k])); }
        }
        const lossRun = new Uint16Array(n), winRun = new Uint16Array(n), gap = new Float32Array(n);
        const mm = c === "DIGITMATCH" || c === "DIGITDIFF"; let lr = 0, wr = 0, g = 0;
        for (let i = 0; i < n; i++) {
            if (W[i]) { wr++; lr = 0; } else { lr++; wr = 0; }
            lossRun[i] = Math.min(lr, 65535); winRun[i] = Math.min(wr, 65535);
            if (mm) { if (d[i] === b) g = 0; else g++; gap[i] = g / 10; } else gap[i] = lr;
        }
        return (ds._cf[key] = { W, dist, trans, seq, lossRun, winRun, gap, p0 });
    }

    /* ---------------- strategy conditions ---------------- */
    function condVal(c, i, F, CF) {
        switch (c.f) {
            case "dist": return CF.dist[c.w || 50][i];
            case "trans": return CF.trans[i];
            case "seq": return CF.seq[i];
            case "trend": return F.trend[i];
            case "mom": return F.mom[i];
            case "vol": return F.volR[i];
            case "streak": return c.side === "win" ? CF.winRun[i] : CF.lossRun[i];
            case "gap": return CF.gap[i];
            default: return NaN;
        }
    }
    function condPass(c, i, F, CF, d) {
        if (c.f === "always") return true;
        if (c.f === "regime") return c.in.indexOf(F.reg[i]) >= 0;
        if (c.f === "digit") return c.in.indexOf(d[i]) >= 0;
        const v = condVal(c, i, F, CF);
        if (v !== v) return false;
        switch (c.op) {
            case ">=": return v >= c.t; case "<=": return v <= c.t;
            case "abs>=": return Math.abs(v) >= c.t; case "abs<=": return Math.abs(v) <= c.t;
            default: return false;
        }
    }
    const fT = t => (t >= 0 ? "+" : "") + Number(t).toFixed(2).replace(/\.?0+$/, "");
    function condText(c, contract, b) {
        const lab = cLabel(contract, b);
        switch (c.f) {
            case "always": return "Every free tick (fixed entry, no filter)";
            case "dist": return c.op === "<="
                ? `${lab} hit-rate over the last ${c.w || 50} ticks is ≤ baseline ${fT(c.t)}σ (cold)`
                : `${lab} hit-rate over the last ${c.w || 50} ticks is ≥ baseline ${fT(c.t)}σ (hot)`;
            case "trans": return `After the current digit, the historical ${lab} rate is ${c.op === "<=" ? "≤" : "≥"} baseline ${fT(c.t)}σ`;
            case "seq": return `After the current 2-digit sequence, the historical ${lab} rate is ${c.op === "<=" ? "≤" : "≥"} baseline ${fT(c.t)}σ`;
            case "trend": return c.op === "abs>=" ? `Price is trending: |trend z| ≥ ${c.t}` : c.op === "abs<=" ? `Price is flat: |trend z| ≤ ${c.t}` : c.op === ">=" ? `Uptrend: trend z ≥ ${c.t}` : `Downtrend: trend z ≤ ${c.t}`;
            case "mom": return `Momentum z ${c.op} ${c.t}`;
            case "vol": return c.op === "<=" ? `Calm volatility: short/long σ ratio ≤ ${c.t}` : `Active volatility: short/long σ ratio ≥ ${c.t}`;
            case "streak": return `At least ${c.t} consecutive ${lab} ${c.side === "win" ? "hits" : "misses"} just happened`;
            case "gap": return (contract === "DIGITMATCH" || contract === "DIGITDIFF") ? `Digit ${b} has been absent for ≥ ${Math.round(c.t * 10)} ticks` : `At least ${c.t} consecutive misses`;
            case "regime": return `Market regime is ${c.in.map(x => REG[x]).join(" / ")}`;
            case "digit": return `Current digit is ${c.in.join(", ")}`;
            default: return c.f;
        }
    }
    function condShort(c) {
        switch (c.f) {
            case "always": return "Fixed";
            case "dist": return `Dist${c.w && c.w !== 50 ? c.w : ""}${c.op === "<=" ? "≤" : "≥"}${fT(c.t)}σ`;
            case "trans": return `Trans≥${fT(c.t)}σ`;
            case "seq": return `Seq≥${fT(c.t)}σ`;
            case "trend": return c.op === "abs>=" ? `|Trend|≥${c.t}` : c.op === "abs<=" ? `Flat≤${c.t}` : c.op === ">=" ? `Trend↑${c.t}` : `Trend↓${c.t}`;
            case "mom": return `Mom${c.op}${c.t}`;
            case "vol": return c.op === "<=" ? `CalmVol≤${c.t}` : `ActiveVol≥${c.t}`;
            case "streak": return `After${c.t}${c.side === "win" ? "W" : "L"}`;
            case "gap": return `Gap≥${Math.round(c.t * 10)}t`;
            case "regime": return `Regime:${c.in.map(x => REG[x].replace("_", "")).join("/")}`;
            case "digit": return `Digit∈{${c.in.join(",")}}`;
            default: return c.f;
        }
    }
    function mkStrat(c, b, conds, ver = 1) {
        const tags = [...new Set(conds.map(x => FEAT[x.f].tag))], fam = tags.join("_");
        return { id: `${CONTRACTS[c].short}${b == null ? "" : b}_${fam}_V${ver}`, contract: c, barrier: b, conds, name: conds.map(condShort).join(" + "), fam };
    }
    /* Strategy Factory: controlled feature combinations and parameter grids — not a combinatorial explosion */
    function factory(c, b, depth = "full") {
        const full = depth === "full", out = [], cnt = {};
        const add = conds => { const tags = [...new Set(conds.map(x => FEAT[x.f].tag))].join("_"); cnt[tags] = (cnt[tags] || 0) + 1; out.push(mkStrat(c, b, conds, cnt[tags])); };
        const D = t => ({ f: "dist", w: 50, op: ">=", t, step: 0.25 }), Dc = t => ({ f: "dist", w: 50, op: "<=", t, step: 0.25 });
        const TR = t => ({ f: "trans", op: ">=", t, step: 0.25 }), SQ = t => ({ f: "seq", op: ">=", t, step: 0.25 });
        const TA = t => ({ f: "trend", op: "abs>=", t, step: 0.25 }), VC = t => ({ f: "vol", op: "<=", t, step: 0.05 });
        add([{ f: "always" }]);
        (full ? [0.5, 1, 1.5, 2] : [1, 1.5]).forEach(t => add([D(t)]));
        (full ? [-1, -1.5, -2] : [-1.5]).forEach(t => add([Dc(t)]));
        if (full) { add([{ f: "dist", w: 25, op: ">=", t: 1.5, step: 0.25 }]); add([{ f: "dist", w: 100, op: ">=", t: 1, step: 0.25 }]); }
        (full ? [0.5, 1, 1.5, 2] : [1, 1.5]).forEach(t => add([TR(t)]));
        (full ? [1, 1.5] : [1.5]).forEach(t => add([SQ(t)]));
        add([{ f: "trend", op: ">=", t: 1, step: 0.25 }]); add([{ f: "trend", op: "<=", t: -1, step: 0.25 }]); add([{ f: "trend", op: "abs<=", t: 0.5, step: 0.25 }]);
        if (full) add([TA(1.5)]);
        add([VC(0.85)]); add([{ f: "vol", op: ">=", t: 1.2, step: 0.05 }]);
        add([{ f: "streak", side: "loss", op: ">=", t: 2, step: 1 }]);
        if (full) { add([{ f: "streak", side: "loss", op: ">=", t: 3, step: 1 }]); add([{ f: "streak", side: "win", op: ">=", t: 3, step: 1 }]); }
        if (c === "DIGITMATCH" || c === "DIGITDIFF") { add([{ f: "gap", op: ">=", t: 2, step: 0.5 }]); if (full) add([{ f: "gap", op: ">=", t: 3, step: 0.5 }]); add([{ f: "digit", in: [b] }]); }
        add([{ f: "regime", in: [1, 2] }]); add([{ f: "regime", in: [3, 4] }]); if (full) add([{ f: "regime", in: [0, 5] }]);
        add([D(1), TA(1)]); add([D(1), TR(1)]); add([TR(1), TA(1)]); add([D(1), VC(1)]);
        if (full) { add([TR(1), SQ(1)]); add([D(1), { f: "streak", side: "loss", op: ">=", t: 2, step: 1 }]); add([TA(1), VC(1)]); }
        add([D(1), TA(1), TR(1)]);
        if (full) { add([D(1), TR(1), VC(1)]); add([D(1), TA(1), TR(1), VC(1)]); }
        return out;
    }

    /* ---------------- event-driven simulator ---------------- */
    function segments(n, o = {}) {
        const warm = o.warm || WARM, W = Math.min(o.window || n, n);
        if (o.holdout !== false && W < n && n - W >= 200 + warm) return { mode: "HOLDOUT", warm, train: [n - W, n], val: null, oos: [warm, n - W] };
        const L = n - warm, a = warm + Math.floor(L * 0.6), b = warm + Math.floor(L * 0.8);
        return { mode: "SPLIT", warm, train: [warm, a], val: [a, b], oos: [b, n] };
    }
    function martStake(m, base, r, k, cyc) {
        if (!m || k <= 0) return base;
        const s = m.auto ? (cyc + base * (r - 1)) / (r - 1) : base * Math.pow(m.mult || 2, k);
        return Math.round(s * 100) / 100;
    }
    function mkRatio(cfg) {
        return (c, b) => {
            const v = cfg.payouts && cfg.payouts[`${c}|${b == null ? "" : b}`];
            return v && v > 1 ? { r: v, src: "live" } : { r: estRatio(c, b, cfg.margin == null ? 0.04 : cfg.margin), src: "estimate" };
        };
    }
    /* At tick i a strategy sees ticks 0..i only. A trade taken at i settles on tick i+settle (entry spot = next tick). */
    function simulate(ds, s, o) {
        const F = buildBase(ds), CF = buildCF(ds, s.contract, s.barrier, o), d = ds.d, n = ds.n, W = CF.W, conds = s.conds;
        const settle = Math.max(1, o.settle || 2), S = o.segs || segments(n, o), warm = S.warm, end = n - settle;
        const m = o.mart && o.mart.mode && o.mart.mode !== "OFF" && (o.mart.steps || 0) > 0 ? o.mart : null;
        const r = o.r, base = o.stake || 1, cd = o.cooldown || 0, rec = o.record !== false;
        const T = []; let free = warm, opp = 0, k = 0, cyc = 0, pend = false, lossJ = -1, lossReg = -1, regCh = false, net = 0, fails = 0, cycles = 0, maxCyc = 0, exhaust = false, abandoned = 0;
        const segOf = i => (i >= S.train[0] && i < S.train[1] ? "train" : S.val && i >= S.val[0] && i < S.val[1] ? "val" : i >= S.oos[0] && i < S.oos[1] ? "oos" : "");
        for (let i = warm; i < end; i++) {
            let pass = true;
            for (let c = 0; c < conds.length; c++) if (!condPass(conds[c], i, F, CF, d)) { pass = false; break; }
            if (pass) opp++;
            if (i < free) continue;
            if (pend && !regCh && F.reg[i] !== lossReg) regCh = true;
            let go = false, why = "signal";
            if (pend && m) {
                const md = m.mode;
                if (md === "IMMEDIATE_NEXT_TICK") { go = true; why = "recovery · next tick"; }
                else if (md === "SKIP_ONE") { if (i > lossJ) { go = true; why = "recovery · skipped one tick"; } }
                else if (md === "NEXT_VALID_SIGNAL") { if (pass) { go = true; why = "recovery · next valid signal"; } }
                else if (md === "REGIME_RESET") { if (regCh && pass) { go = true; why = "recovery · after regime reset"; } }
            } else if (pass) go = true;
            if (!go) continue;
            let st = pend && m ? martStake(m, base, r, k, cyc) : base;
            if (pend && m && ((m.maxStake && st > m.maxStake) || (m.maxCycleLoss && cyc + st > m.maxCycleLoss))) {
                abandoned++; fails++; pend = false; k = 0; cyc = 0; st = base;
                if (!pass) continue;
                why = "signal (recovery abandoned at cap)";
            }
            if (k === 0) cycles++;
            const j = i + settle, win = W[j] === 1, pnl = win ? st * (r - 1) : -st;
            net += pnl; maxCyc = Math.max(maxCyc, cyc + st);
            T.push(rec ? { i, j, ed: d[i], xd: d[j], win, st, pnl: Math.round(pnl * 1e4) / 1e4, step: k, seg: segOf(i), why, reg: F.reg[i] } : { i, win, st, pnl, step: k, seg: segOf(i) });
            if (win) { k = 0; cyc = 0; pend = false; }
            else {
                cyc += st;
                if (m && k < m.steps) { k++; pend = true; lossJ = j; lossReg = F.reg[j]; regCh = false; }
                else { if (m) fails++; k = 0; cyc = 0; pend = false; }
            }
            free = j + cd;
            if (o.maxLoss && net <= -o.maxLoss) { exhaust = true; break; }
        }
        return { trades: T, opp, ticks: Math.max(0, end - warm), fails, cycles, maxCyc, exhaust, net, abandoned };
    }
    function metrics(T, r, p0) {
        const n = T.length;
        let w = 0, gp = 0, gl = 0, net = 0, stk = 0, eq = 0, pk = 0, mdd = 0, ddSum = 0, ddN = 0, cur = 0, ls = 0, ws = 0, mls = 0, mws = 0, lsSum = 0, lsN = 0, maxSt = 0;
        for (const t of T) {
            if (t.win) { w++; gp += t.pnl; ws++; if (ls) { lsSum += ls; lsN++; } ls = 0; if (ws > mws) mws = ws; }
            else { gl -= t.pnl; ls++; ws = 0; if (ls > mls) mls = ls; }
            net += t.pnl; stk += t.st; if (t.st > maxSt) maxSt = t.st; eq += t.pnl;
            if (eq > pk) { if (cur > 0) { ddSum += cur; ddN++; } pk = eq; cur = 0; }
            else { cur = Math.max(cur, pk - eq); if (pk - eq > mdd) mdd = pk - eq; }
        }
        if (ls) { lsSum += ls; lsN++; } if (cur > 0) { ddSum += cur; ddN++; }
        const wr = n ? w / n : 0, wi = wilson(w, n);
        return {
            n, w, l: n - w, wr, lr: n ? 1 - wr : 0, gp, gl, net, pf: gl > 0 ? gp / gl : gp > 0 ? 99 : 0, ev: n ? net / n : 0, roi: stk ? net / stk : 0,
            evUnit: n ? wr * r - 1 : 0, avgW: w ? gp / w : 0, avgL: n - w ? gl / (n - w) : 0, maxDD: mdd, avgDD: ddN ? ddSum / ddN : 0,
            maxLS: mls, avgLS: lsN ? lsSum / lsN : 0, maxWS: mws, wrLo: wi[0], wrHi: wi[1], evLo: wi[0] * r - 1, evHi: wi[1] * r - 1,
            pval: n ? binomSf(w, n, p0) : 1, pbe: n ? binomSf(w, n, 1 / r) : 1, be: 1 / r, maxStake: maxSt, staked: stk
        };
    }
    function evalStrat(ds, s, o) {
        const rr = o.ratio(s.contract, s.barrier), p0 = CONTRACTS[s.contract].p0(s.barrier);
        const sim = simulate(ds, s, { ...o, r: rr.r, mart: o.mart || null });
        const m = metrics(sim.trades, rr.r, p0), seg = {};
        ["train", "val", "oos"].forEach(k => { seg[k] = metrics(sim.trades.filter(t => t.seg === k), rr.r, p0); });
        const Fk = 5, a = o.segs.warm, span = Math.max(1, (ds.n - a) / Fk), folds = Array.from({ length: Fk }, () => []);
        sim.trades.forEach(t => folds[clamp(Math.floor((t.i - a) / span), 0, Fk - 1)].push(t));
        const fm = folds.map(T => (T.length >= 3 ? metrics(T, rr.r, p0).evUnit : null)), fv = fm.filter(x => x !== null);
        return {
            s, r: rr.r, rSrc: rr.src, p0, m, seg, wf: fv.length ? fv.filter(x => x > 0).length / fv.length : 0, wfFolds: fm,
            opp: sim.opp, ticks: sim.ticks, freq: sim.ticks ? m.n / sim.ticks : 0, oppFreq: sim.ticks ? sim.opp / sim.ticks : 0,
            fails: sim.fails, trades: o.keep ? sim.trades : null, rob: null, sens: null
        };
    }
    function neighbors(s) {
        const out = [];
        s.conds.forEach((c, ci) => {
            if (c.t === undefined || !c.step) return;
            [-1, 1].forEach(k => { const cc = s.conds.map(x => ({ ...x })); cc[ci].t = +(c.t + k * c.step).toFixed(4); out.push({ ...s, conds: cc }); });
        });
        return out;
    }
    function robustness(ds, s, o, R) {
        const nb = neighbors(s); if (!nb.length) return { rob: 1, sens: 0, n: 0 };
        const adv = R.m.evUnit - R.fixedEv, evs = []; let ok = 0;
        nb.forEach(x => {
            const m = metrics(simulate(ds, x, { ...o, r: R.r, record: false, mart: null }).trades, R.r, R.p0); evs.push(m.evUnit);
            const a = m.evUnit - R.fixedEv;
            if (m.n >= 3 && (adv > 0 ? a >= 0.5 * adv : a > 0)) ok++;
        });
        return { rob: ok / nb.length, sens: std(evs), n: nb.length };
    }

    /* ---------------- ranking ---------------- */
    function score(R, cfg) {
        const o = R.seg.oos, t = R.seg.train, evO = o.n >= 5 ? o.evUnit : t.evUnit * 0.3;
        const evC = clamp(0.5 + evO * 4, 0, 1), sampC = clamp(R.m.n / 150, 0, 1), sigC = 1 - clamp(o.n >= 5 ? o.pval : R.m.pval, 0, 1);
        const ddC = 1 - clamp(R.m.maxDD / 25, 0, 1), lsC = 1 - clamp(R.m.maxLS / 15, 0, 1), freqC = clamp(R.freq * 15, 0, 1);
        const robC = R.rob == null ? 0.35 : R.rob;
        const over = clamp((t.evUnit - (o.n >= 5 ? o.evUnit : t.evUnit)) * 2, 0, 0.3);
        const cx = 0.025 * Math.max(0, R.s.conds.length - 1);
        let sc = 100 * (0.28 * evC + 0.14 * R.wf + 0.14 * robC + 0.1 * sampC + 0.12 * sigC + 0.1 * ddC + 0.06 * lsC + 0.06 * freqC) - 100 * over - 100 * cx;
        if (R.martDep) sc -= 10;
        return clamp(Math.round(sc), 0, 100);
    }
    function verdict(R, cfg) {
        const why = [], warn = [], o = R.seg.oos, t = R.seg.train, segName = cfg.segs.mode === "HOLDOUT" ? "discovery window" : "training";
        const n = Math.min(cfg.window || cfg.n, cfg.n);
        if (n < cfg.minTicks) warn.push(`analysis window of ${n} ticks is below the ${cfg.minTicks}-tick minimum`);
        if (R.m.n < cfg.minTrades) why.push(`only ${R.m.n} simulated trades (minimum ${cfg.minTrades})`);
        if (t.n < 3) why.push(`no usable signals in the ${segName}`);
        else if (t.evUnit <= 0) why.push(`negative EV in the ${segName} (${sg(t.evUnit)} per $1)`);
        if (o.n >= cfg.minOos) { if (o.evUnit <= 0) why.push(`negative out-of-sample EV (${sg(o.evUnit)} per $1 over ${o.n} trades)`); }
        else warn.push(`out-of-sample has only ${o.n} trades`);
        if (R.seg.val && R.seg.val.n >= 10 && R.seg.val.evUnit <= 0) warn.push("validation segment is negative");
        if (R.m.evUnit <= 0 && !why.some(x => /negative/.test(x))) why.push(`negative overall EV (${sg(R.m.evUnit)} per $1)`);
        if (R.rob != null && R.rob < cfg.minRob) why.push(`fragile: only ${Math.round(R.rob * 100)}% of nearby thresholds keep the edge`);
        if (R.rob == null && R.s.conds.some(c => c.step)) warn.push("parameter robustness not tested");
        if (R.r < cfg.minPayout) why.push(`payout ${R.r.toFixed(3)}× is below the ${cfg.minPayout}× minimum`);
        if (cfg.maxDD && R.m.maxDD > cfg.maxDD) why.push(`max drawdown ${R.m.maxDD.toFixed(1)} stakes exceeds the limit`);
        const valid = !why.length;
        let conf = "REJECTED";
        if (valid) {
            // "valid" = survived every hard gate. "Proven" = out-of-sample win rate significantly ABOVE BREAK-EVEN,
            // robust to nearby thresholds, consistent across walk-forward folds, and the arena beats the luck count.
            const sigOK = R.disc != null ? R.disc : o.pbe < 0.05;
            const events = o.n * Math.min(R.p0, 1 - R.p0), evOK = events >= (cfg.minEvents || 10);   // e.g. MATCH needs ~100 OOS trades for 10 expected wins
            const valOK = !R.seg.val || R.seg.val.n < 10 || R.seg.val.evUnit > 0;
            const proven = o.n >= cfg.minOos && evOK && sigOK && valOK && R.rob != null && R.rob >= cfg.minRob && R.wf >= 0.5;
            const strong = proven && o.n >= 100 && o.pbe < 0.01 && R.m.pbe < 0.01 && R.rob >= 0.6 && R.wf >= 0.6;
            conf = strong ? "STRONG" : proven ? "MODERATE" : "PRELIMINARY";
            if (!proven) {
                if (o.n >= cfg.minOos && !evOK) warn.push(`out-of-sample has only ≈${events.toFixed(0)} expected ${R.p0 < 0.5 ? "wins" : "losses"} — at least ${cfg.minEvents || 10} are needed before a ${cLabel(R.s.contract, R.s.barrier)} result means anything`);
                if (o.n >= cfg.minOos && !sigOK) warn.push(R.disc != null ? `out-of-sample edge over break-even is not significant once ${cfg.tests || "all"} tests are accounted for (p = ${o.pbe.toFixed(3)})` : `out-of-sample win rate is not significantly above break-even (p = ${o.pbe.toFixed(3)})`);
                if (R.wf < 0.5) warn.push(`positive in only ${Math.round(R.wf * 100)}% of walk-forward folds`);
            }
        }
        return { valid, conf, why, warn, tradable: conf === "MODERATE" || conf === "STRONG" };
    }
    function arena(ds, o, prog = () => { }) {
        const t0 = Date.now();
        const cfg = Object.assign({ depth: "full", settle: 2, cooldown: 0, minTrades: 20, minOos: 20, minRob: 0.4, minTicks: 300, minPayout: 1.01, margin: 0.04, topK: 24, keep: 400 }, o);
        cfg.n = ds.n; cfg.segs = segments(ds.n, cfg);
        const ratio = mkRatio(cfg), tg = cfg.targets || targets(cfg), res = [];
        let done = 0;
        for (const [c, b] of tg) {
            const S = factory(c, b, cfg.depth); let fixedEv = null;
            for (const s of S) {
                const R = evalStrat(ds, s, { ...cfg, ratio, keep: false });
                if (fixedEv === null) fixedEv = R.m.evUnit;
                R.fixedEv = fixedEv; R.lift = R.m.evUnit - fixedEv; res.push(R);
            }
            done++; prog({ p: 0.7 * done / tg.length, msg: `${cLabel(c, b)} · ${S.length} strategies simulated` });
        }
        res.forEach(R => { R.score = score(R, cfg); });
        res.sort((a, b) => b.score - a.score);
        // robustness for every candidate that could pass the hard gates (plus the top of the table), capped for speed
        const cand = res.filter((R, i) => i < cfg.topK || (R.seg.train.evUnit > 0 && R.m.evUnit > 0 && R.m.n >= cfg.minTrades && (R.seg.oos.n < cfg.minOos || R.seg.oos.evUnit > 0))).slice(0, cfg.robCap || 220);
        cand.forEach((R, i) => {
            const rb = robustness(ds, R.s, { ...cfg, ratio }, R);
            R.rob = rb.rob; R.sens = rb.sens; R.nbN = rb.n;
            if (i % 10 === 9) prog({ p: 0.7 + 0.28 * (i + 1) / cand.length, msg: `robustness ${i + 1}/${cand.length}` });
        });
        // multiple-testing control: Benjamini–Hochberg FDR on the out-of-sample p-value against BREAK-EVEN
        const elig = res.filter(R => R.seg.oos.n >= cfg.minOos).sort((a, b) => a.seg.oos.pbe - b.seg.oos.pbe);
        const fq = (cfg.fdr || 0.1) / Math.max(1, cfg.families || 1); let kmax = 0;     // families = markets searched together (scanner / all-market planner)
        elig.forEach((R, i) => { if (R.seg.oos.pbe <= (i + 1) / elig.length * fq) kmax = i + 1; });
        res.forEach(R => { R.disc = false; }); elig.forEach((R, i) => { R.disc = i < kmax; });
        const raw = elig.filter(R => R.seg.oos.pbe < 0.05).length, exp = elig.length * 0.05;
        const luck = {
            tested: res.length, eligible: elig.length, significant: raw, expected: exp, discoveries: kmax, beats: kmax > 0,
            text: !elig.length ? "Not enough out-of-sample trades to judge luck."
                : kmax ? `${kmax} strategies beat break-even out-of-sample after correcting for ${elig.length} tests (FDR ${Math.round(fq * 100)}%).`
                    : raw ? `${raw} strategies look significant on their own, but none survive the correction for ${elig.length} tests — consistent with luck.`
                        : `No strategy beat break-even out-of-sample (${elig.length} had enough trades).`
        };
        cfg.tests = elig.length;
        res.forEach(R => { R.score = score(R, cfg); R.v = verdict(R, cfg); });
        res.sort((a, b) => (b.v.tradable - a.v.tradable) || (b.v.valid - a.v.valid) || b.score - a.score);
        const V = res.filter(R => R.v.tradable), by = (arr, f) => arr.reduce((a, R) => (a === null || f(R) > f(a) ? R : a), null);
        const cats = {
            overall: V[0] || null, candidate: res.find(R => R.v.valid) || null,
            winrate: by(V, R => (R.seg.oos.n >= cfg.minOos ? R.seg.oos.wr : R.m.wr) - R.p0),
            ev: by(V, R => (R.seg.oos.n >= 5 ? R.seg.oos.evUnit : R.m.evUnit)),
            stability: by(V, R => (R.rob == null ? 0.3 : R.rob) * 0.6 + R.wf * 0.4),
            lowdd: by(V.filter(R => R.m.evUnit > 0), R => -R.m.maxDD),
            nomart: V[0] || null, martc: null, closest: res[0] || null
        };
        prog({ p: 1, msg: "ranked" });
        return {
            at: Date.now(), sym: ds.sym, n: ds.n, window: Math.min(cfg.window || ds.n, ds.n), segs: cfg.segs, results: res.slice(0, cfg.keep), total: res.length,
            validN: V.length, candN: res.filter(R => R.v.valid).length, luck, cats, ms: Date.now() - t0, depth: cfg.depth, settle: cfg.settle
        };
    }

    /* ---------------- Martingale lab + Monte Carlo ---------------- */
    function monteCarlo(outcomes, o) {
        if (!outcomes.length) return null;
        const R = rng(o.seed || 42), N = o.n || outcomes.length, runs = o.runs || 1000, r = o.r, base = o.stake || 1, m = o.mart || { mode: "OFF", steps: 0 };
        const fin = [], dds = [], lss = []; let hit = 0, bust = 0, failC = 0, cyc = 0, tgt = 0, maxStake = 0;
        const on = m.mode && m.mode !== "OFF" && m.steps > 0;
        for (let run = 0; run < runs; run++) {
            let k = 0, cy = 0, pnl = 0, pk = 0, dd = 0, ls = 0, mls = 0;
            for (let t = 0; t < N; t++) {
                const win = outcomes[Math.floor(R() * outcomes.length)];
                let st = on && k > 0 ? martStake(m, base, r, k, cy) : base;
                if (on && k > 0 && ((m.maxStake && st > m.maxStake) || (m.maxCycleLoss && cy + st > m.maxCycleLoss))) { failC++; k = 0; cy = 0; st = base; }
                if (k === 0) cyc++;
                if (o.balance && st > o.balance + pnl) { bust++; break; }
                if (st > maxStake) maxStake = st;
                pnl += win ? st * (r - 1) : -st;
                if (win) { k = 0; cy = 0; ls = 0; }
                else { cy += st; ls++; if (ls > mls) mls = ls; if (on && k < m.steps) k++; else { if (on) failC++; k = 0; cy = 0; } }
                if (pnl > pk) pk = pnl; if (pk - pnl > dd) dd = pk - pnl;
                if (o.sessionLoss && pnl <= -o.sessionLoss) { hit++; break; }
                if (o.target && pnl >= o.target && k === 0) { tgt++; break; }
            }
            fin.push(pnl); dds.push(dd); lss.push(mls);
        }
        return {
            runs, N, pHit: hit / runs, pBust: bust / runs, pTarget: o.target ? tgt / runs : null, pFail: cyc ? failC / cyc : 0, maxStake,
            ddMean: mean(dds), dd95: quant(dds, 0.95), ls95: quant(lss, 0.95), lsMax: Math.max(...lss),
            final: { p5: quant(fin, 0.05), p50: quant(fin, 0.5), p95: quant(fin, 0.95), mean: mean(fin) },
            hist: (() => { const lo = quant(fin, 0.01), hi = quant(fin, 0.99), B = 24, h = new Array(B).fill(0), w = (hi - lo) / B || 1; fin.forEach(x => { h[clamp(Math.floor((x - lo) / w), 0, B - 1)]++; }); return { lo, hi, h }; })()
        };
    }
    function martLab(ds, s, o, prog = () => { }) {
        const cfg = Object.assign({ settle: 2, cooldown: 0, margin: 0.04, stake: 1, mult: 2, auto: false, timing: "NEXT_VALID_SIGNAL", steps: 2, maxSteps: 5, maxStake: 50, maxCycleLoss: 100, sessionLoss: 50, balance: 1000, riskTol: 0.05, runs: 1000, target: 0 }, o);
        cfg.segs = segments(ds.n, cfg);
        const rr = mkRatio(cfg)(s.contract, s.barrier), r = rr.r, p0 = CONTRACTS[s.contract].p0(s.barrier), base = cfg.stake;
        const mk = (mode, steps) => ({ mode, steps, mult: cfg.mult, auto: cfg.auto, maxStake: cfg.maxStake, maxCycleLoss: cfg.maxCycleLoss });
        const run = (mode, steps) => {
            const sim = simulate(ds, s, { ...cfg, r, stake: base, mart: steps ? mk(mode, steps) : null });
            const m = metrics(sim.trades, r, p0);
            return { mode: steps ? mode : "OFF", steps, m, fails: sim.fails, cycles: sim.cycles, failRate: sim.cycles ? sim.fails / sim.cycles : 0, maxCyc: sim.maxCyc, abandoned: sim.abandoned };
        };
        const base0 = simulate(ds, s, { ...cfg, r, stake: base, mart: null });
        const outcomes = base0.trades.map(t => t.win);
        const rows = [];
        for (let k = 0; k <= cfg.maxSteps; k++) {
            const row = run(cfg.timing, k), mart = mk(cfg.timing, k);
            row.mc = monteCarlo(outcomes, { r, stake: base, mart: k ? mart : null, runs: cfg.runs, n: cfg.mcTrades || Math.max(50, Math.min(500, outcomes.length)), sessionLoss: cfg.sessionLoss, balance: cfg.balance, target: cfg.target, seed: 99 + k });
            const plan = []; let cum = 0;
            for (let j = 0; j <= k; j++) { const st = martStake(k ? mart : null, base, r, j, cum); plan.push(st); cum += st; }
            row.planMax = Math.max(...plan); row.planCycle = cum; row.plan = plan;
            row.within = row.planMax <= cfg.maxStake && row.planCycle <= cfg.maxCycleLoss && (!row.mc || row.mc.pHit <= cfg.riskTol);
            rows.push(row); prog({ p: (k + 1) / (cfg.maxSteps + 6), msg: `Martingale ${k} step(s)` });
        }
        const timing = ["IMMEDIATE_NEXT_TICK", "SKIP_ONE", "NEXT_VALID_SIGNAL", "REGIME_RESET"].map(md => run(md, Math.max(1, cfg.steps)));
        const needMult = r / (r - 1), recovery = [];
        let cumM = 0, cumA = 0;
        for (let k = 0; k <= 5; k++) {
            const sm = Math.round(base * Math.pow(cfg.mult, k) * 100) / 100, sa = martStake({ auto: true }, base, r, k, cumA);
            recovery.push({ k, stakeMult: sm, cumMult: cumM, netMult: +(sm * (r - 1) - cumM).toFixed(4), stakeAuto: sa, cumAuto: cumA, netAuto: +(sa * (r - 1) - cumA).toFixed(4) });
            cumM += sm; cumA += sa;
        }
        const baseEv = rows[0].m.evUnit, allowed = rows.filter(x => x.steps >= 1 && x.within), firstBad = rows.find(x => x.steps >= 1 && !x.within);
        let recSteps = 0, rec;
        if (rows[0].m.n < 10) rec = "Martingale OFF — too few simulated trades to evaluate recovery risk.";
        else if (baseEv <= 0) rec = `Martingale OFF — the strategy has negative EV (${sg(baseEv)} per $1) without recovery. Martingale cannot make it positive; it only turns many small losses into rarer, larger ones.`;
        else if (!allowed.length) rec = `Martingale OFF — even one recovery step exceeds the configured risk budget${firstBad && firstBad.mc ? ` (P(session loss limit) ${pc(firstBad.mc.pHit)})` : ""}.`;
        else {
            recSteps = Math.max(...allowed.map(x => x.steps));
            rec = `${recSteps === 1 ? "One recovery step is" : `${recSteps} recovery steps are`} within the configured risk budget.`;
            const bad = rows.find(x => x.steps > recSteps && !x.within);
            if (bad) rec += ` ${bad.steps} steps exceed it (cycle exposure ${bad.planCycle.toFixed(2)}, P(hit session loss) ${bad.mc ? pc(bad.mc.pHit) : "—"}).`;
        }
        const notes = [];
        if (!cfg.auto && cfg.mult < needMult) notes.push(`At ${r.toFixed(3)}× payout a ×${cfg.mult} multiplier does NOT recover a loss — one win after one loss still nets ${sg(cfg.mult * (r - 1) - 1)} of base stake. Full recovery needs ×${needMult.toFixed(2)} per step.`);
        notes.push("Martingale never changes the sign of a strategy's edge: it redistributes outcomes into rare, large losses.");
        if (rows[0].m.n) notes.push(`These budgets assume the simulated ${pc(rows[0].m.wr)} win rate holds. At the theoretical baseline (${pc(p0, 0)}) EV is ${sg(p0 * r - 1)} per $1 — and then every extra step only enlarges the eventual loss.`);
        return { sid: s.id, s, r, rSrc: rr.src, p0, base, mult: cfg.mult, auto: cfg.auto, timingMode: cfg.timing, rows, timing, recovery, needMult, rec, recSteps, notes, outcomesN: outcomes.length, cfg: { maxStake: cfg.maxStake, maxCycleLoss: cfg.maxCycleLoss, sessionLoss: cfg.sessionLoss, balance: cfg.balance, riskTol: cfg.riskTol } };
    }
    function randomBaseline(ds, s, o, prog = () => { }) {
        const cfg = Object.assign({ settle: 2, margin: 0.04, reps: 400 }, o); cfg.segs = segments(ds.n, cfg);
        const ratio = mkRatio(cfg), R0 = evalStrat(ds, s, { ...cfg, ratio }), CF = buildCF(ds, s.contract, s.barrier, cfg), r = R0.r;
        const N = Math.max(1, R0.m.n), lo = cfg.segs.warm, hi = ds.n - cfg.settle - 1, Rn = rng(1234), evs = [];
        for (let k = 0; k < cfg.reps; k++) { let w = 0; for (let t = 0; t < N; t++) w += CF.W[Math.floor(lo + Rn() * (hi - lo)) + cfg.settle]; evs.push(w / N * r - 1); }
        evs.sort((a, b) => a - b);
        const pctl = evs.filter(x => x < R0.m.evUnit).length / evs.length;
        const row = (label, R, extra = {}) => ({ label, n: R.m.n, wr: R.m.wr, evUnit: R.m.evUnit, net: R.m.net, maxDD: R.m.maxDD, maxLS: R.m.maxLS, ...extra });
        const rows = [{ label: `Random entries (${cfg.reps} runs × ${N} trades)`, n: N, wr: (mean(evs) + 1) / r, evUnit: mean(evs), net: mean(evs) * N, maxDD: null, maxLS: null, band: [quant(evs, 0.05), quant(evs, 0.95)] }];
        rows.push(row("Fixed contract (every free tick)", evalStrat(ds, mkStrat(s.contract, s.barrier, [{ f: "always" }]), { ...cfg, ratio })));
        let noConf = null;
        if (s.conds.length > 1) { noConf = evalStrat(ds, { ...s, conds: [s.conds[0]] }, { ...cfg, ratio }); rows.push(row(`Without confirmations (${condShort(s.conds[0])} only)`, noConf)); }
        rows.push(row(s.conds.length > 1 ? "With confirmations (full strategy)" : "Strategy", R0));
        const mart = cfg.mart || { mode: "NEXT_VALID_SIGNAL", steps: 2, mult: 2, auto: true };
        const ms = simulate(ds, s, { ...cfg, r, mart }); rows.push(row(`Strategy + Martingale (${mart.steps} step${mart.steps > 1 ? "s" : ""}, ${mart.auto ? "auto-recovery" : "×" + mart.mult})`, { m: metrics(ms.trades, r, R0.p0) }, { roi: metrics(ms.trades, r, R0.p0).roi }));
        const conf = noConf ? R0.m.evUnit - noConf.m.evUnit : null;
        const text = `The strategy's EV (${sg(R0.m.evUnit)}) beats ${pc(pctl, 0)} of random-entry runs with the same trade count. ` +
            (pctl >= 0.95 ? "That is unusual for chance." : "That is within the range chance produces — no proven added value.") +
            (conf != null ? ` Confirmations ${conf > 0 ? "add" : "remove"} ${sg(Math.abs(conf))} per $1 versus the single trigger.` : "");
        prog({ p: 1 });
        return { sid: s.id, rows, pctl, text, evs: { p5: quant(evs, 0.05), p50: quant(evs, 0.5), p95: quant(evs, 0.95) } };
    }
    function optimize(ds, s, o, prog = () => { }) {
        const cfg = Object.assign({ settle: 2, margin: 0.04 }, o); cfg.n = ds.n; cfg.segs = segments(ds.n, cfg);
        const ratio = mkRatio(cfg), grid = [];
        s.conds.forEach((c, ci) => {
            if (c.t === undefined || !c.step) return;
            const rows = [];
            for (let k = -3; k <= 3; k++) {
                const cc = s.conds.map(x => ({ ...x })); cc[ci].t = +(c.t + k * c.step).toFixed(4);
                const R = evalStrat(ds, { ...s, conds: cc }, { ...cfg, ratio });
                rows.push({ k, t: cc[ci].t, n: R.m.n, wr: R.m.wr, evUnit: R.m.evUnit, oos: R.seg.oos.n ? R.seg.oos.evUnit : null, oosN: R.seg.oos.n });
            }
            grid.push({ ci, cond: condShort(c), rows });
            prog({ p: (ci + 1) / s.conds.length });
        });
        const flat = grid.flatMap(g => g.rows.map(r => r.evUnit)), center = grid.map(g => g.rows[3].evUnit);
        return { sid: s.id, grid, sensitivity: std(flat), stable: grid.every(g => g.rows.filter(r => Math.sign(r.evUnit) === Math.sign(g.rows[3].evUnit)).length >= 5), center };
    }

    /* ---------------- analysis bundles ---------------- */
    function regimeNow(ds) {
        const n = ds.n; if (n < 30) return { code: 0, label: "INSUFFICIENT DATA", trend: 0, mom: 0, volR: 1, volLabel: "—", tags: [], struct: [], vel: 0, sigma: 0, spark: [] };
        const F = buildBase(ds), q = ds.q, i = n - 1, piv = [];
        for (let k = Math.max(3, n - 150); k < n - 3; k++) {
            let hi = true, lo = true;
            for (let j = k - 3; j <= k + 3; j++) { if (j === k) continue; if (q[j] >= q[k]) hi = false; if (q[j] <= q[k]) lo = false; }
            if (hi) piv.push({ t: "H", v: q[k] }); if (lo) piv.push({ t: "L", v: q[k] });
        }
        const H = piv.filter(p => p.t === "H").slice(-2), L = piv.filter(p => p.t === "L").slice(-2), struct = [];
        if (H.length === 2) struct.push(H[1].v > H[0].v ? "HIGHER HIGHS" : "LOWER HIGHS");
        if (L.length === 2) struct.push(L[1].v > L[0].v ? "HIGHER LOWS" : "LOWER LOWS");
        const vr = F.volR[i], tags = [];
        if (vr >= 1.35) tags.push("HIGH_VOLATILITY"); else if (vr <= 0.7) tags.push("LOW_VOLATILITY");
        if (vr >= 1.2) tags.push("VOL EXPANDING"); else if (vr <= 0.85) tags.push("VOL CONTRACTING");
        const k0 = Math.max(0, n - 50), span = ds.e[i] - ds.e[k0];
        return {
            code: F.reg[i], label: REG[F.reg[i]], trend: F.trend[i], mom: F.mom[i], volR: vr, volLabel: vr >= 1.35 ? "HIGH" : vr <= 0.7 ? "LOW" : "NORMAL",
            tags, struct, vel: span > 0 ? (i - k0) / span : 0, sigma: F.sig[i], rangeZ: F.rngZ[i], spark: Array.from(F.trend.slice(Math.max(0, n - 80)))
        };
    }
    function analyze(ds, o = {}) {
        const W = Math.min(o.window || ds.n, ds.n), w = W === ds.n ? ds : sliceDS(ds, ds.n - W), d = w.d;
        return {
            sym: ds.sym, n: W, dec: ds.dec, last: { q: w.q[W - 1], d: d[W - 1], e: w.e[W - 1] },
            digits: digitStats(d), trans: transitions(d), seq: seqStats(d), gaps: gapStats(d), streaks: streakStats(d),
            regime: regimeNow(ds), preliminary: W < (o.minTicks || 300), at: Date.now()
        };
    }
    function slim(R) {
        if (!R) return null;
        const p = m => (m ? { n: m.n, w: m.w, wr: m.wr, evUnit: m.evUnit, maxDD: m.maxDD, maxLS: m.maxLS, pf: m.pf, wrLo: m.wrLo, wrHi: m.wrHi, be: m.be, pval: m.pval, pbe: m.pbe, net: m.net } : null);
        return { s: R.s, r: R.r, rSrc: R.rSrc, p0: R.p0, m: p(R.m), seg: { train: p(R.seg.train), val: p(R.seg.val), oos: p(R.seg.oos) }, rob: R.rob, wf: R.wf, score: R.score, v: R.v, freq: R.freq, oppFreq: R.oppFreq, fixedEv: R.fixedEv, lift: R.lift };
    }
    function scanMarket(ds, o, prog = () => { }) {
        const an = analyze(ds, { window: o.window, minTicks: o.minTicks });
        const A = arena(ds, { ...o, depth: "scan", topK: o.topK || 8, keep: 120 }, p => prog(p));
        const byC = {};
        for (const R of A.results) {
            const k = CONTRACTS[R.s.contract].short, cur = byC[k];
            const rk = x => x.v.tradable * 2 + x.v.valid;
            if (!cur || rk(R) > rk(cur) || (rk(R) === rk(cur) && R.score > cur.score)) byC[k] = R;
        }
        const best = A.cats.overall || A.cats.candidate || A.results[0] || null;
        const status = an.n < (o.minTicks || 300) ? "INSUFFICIENT DATA"
            : A.cats.overall && A.cats.overall.v.conf === "STRONG" ? "STRONG"
                : A.cats.overall ? "PROMISING"
                    : A.cats.candidate ? "NEUTRAL" : "WEAK";
        const bc = {}; Object.keys(byC).forEach(k => { bc[k] = slim(byC[k]); });
        return {
            sym: ds.sym, n: ds.n, price: an.last.q, digit: an.last.d, regime: an.regime.label, volR: an.regime.volR, volLabel: an.regime.volLabel,
            ent: an.digits.ent, chiP: an.digits.chiP, dominant: an.digits.dominant, rare: an.digits.rare, pct: an.digits.pct,
            best: slim(best), byC: bc, valid: A.validN, total: A.total, luck: A.luck, status, at: Date.now()
        };
    }
    function bestSetup(ds, o, prog = () => { }) {
        prog({ p: 0.02, msg: "analysing digits, sequences, transitions, regime", step: 3 });
        const an = analyze(ds, { window: o.window, minTicks: o.minTicks });
        prog({ p: 0.06, msg: "generating candidate strategies", step: 8 });
        const A = arena(ds, o, p => prog({ p: 0.06 + p.p * 0.74, msg: p.msg, step: p.p < 0.7 ? 9 : 11 }));
        prog({ p: 0.82, msg: "risk + Martingale OFF/ON", step: 12 });
        const mart = {}, cand = A.results.filter(R => R.v.valid).slice(0, 3);
        if (!cand.length && A.results[0]) cand.push(A.results[0]);
        cand.forEach((R, i) => { mart[R.s.id] = martLab(ds, R.s, { ...o, runs: 500 }); prog({ p: 0.82 + 0.16 * (i + 1) / cand.length, msg: "Martingale lab", step: 13 }); });
        A.cats.martc = A.results.filter(R => R.v.tradable).find(R => mart[R.s.id] && mart[R.s.id].recSteps > 0) || null;
        prog({ p: 1, msg: "ranked", step: 15 });
        return { analysis: an, arena: A, mart, brief: narrate(A, { sym: ds.sym, window: A.window }) };
    }
    function liveSignal(ds, s, o = {}) {
        const F = buildBase(ds), CF = buildCF(ds, s.contract, s.barrier, o), i = ds.n - 1;
        const vals = s.conds.map(c => ({
            text: condText(c, s.contract, s.barrier),
            val: c.f === "regime" ? REG[F.reg[i]] : c.f === "digit" ? ds.d[i] : c.f === "always" ? "—" : condVal(c, i, F, CF),
            pass: condPass(c, i, F, CF, ds.d)
        }));
        return { pass: vals.every(v => v.pass), vals, reg: F.reg[i], regLabel: REG[F.reg[i]], digit: ds.d[i] };
    }
    function bankroll(o) {
        const r = o.r, base = o.stake, m = o.mart && o.mart.mode !== "OFF" && o.mart.steps > 0 ? o.mart : null, steps = m ? m.steps : 0, st = [];
        let cum = 0;
        for (let k = 0; k <= steps; k++) { const s = martStake(m, base, r, k, cum); st.push({ k, stake: s, cumBefore: +cum.toFixed(2), netIfWin: +(s * (r - 1) - cum).toFixed(2) }); cum += s; }
        const mx = Math.max(...st.map(x => x.stake)), viol = [];
        if (o.maxStake && mx > o.maxStake) viol.push(`a recovery stake of $${mx.toFixed(2)} exceeds the $${o.maxStake} max stake`);
        if (o.maxCycleLoss && cum > o.maxCycleLoss) viol.push(`a failed cycle costs $${cum.toFixed(2)} — above the $${o.maxCycleLoss} max cycle loss`);
        if (o.sessionLoss && cum > o.sessionLoss) viol.push(`one failed cycle ($${cum.toFixed(2)}) exceeds the $${o.sessionLoss} session loss limit`);
        if (o.balance != null && cum > o.balance) viol.push("cycle exposure exceeds the balance");
        if (o.balance != null && base > o.balance) viol.push("base stake exceeds the balance");
        return { steps: st, cycleExp: +cum.toFixed(2), maxStake: mx, failsTolerable: o.sessionLoss ? Math.floor(o.sessionLoss / cum) : null, budgetUse: o.sessionLoss ? cum / o.sessionLoss : null, worstBalance: o.balance != null && o.sessionLoss ? o.balance - o.sessionLoss : null, viol };
    }

    /* ---------------- intelligence layer: plain-language explanations ---------------- */
    function explain(R, ctx = {}) {
        if (!R) return { found: "", why: "", risks: "", inval: "", next: "", short: "" };
        const s = R.s, lab = cLabel(s.contract, s.barrier), v = R.v || { valid: false, why: [] }, o = R.seg.oos, sym = ctx.sym ? ` on ${ctx.sym}` : "";
        const found = `${lab}${sym} with ${s.name}: ${pc(R.m.wr)} simulated win rate over ${R.m.n} trades (theoretical baseline ${pc(R.p0, 0)}, break-even ${pc(R.m.be)} at ${R.r.toFixed(3)}× ${R.rSrc === "live" ? "live" : "estimated"} payout).`;
        const why = R.m.evUnit > 0
            ? `Simulated EV is ${sg(R.m.evUnit)} per $1${o.n ? `, ${sg(o.evUnit)} on ${o.n} out-of-sample trades` : ""}. ${R.lift > 0 ? `Its conditions add ${sg(R.lift)} per $1 over entering every tick.` : "Its conditions do not improve on entering every tick."}`
            : `Simulated EV is ${sg(R.m.evUnit)} per $1 — at this win rate the payout does not cover the losses.`;
        const risks = `Max losing streak ${R.m.maxLS}, max drawdown ${R.m.maxDD.toFixed(1)} stakes. ${R.rob == null ? "Parameter robustness not tested." : `${pc(R.rob, 0)} of nearby thresholds keep the edge.`}${R.m.n < 100 ? " Small sample — the result can be noise." : ""}`;
        const inval = `Invalidate if rolling EV turns negative, the payout falls below ${(1 / Math.max(0.01, (o.n >= 20 ? o.wr : R.m.wr) || R.p0)).toFixed(3)}× (break-even at the observed win rate), data goes stale${s.conds.some(c => c.f === "trend" || c.f === "regime" || c.f === "vol") ? ", or the trend / regime / volatility condition stops holding" : ", or the digit distribution normalises"}.`;
        const next = v.valid ? (v.conf === "STRONG" ? "Paper trade it to confirm live behaviour before any real stake." : "Gather more data (longer window) and paper trade before any live use.") : "WAIT — no trade. Re-scan later or widen the search.";
        const short = v.valid ? `${found} ${why}` : `${found} ${why} Not tradable: ${(v.why || []).slice(0, 2).join("; ")}.`;
        return { found, why, risks, inval, next, short };
    }
    function narrate(A, ctx = {}) {
        if (!A || !A.results.length) return "No strategies were evaluated.";
        const best = A.cats.overall, top = A.results[0], seg = A.segs.mode === "HOLDOUT" ? `discovered on the last ${A.window} ticks and validated on ${A.segs.oos[1] - A.segs.oos[0]} earlier unseen ticks` : `split ${A.segs.train[1] - A.segs.train[0]} train / ${A.segs.val ? A.segs.val[1] - A.segs.val[0] : 0} validation / ${A.segs.oos[1] - A.segs.oos[0]} out-of-sample ticks`;
        let t = `CAT tested ${A.total} candidate strategies on ${ctx.sym || A.sym} (${seg}). ${A.validN} proven, ${A.candN} survived the hard gates. ${A.luck.text} `;
        const d = R => `${cLabel(R.s.contract, R.s.barrier)} · ${R.s.name} — ${pc(R.m.wr)} simulated over ${R.m.n} trades, EV ${sg(R.m.evUnit)} per $1, out-of-sample ${R.seg.oos.n ? sg(R.seg.oos.evUnit) + " over " + R.seg.oos.n : "n/a"}`;
        if (best) t += `Strongest: ${d(best)}. Confidence: ${best.v.conf}. `;
        else if (A.cats.candidate) {
            const c = A.cats.candidate;
            t += `NO PROVEN SETUP — CAT recommends WAIT for live. Best unproven hypothesis: ${d(c)} (PRELIMINARY: ${c.v.warn.slice(0, 2).join("; ") || "evidence too thin"}). Paper-test it if you want to keep researching. `;
        } else t += `NO VALID SETUP. The closest candidate (${cLabel(top.s.contract, top.s.barrier)} · ${top.s.name}) failed: ${top.v.why.slice(0, 2).join("; ")}. CAT recommends WAIT. `;
        return t.trim();
    }

    /* ---------------- natural-language command engine ---------------- */
    const NUMW = { zero: 0, one: 1, two: 2, three: 3, four: 4, five: 5, six: 6, seven: 7, eight: 8, nine: 9, ten: 10 };
    function parse(text) {
        const raw = String(text || "").trim();
        const t = " " + raw.toLowerCase().replace(/[,;!?]/g, " ").replace(/\b(zero|one|two|three|four|five|six|seven|eight|nine|ten)\b/g, w => String(NUMW[w])) + " ";
        const c = { raw, intent: null, market: null, allMarkets: false, contractType: null, barrier: null, analysisTicks: null, objective: null, martingale: null, rank: "overall", mode: "analysis", execution: "disabled", notes: [] };
        let m = t.match(/\b(r_\d{2,3}|1hz\d{2,3}v)\b/);
        if (m) c.market = m[1].toUpperCase();
        else if ((m = t.match(/\b(?:volatility|vol|v)\s?(\d{2,3})\s*(\(\s*1s\s*\)|1s|\(1s\))?/))) c.market = m[2] ? `1HZ${m[1]}V` : `R_${m[1]}`;
        if (/\b(all|every|across|each)\b[^.]*\bmarkets?\b/.test(t) || /\bscan\b/.test(t)) c.allMarkets = true;
        m = t.match(/\b(?:digit)?(over|under|match|matches|differs?|differ|diff|odd|even)\b\s*(\d)?/);
        if (m) {
            const k = m[1];
            c.contractType = k === "over" ? "DIGITOVER" : k === "under" ? "DIGITUNDER" : /^match/.test(k) ? "DIGITMATCH" : /^diff/.test(k) ? "DIGITDIFF" : k === "odd" ? "DIGITODD" : "DIGITEVEN";
            if (m[2] !== undefined) c.barrier = Number(m[2]);
        }
        if ((m = t.match(/(\d{2,5})\s*-?\s*ticks?\b/))) c.analysisTicks = Number(m[1]);
        if ((m = t.match(/\$\s*(\d+(?:\.\d+)?)/)) || (m = t.match(/(\d+(?:\.\d+)?)\s*(?:dollars|usd)\b/))) {
            const v = Number(m[1]);
            c.objective = /\b(stop|lose|loss|max(?:imum)?\s+loss)\b/.test(t.slice(Math.max(0, m.index - 20), m.index + 5)) ? { type: "LOSS_LIMIT", value: v } : { type: "PROFIT_TARGET", value: v };
        } else if ((m = t.match(/(\d+)\s*wins?\b/))) c.objective = { type: "WIN_COUNT", value: Number(m[1]) };
        else if ((m = t.match(/(\d+)\s*(?:min|mins|minutes)\b/))) c.objective = { type: "TIME_LIMIT", value: Number(m[1]) };
        else if ((m = t.match(/(\d+)\s*trades?\b/)) && !/\btest\b/.test(t)) c.objective = { type: "TRADE_COUNT", value: Number(m[1]) };
        if (/\b(no|without|disable|off)\b[\s-]*(any\s+)?(martingale|recovery)|no-martingale/.test(t)) c.martingale = { enabled: false };
        else if (/martingale|recovery|recover/.test(t)) {
            c.martingale = { enabled: true, steps: null, timing: "NEXT_VALID_SIGNAL" };
            const s = t.match(/(\d)\s*(?:recovery\s*)?steps?/); if (s) c.martingale.steps = Number(s[1]);
            if (/next valid|valid signal|wait for the next/.test(t)) c.martingale.timing = "NEXT_VALID_SIGNAL";
            else if (/\bskip/.test(t)) c.martingale.timing = "SKIP_ONE";
            else if (/regime/.test(t)) c.martingale.timing = "REGIME_RESET";
            else if (/next tick|immediate|right away/.test(t)) c.martingale.timing = "IMMEDIATE_NEXT_TICK";
            else if (/only after a loss/.test(t)) c.notes.push("Martingale only ever acts after a loss; timing defaults to NEXT_VALID_SIGNAL.");
        }
        if (/safest|lowest risk|low(est)?[\s-]*drawdown|safe\b/.test(t)) c.rank = "safety";
        else if (/highest ev|expected value|\bbest ev\b|highest expected/.test(t)) c.rank = "ev";
        else if (/win rate|winrate|most wins/.test(t)) c.rank = "winrate";
        else if (/stab/.test(t)) c.rank = "stability";
        if (/\b(start|go|begin|switch to|enable|run)\b[^.]*\blive\b|\blive\b\s*(trading|mode|now)?\s*$/.test(t.trim()) && !/paper/.test(t)) { c.intent = "live"; c.execution = "live_request"; c.mode = "live"; }
        else if (/\bpaper\b/.test(t)) { c.intent = "paper"; c.execution = "paper"; c.mode = "paper"; }
        else if (/compare\b[^.]*martingale|martingale\b[^.]*\b(vs|versus|compare)|with and without martingale|martingale lab|recovery steps?\b.*\btest|test\b.*recovery/.test(t)) { c.intent = "mart_compare"; c.mode = "martingale_lab"; }
        else if (/\bscan\b/.test(t) && !/best|find/.test(t)) { c.intent = "scan"; c.mode = "scan"; }
        else if (/\b(all possible|every reasonable|every possible|all reasonable|arena|test (all|every))\b/.test(t)) { c.intent = "arena"; c.mode = "strategy_discovery"; }
        else if (/\brun\s+\d+\s*-?\s*ticks?\b/.test(t) || (/^\s*\d+\s*-?\s*ticks?/.test(t))) { c.intent = "run_ticks"; c.mode = "strategy_discovery"; }
        else if (/\btest\b/.test(t) && c.contractType) { c.intent = "test"; c.mode = "strategy_discovery"; }
        else if (/digit lab|distribution|heatmap|transition matrix|\bgaps?\b/.test(t)) { c.intent = "digits"; c.mode = "analysis"; }
        else if (/best|safest|highest|strongest|find|setup|make|earn|get|try|strategy|wins?|\$/.test(t) || c.contractType) { c.intent = "best_setup"; c.mode = "strategy_discovery"; }
        else c.intent = "help";
        if (c.intent === "best_setup" && c.allMarkets) c.notes.push("Scans every market first, then runs the full lab on the strongest.");
        if (c.contractType && c.barrier != null) {
            const C = CONTRACTS[c.contractType];
            if (C && C.barriers.indexOf(c.barrier) < 0) { c.notes.push(`${C.short} ${c.barrier} is not a valid contract — barrier ignored.`); c.barrier = null; }
        }
        return c;
    }

    /* ---------------- deterministic test fixtures ---------------- */
    function fixture(kind, n = 2000, seed = 7, dec = 2) {
        const R = rng(seed), U = Math.pow(10, -dec), q = [], e = [], t0 = 1700000000;
        let x = 1000, prev = -1, prev2 = -1, sig = 30 * U, drift = 0;
        if (kind === "highvol") sig *= 4; if (kind === "lowvol") sig *= 0.3; if (kind === "trend") drift = 0.6 * sig; if (kind === "downtrend") drift = -0.6 * sig;
        for (let i = 0; i < n; i++) {
            if (kind === "consolidation") x += -0.2 * (x - 1000) + gauss(R) * sig * 0.6; else x += drift + gauss(R) * sig;
            let k = Math.round(x / U), dg = ((k % 10) + 10) % 10, want = -1;
            if (kind === "biased" && R() < 0.1) want = 7;
            if (kind === "repeating" && prev >= 0 && R() < 0.3) want = prev;
            if (kind === "alternating" && prev2 >= 0 && R() < 0.3) want = prev2;
            if (want >= 0) { k = k - dg + want; dg = want; }
            q.push(+(k * U).toFixed(dec)); e.push(t0 + i * 2); prev2 = prev; prev = dg;
        }
        return mkDS(`FIX_${kind.toUpperCase()}`, q, e, dec);
    }
    const FIXTURES = ["uniform", "biased", "repeating", "alternating", "trend", "consolidation", "highvol", "lowvol", "random"];

    return {
        VERSION, CONTRACTS, REG, FEAT, MART_MODES, FIXTURES, WARM,
        clamp, mean, std, median, quant, wilson, binomSf, chi2Sf, Phi, rng,
        decimalsOf, inferDec, digitOf, mkDS, sliceDS, cLabel, estRatio, targets,
        digitStats, transitions, seqStats, findPattern, gapStats, streakStats, regimeNow, analyze,
        buildBase, buildCF, condText, condShort, condPass, mkStrat, factory, segments, martStake, simulate, metrics, evalStrat: (ds, s, o) => { const c = Object.assign({ settle: 2, margin: 0.04 }, o); c.n = ds.n; c.segs = c.segs || segments(ds.n, c); const R = evalStrat(ds, s, { ...c, ratio: mkRatio(c), keep: o && o.keep }); R.fixedEv = evalStrat(ds, mkStrat(s.contract, s.barrier, [{ f: "always" }]), { ...c, ratio: mkRatio(c) }).m.evUnit; R.lift = R.m.evUnit - R.fixedEv; if (o && o.robust) { const rb = robustness(ds, s, { ...c, ratio: mkRatio(c) }, R); R.rob = rb.rob; R.sens = rb.sens; } R.score = score(R, c); R.v = verdict(R, Object.assign({ minTrades: 20, minOos: 20, minRob: 0.4, minTicks: 300, minPayout: 1.01 }, c)); return R; },
        arena, martLab, monteCarlo, randomBaseline, optimize, scanMarket, bestSetup, liveSignal, bankroll, explain, narrate, parse, fixture, slim
    };
}
/*ENGINE-END*/

/* ================================================================
   APP LAYER
================================================================ */
const E = CatEngine();

/* ---------- CONFIG — the same block as Manual Pro (sellers edit this) ---------- */
const CFG = {
    APP_ID: "",                       // your registered Deriv App ID (= OAuth client_id). Empty = the login card asks for it.
    REDIRECT_URI: "",                 // "" = this page's own URL. Must match the URL registered with Deriv EXACTLY.
    SCOPE: "trade",                   // space-separated; only scopes your app is registered for
    AUTH_URL: "https://auth.deriv.com/oauth2/auth",
    TOKEN_URL: "https://auth.deriv.com/oauth2/token",
    TOKEN_PROXY: "",                  // optional backend that forwards the code exchange (your proxy.js / token-proxy.js)
    REST: "https://api.derivws.com",
    PUBLIC_WS: ""                     // optional: an unauthenticated market-data socket. "" = data rides the authenticated socket (as in Manual Pro), DEMO feed when signed out
};

/* ---------- constants ---------- */
const NAMES = {
    R_10: "Volatility 10", R_25: "Volatility 25", R_50: "Volatility 50", R_75: "Volatility 75", R_100: "Volatility 100",
    "1HZ10V": "Volatility 10 (1s)", "1HZ15V": "Volatility 15 (1s)", "1HZ25V": "Volatility 25 (1s)", "1HZ30V": "Volatility 30 (1s)",
    "1HZ50V": "Volatility 50 (1s)", "1HZ75V": "Volatility 75 (1s)", "1HZ90V": "Volatility 90 (1s)", "1HZ100V": "Volatility 100 (1s)"
};
const DEC = { R_10: 3, R_25: 3, R_50: 4, R_75: 4, R_100: 2, "1HZ10V": 2, "1HZ15V": 3, "1HZ25V": 2, "1HZ30V": 3, "1HZ50V": 2, "1HZ75V": 2, "1HZ90V": 3, "1HZ100V": 2 };
const KNOWN = Object.keys(NAMES);
const NET = { hbMs: 8000, healthMs: 5000, deadMs: 20000, reconMs: 3000, reconMax: 30000 };
const CAP = 8000, SLIP = 0.03, VERSION = "1.0";
const WINDOWS = [50, 100, 250, 500, 1000, 2500, 5000];
const CTYPES = ["DIGITOVER", "DIGITUNDER", "DIGITDIFF", "DIGITMATCH", "DIGITODD", "DIGITEVEN"];
const MART_LABEL = { OFF: "Off", IMMEDIATE_NEXT_TICK: "Next tick", SKIP_ONE: "Skip one tick", NEXT_VALID_SIGNAL: "Next valid signal", REGIME_RESET: "After regime reset" };
const GOALS = { PROFIT_TARGET: "Profit target $", WIN_COUNT: "Win count", TRADE_COUNT: "Trade count", TIME_LIMIT: "Time limit (min)", LOSS_LIMIT: "Loss limit $" };

/* ---------- persistence + helpers ---------- */
const ls = {
    get(k, f) { try { const v = localStorage.getItem(k); return v == null ? f : JSON.parse(v); } catch { return f; } },
    set(k, v) { try { localStorage.setItem(k, JSON.stringify(v)); } catch (e) { if (k !== "cat-hist") console.warn("storage", k, e); } },
    del(k) { try { localStorage.removeItem(k); } catch { } }
};
const $ = id => document.getElementById(id);
const esc = s => String(s ?? "").replace(/[&<>"']/g, c => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
const num = (v, f = 0) => { const n = Number(v); return Number.isFinite(n) ? n : f; };
const clamp = E.clamp;
const round2 = v => Math.round(num(v) * 100) / 100;
const money = v => (Number.isFinite(Number(v)) && v !== null ? `${Number(v) < 0 ? "-" : ""}$${Math.abs(Number(v)).toFixed(2)}` : "—");
const sleep = ms => new Promise(r => setTimeout(r, ms));
const pc = (v, d = 1) => (Number.isFinite(v) ? `${(v * 100).toFixed(d)}%` : "—");
const sg = (v, d = 1) => (Number.isFinite(v) ? `${v >= 0 ? "+" : ""}${(v * 100).toFixed(d)}%` : "—");
const fx = (v, d = 2) => (Number.isFinite(Number(v)) && v !== null ? Number(v).toFixed(d) : "—");
const hms = t => new Date(t).toLocaleTimeString([], { hour12: false });
const tms = t => { const d = new Date(t); return `${d.toLocaleTimeString([], { hour12: false })}.${String(d.getMilliseconds()).padStart(3, "0")}`; };
const ago = t => { const s = Math.round((Date.now() - t) / 1000); return s < 60 ? `${s}s ago` : s < 3600 ? `${Math.round(s / 60)}m ago` : s < 86400 ? `${Math.round(s / 3600)}h ago` : new Date(t).toLocaleDateString(); };
const dur = ms => { const s = Math.max(0, Math.round(ms / 1000)); return s >= 3600 ? `${Math.floor(s / 3600)}h ${String(Math.floor(s % 3600 / 60)).padStart(2, "0")}m` : `${Math.floor(s / 60)}:${String(s % 60).padStart(2, "0")}`; };
const hash = s => { let h = 2166136261; for (const ch of String(s)) { h ^= ch.charCodeAt(0); h = Math.imul(h, 16777619); } return h >>> 0; };
const gaussR = R => { let u = 0, v = 0; while (!u) u = R(); while (!v) v = R(); return Math.sqrt(-2 * Math.log(u)) * Math.cos(2 * Math.PI * v); };
const uid = () => Math.random().toString(36).slice(2, 10);
const symSort = (a, b) => { const ka = /^1HZ/.test(a) ? 1 : 0, kb = /^1HZ/.test(b) ? 1 : 0; return ka - kb || num((/(\d+)/.exec(a.replace("1HZ", "")) || [])[1]) - num((/(\d+)/.exec(b.replace("1HZ", "")) || [])[1]); };
const cl = (c, b) => E.cLabel(c, b);
const errText = e => String(e?.message || e || "error");
const mkErr = er => Object.assign(new Error(er.message || "Deriv request failed."), { code: er.code || "" });
function classify(e) {
    const m = `${e?.code || ""} ${errText(e)}`;
    if (/InvalidToken|AuthorizationRequired|expired|sign in/i.test(m)) return "auth";
    if (/RateLimit|rate limit|too many/i.test(m)) return "rate";
    if (/timed out|Timeout/i.test(m)) return "timeout";
    if (/closed|unavailable|Disconnected|network/i.test(m)) return "network";
    if (/InsufficientBalance|insufficient/i.test(m)) return "balance";
    if (/InvalidSymbol|invalid (underlying|symbol)|MarketIsClosed/i.test(m)) return "symbol";
    if (/ContractBuyValidationError|OfferingsValidation|ContractCreationFailure|barrier|not offered|contract/i.test(m)) return "contract";
    return "unknown";
}
const redact = s => String(s).replace(/(token|otp|code|access_token|code_verifier)([=:"\s]+)([A-Za-z0-9._\-]{6,})/gi, "$1$2•••").replace(/wss?:\/\/[^\s]+/gi, "wss://•••");
function log(msg, lvl = "info") {
    msg = redact(msg);
    console.log(`[CAT ${lvl}]`, msg);
    const box = $("logBox"); if (!box) return;
    const row = document.createElement("div"); row.className = `lg ${lvl}`;
    row.innerHTML = `<span class="t">${hms(Date.now())}</span><span>${esc(msg)}</span>`;
    box.appendChild(row);
    while (box.childElementCount > 500) box.removeChild(box.firstChild);
    box.scrollTop = box.scrollHeight;
    if (lvl === "error" || lvl === "warn") { const d = $("logDot"); if (d) d.className = `logdot ${lvl}`; }
}
let toastT = 0, AC = null;
function toast(msg, ms = 2800, cls = "") {
    const e = $("toast"); if (!e) return;
    e.textContent = msg; e.className = `toast show ${cls}`; clearTimeout(toastT);
    if (ms > 0) toastT = setTimeout(() => e.classList.remove("show"), ms);
}
function beep(f = 880) {
    if (!SET.sound) return;
    try { AC = AC || new (window.AudioContext || window.webkitAudioContext)(); const o = AC.createOscillator(), g = AC.createGain(); o.frequency.value = f; g.gain.value = 0.04; o.connect(g); g.connect(AC.destination); o.start(); o.stop(AC.currentTime + 0.1); } catch { }
}

/* ---------- settings ---------- */
const SETD = {
    defWindow: 500, defMarket: "R_50", defStake: 1, duration: 1, settle: 2, cooldown: 0, holdoutTicks: 2000,
    minTicks: 300, minTrades: 20, minOos: 20, minRob: 0.4, minPayout: 1.01, margin: 0.04, fdr: 0.1,
    balance: 1000, sessionLoss: 20, maxStake: 10, maxCycleLoss: 15, target: 5, riskTol: 0.05,
    martMult: 2, martSteps: 2, martTiming: "NEXT_VALID_SIGNAL", martAuto: false,
    scanConc: 3, scanTicks: 1000, refreshMin: 0, pulse: true, staleSec: 10, graceSec: 60,
    allowPrelimPaper: true, paperBypass: false, autoResume: true, experimental: false, theme: "midnight", accent: "amber", sound: true, density: "comfortable"
};
const SET = Object.assign({}, SETD, ls.get("cat-set", {}));
const saveSet = () => ls.set("cat-set", SET);
const ecfg = (x = {}) => ({
    settle: SET.settle, cooldown: SET.cooldown, minTrades: SET.minTrades, minOos: SET.minOos, minRob: SET.minRob, minTicks: SET.minTicks,
    minPayout: SET.minPayout, margin: SET.margin, fdr: SET.fdr, payouts: PAY.table(), experimental: SET.experimental,
    stake: SET.defStake, mult: SET.martMult, auto: SET.martAuto, timing: SET.martTiming, steps: SET.martSteps,
    maxStake: SET.maxStake, maxCycleLoss: SET.maxCycleLoss, sessionLoss: SET.sessionLoss, balance: SET.balance, riskTol: SET.riskTol, target: SET.target, ...x
});

/* ================================================================
   OAUTH 2.0 (Authorization Code + PKCE) — same flow as Manual Pro
================================================================ */
let A = ls.get("cat-auth", null);                 // { tok, exp } — never logged, never put in URLs
const b64u = buf => btoa(String.fromCharCode(...new Uint8Array(buf))).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
const appId = () => String(CFG.APP_ID || ls.get("cat-appid", "") || "").trim();
const redirectUri = () => CFG.REDIRECT_URI || (location.origin + location.pathname);
const tokenUrl = () => CFG.TOKEN_PROXY || String(ls.get("cat-proxy", "") || "").trim() || CFG.TOKEN_URL;
const authValid = () => Boolean(A && A.tok && A.exp > Date.now() + 30000);

function loginMsg(t, ok = false) { const e = $("liMsg"); if (e) { e.textContent = t || ""; e.className = `li-msg${ok ? " ok" : ""}`; } }
function showLogin(msg) {
    $("loginCard").hidden = false;
    $("liAppWrap").hidden = Boolean(CFG.APP_ID);
    $("liApp").value = ls.get("cat-appid", "") || "";
    $("liProxy").value = ls.get("cat-proxy", "") || "";
    $("liRedirect").textContent = redirectUri();
    $("liFile").hidden = location.protocol !== "file:";
    loginMsg(msg || "");
}
function hideLogin() { $("loginCard").hidden = true; }
async function oauthLogin() {
    const typed = $("liApp").value.trim(); if (!CFG.APP_ID && typed) ls.set("cat-appid", typed);
    const px = $("liProxy").value.trim(); if (px) ls.set("cat-proxy", px); else ls.del("cat-proxy");
    const id = appId();
    if (!id) return loginMsg("Enter your Deriv App ID first.");
    if (location.protocol === "file:") return loginMsg("OAuth needs this page served over http(s) — see the note below.");
    if (!window.crypto?.subtle) return loginMsg("Secure context required (https or localhost) for PKCE.");
    try {
        const v = b64u(crypto.getRandomValues(new Uint8Array(32)));
        const c = b64u(await crypto.subtle.digest("SHA-256", new TextEncoder().encode(v)));
        const st = b64u(crypto.getRandomValues(new Uint8Array(16)));
        sessionStorage.setItem("cat-pkce", JSON.stringify({ v, st, ru: redirectUri() }));
        const u = new URL(CFG.AUTH_URL);
        Object.entries({ response_type: "code", client_id: id, redirect_uri: redirectUri(), scope: CFG.SCOPE, state: st, code_challenge: c, code_challenge_method: "S256" })
            .forEach(([k, x]) => u.searchParams.set(k, x));
        location.assign(u.toString());
    } catch (e) { loginMsg(`Could not start login → ${e.message}`); }
}
async function oauthCallback() {
    const q = new URLSearchParams(location.search);
    if (!q.has("code") && !q.has("error")) return false;
    const code = q.get("code"), st = q.get("state"), err = q.get("error");
    history.replaceState(null, "", location.pathname + location.hash);          // the code never stays in the address bar
    let saved = null; try { saved = JSON.parse(sessionStorage.getItem("cat-pkce") || "null"); } catch { }
    sessionStorage.removeItem("cat-pkce");
    try {
        if (err) throw new Error(q.get("error_description") || err);
        if (!saved || saved.st !== st) throw new Error("Login state mismatch — please try again.");
        showLogin("Finishing sign-in…"); loginMsg("Finishing sign-in…", true);
        const body = new URLSearchParams({ grant_type: "authorization_code", client_id: appId(), code, redirect_uri: saved.ru, code_verifier: saved.v });
        let r;
        try { r = await fetch(tokenUrl(), { method: "POST", headers: { "Content-Type": "application/x-www-form-urlencoded", Accept: "application/json" }, body }); }
        catch (e) { throw new Error("The browser blocked the token request (CORS). Deriv expects this exchange on a backend — run your proxy.js and put its URL under Advanced."); }
        const d = await r.json().catch(() => ({}));
        if (!r.ok || !d.access_token) throw new Error(d.error_description || d.error || `Token exchange failed (${r.status}).`);
        A = { tok: d.access_token, exp: Date.now() + num(d.expires_in, 3600) * 1000 }; ls.set("cat-auth", A);
        log("Signed in with Deriv OAuth.", "win"); hideLogin();
        return true;
    } catch (e) { showLogin(e.message); return false; }
}
function logout() {
    if (EXEC.S && EXEC.S.mode === "LIVE" && EXEC.S.state !== "STOPPED") EXEC.stop("signed out");
    A = null; ls.del("cat-auth"); TRADE.close(); ACC.list = []; buildAcctSel();
    log("Signed out."); setSource(); render();
}

/* ================================================================
   CONNECTION — REST accounts → OTP → WebSocket (identical route to Manual Pro)
================================================================ */
const restErr = (d, f) => (Array.isArray(d?.errors) && d.errors.length ? d.errors.map(e => e.message).join("; ") : d?.error?.message || d?.message || f);
async function rest(path, method) {
    const r = await fetch(CFG.REST + path, { method, headers: { Authorization: `Bearer ${A.tok}`, Accept: "application/json" } });
    const d = await r.json().catch(() => ({}));
    if (r.status === 401) { const e = new Error("Session expired — please sign in again."); e.auth = true; throw e; }
    if (!r.ok) throw new Error(restErr(d, `Request failed (${r.status}).`));
    return d;
}
const ACC = { list: [], id: ls.get("cat-acct", ""), type: "demo", cur: "USD", bal: 0 };
async function tradeUrl() {
    if (!authValid()) { const e = new Error("Please sign in with Deriv."); e.auth = true; throw e; }
    log("Loading accounts…");
    let list = (await rest("/trading/v1/options/accounts", "GET")).data;
    list = (Array.isArray(list) ? list : list ? [list] : []).map(i => ({
        id: i.account_id || i.id || "", type: String(i.account_type || i.type || "demo").toLowerCase(), cur: i.currency || "USD", bal: num(i.balance)
    })).filter(i => i.id);
    if (!list.length) throw new Error("No Options accounts found on this login.");
    ACC.list = list;
    const a = list.find(i => i.id === ACC.id) || list.find(i => i.type === "demo") || list[0];
    Object.assign(ACC, { id: a.id, type: a.type, cur: a.cur, bal: a.bal }); ls.set("cat-acct", a.id); buildAcctSel(); topUI();
    const otp = await rest(`/trading/v1/options/accounts/${encodeURIComponent(a.id)}/otp`, "POST");
    if (!otp?.data?.url) throw new Error("WebSocket URL missing from OTP response.");
    return otp.data.url;                          // OTP is single-use: a fresh one is fetched on every (re)connect
}

/* Persistent socket with request ids, timeouts, heartbeat, dead-socket detection and exponential backoff reconnect */
class Link {
    constructor(name, getUrl) {
        Object.assign(this, { name, getUrl, ws: null, pending: new Map(), rid: 0, state: "off", attempt: 0, byUser: false, lastMsg: 0, hb: 0, hc: 0, rt: 0, nextAt: 0, opening: false, openedAt: 0, drops: 0 });
        this.listeners = new Set(); this.stateFns = new Set();
    }
    get on() { return this.state === "on" && Boolean(this.ws) && this.ws.readyState === WebSocket.OPEN; }
    setState(s) { if (this.state === s) return; this.state = s; this.stateFns.forEach(f => { try { f(s, this); } catch (e) { console.error(e); } }); }
    async open() {
        if (this.opening || this.on) return;
        this.opening = true; this.byUser = false; clearTimeout(this.rt); this.rt = 0; this.setState("mid");
        try {
            const url = await this.getUrl();
            await new Promise((res, rej) => {
                let done = false;
                const ws = new WebSocket(url); this.ws = ws;
                const t = setTimeout(() => { if (!done) { done = true; try { ws.close(); } catch { } rej(new Error("WebSocket timed out.")); } }, 12000);
                ws.onopen = () => {
                    if (done) return; done = true; clearTimeout(t);
                    this.lastMsg = Date.now(); this.attempt = 0; this.openedAt = Date.now();
                    clearInterval(this.hb); clearInterval(this.hc);
                    this.hb = setInterval(() => { if (this.on) try { ws.send('{"ping":1}'); } catch { } }, NET.hbMs);
                    this.hc = setInterval(() => this.health(), NET.healthMs);
                    this.setState("on"); res();
                };
                ws.onmessage = e => this.recv(e.data);
                ws.onerror = () => { if (!done) { done = true; clearTimeout(t); rej(new Error("WebSocket error.")); } };
                ws.onclose = () => {
                    clearTimeout(t);
                    if (ws !== this.ws) return;
                    clearInterval(this.hb); clearInterval(this.hc); this.rejectAll("WebSocket closed.");
                    if (!done) { done = true; rej(new Error("WebSocket closed while connecting.")); return; }
                    this.setState("off");
                    if (this.byUser) return void log(`${this.name}: disconnected.`);
                    this.drops++; log(`${this.name}: link lost — reconnecting.`, "error"); this.retry();
                };
            });
            this.opening = false;
            log(`${this.name}: WebSocket connected.`, "win");
            try { await this.onOpen?.(); } catch (e) { log(`${this.name}: post-connect setup → ${errText(e)}`, "warn"); }
        } catch (e) {
            this.opening = false; this.setState("off");
            if (e.auth) { log(`${this.name}: ${e.message}`, "warn"); this.onAuthFail?.(e); return; }
            log(`${this.name}: connection failed → ${errText(e)}`, "error"); this.retry();
        }
    }
    retry() {
        if (this.byUser || this.rt || this.opening) return;
        this.attempt++;
        const d = Math.round(Math.min(NET.reconMax, NET.reconMs * 2 ** (this.attempt - 1)) * (0.8 + Math.random() * 0.4));
        this.nextAt = Date.now() + d; this.setState("wait");
        log(`${this.name}: reconnecting in ${Math.round(d / 1000)}s (attempt ${this.attempt})…`, "warn");
        this.rt = setTimeout(() => { this.rt = 0; if (!this.byUser) this.open(); }, d);
    }
    recv(raw) {
        this.lastMsg = Date.now();
        let m; try { m = JSON.parse(raw); } catch { return; }
        const p = this.pending.get(m.req_id);           // settle BEFORE routing: subscribe replies are also stream messages
        if (p) { clearTimeout(p.timer); this.pending.delete(m.req_id); m.error ? p.reject(mkErr(m.error)) : p.resolve(m); }
        if (m.error) { if (!p) log(`Deriv error [${m.error.code || "?"}] ${m.error.message || ""}`, "error"); return; }
        this.listeners.forEach(f => { try { f(m, this); } catch (e) { console.error(e); } });
    }
    send(payload, { timeout = 10000, type = "request" } = {}) {
        if (!this.on) return Promise.reject(new Error("WebSocket unavailable."));
        payload = { ...payload };
        this.rid = this.rid >= 2147483000 ? 1 : this.rid + 1;
        const id = (payload.req_id = this.rid);
        return new Promise((resolve, reject) => {
            const timer = setTimeout(() => { if (this.pending.delete(id)) reject(Object.assign(new Error(`${type} timed out.`), { code: "Timeout" })); }, timeout);
            this.pending.set(id, { resolve, reject, timer });
            try { this.ws.send(JSON.stringify(payload)); } catch (e) { clearTimeout(timer); this.pending.delete(id); reject(e); }
        });
    }
    rejectAll(reason) { for (const p of this.pending.values()) { clearTimeout(p.timer); p.reject(new Error(reason)); } this.pending.clear(); }
    health() { if (this.on && Date.now() - this.lastMsg > NET.deadMs) { log(`${this.name}: no data from server — dropping dead socket.`, "warn"); try { this.ws.close(); } catch { } } }
    close() {
        this.byUser = true; clearTimeout(this.rt); this.rt = 0; clearInterval(this.hb); clearInterval(this.hc);
        this.rejectAll("Disconnected."); try { this.ws?.close(); } catch { }
        this.ws = null; this.setState("off");
    }
}
const TRADE = new Link("Deriv", tradeUrl);
const PUB = CFG.PUBLIC_WS ? new Link("Public data", async () => CFG.PUBLIC_WS) : null;
TRADE.onAuthFail = e => { A = null; ls.del("cat-auth"); showLogin(e.message); setSource(); };
TRADE.onOpen = onTradeOpen;
TRADE.stateFns.add(s => { topUI(); if (s !== "on") EXEC.onLinkDown(); });
if (PUB) { PUB.onOpen = () => { MD.discover().then(() => MD.resubscribeAll()); }; PUB.stateFns.add(() => topUI()); }
function route(m) {
    if (m.msg_type === "tick") { if (MD.src === "DERIV") MD.onTick(m); }
    else if (m.msg_type === "balance") onBalance(m);
    else if (m.msg_type === "proposal_open_contract") EXEC.onContract(m);
}
TRADE.listeners.add(route);
if (PUB) PUB.listeners.add(m => { if (m.msg_type === "tick" && MD.src === "DERIV" && !TRADE.on) MD.onTick(m); });
function onBalance(m) {
    const b = num(m.balance?.balance, NaN);
    if (Number.isFinite(b)) ACC.bal = b;
    if (m.balance?.currency) ACC.cur = m.balance.currency;
    topUI();
}
async function onTradeOpen() {
    hideLogin();
    try { await TRADE.send({ balance: 1, subscribe: 1 }, { timeout: 7000, type: "balance" }); } catch { }
    await MD.discover();
    MD.resubscribeAll();
    EXEC.onReconnect();
    if (Date.now() - PAY.calAt > 3 * 3600e3) PAY.calibrate(APP.focus).catch(() => { });
    topUI(); render();
}
function buildAcctSel() {
    const s = $("acctSel"); if (!s) return; s.innerHTML = "";
    s.hidden = !ACC.list.length;
    ACC.list.forEach(a => { const o = document.createElement("option"); o.value = a.id; o.textContent = `${a.type.toUpperCase()} · ${a.id}`; s.appendChild(o); });
    if (ACC.id) s.value = ACC.id;
}
async function switchAccount(id) {
    const a = ACC.list.find(x => x.id === id); if (!a || id === ACC.id) return;
    if (EXEC.S && EXEC.S.mode === "LIVE" && EXEC.S.state !== "STOPPED") { $("acctSel").value = ACC.id; return void toast("Stop the live session first.", 2500, "bad"); }
    ACC.id = id; ls.set("cat-acct", id);
    TRADE.close(); await TRADE.open();
}

/* ---------- DEMO feed: synthetic ticks with the real instruments' precision, so the lab works without credentials ---------- */
const DEMO = {
    name: "DEMO", state: "on", listeners: new Set(), feeds: {}, subs: new Map(), sid: 0,
    get on() { return true; },
    vol(sym) { const m = /(\d+)/.exec(sym.replace("1HZ", "")); return (m ? Number(m[1]) : 50) / 100; },
    feed(sym) {
        if (this.feeds[sym]) return this.feeds[sym];
        const dec = MD.dec(sym), dt = /^1HZ/.test(sym) ? 1 : 2, R = E.rng(hash(sym) ^ (Date.now() / 86400000 | 0));
        const start = { R_10: 6342.518, R_25: 2876.412, R_50: 187.9412, R_75: 71234.6123, R_100: 1132.47 }[sym] || 500 + (hash(sym) % 9000) + 0.123;
        const f = { sym, dec, dt, R, x: start, hist: [], s: this.vol(sym) * Math.sqrt(dt / 31536000) * 6, next: 0 };
        const now = Math.floor(Date.now() / 1000 / dt) * dt, N = 7000;
        for (let i = N; i > 0; i--) this.step(f, now - i * dt);
        f.next = (now + dt) * 1000;
        return (this.feeds[sym] = f);
    },
    step(f, e) { f.x *= Math.exp(f.s * gaussR(f.R)); const t = { q: +f.x.toFixed(f.dec), e }; f.hist.push(t); if (f.hist.length > 9000) f.hist.shift(); return t; },
    catchUp(f) { const now = Date.now(); if (now - f.next > 600000) f.next = now - 600000; while (now >= f.next) { this.step(f, Math.floor(f.next / 1000)); f.next += f.dt * 1000; } },   // silent: history, not a burst of "live" ticks
    send(p) { return new Promise((res, rej) => setTimeout(() => { try { res(this.handle(p)); } catch (e) { rej(e); } }, 15 + Math.random() * 35)); },
    handle(p) {
        if (p.ticks_history) {
            const f = this.feed(p.ticks_history), end = p.end === "latest" || p.end == null ? Infinity : Number(p.end);
            if (![...this.subs.values()].includes(p.ticks_history)) this.catchUp(f);
            const H = f.hist.filter(x => x.e <= end).slice(-(p.count || 1000));
            return { msg_type: "history", req_id: p.req_id, history: { prices: H.map(x => x.q), times: H.map(x => x.e) } };
        }
        if (p.ticks) { const id = `demo-${++this.sid}`, f = this.feed(p.ticks); if (![...this.subs.values()].includes(p.ticks)) this.catchUp(f); this.subs.set(id, p.ticks); return { msg_type: "tick", subscription: { id } }; }
        if (p.forget) { this.subs.delete(p.forget); return { forget: 1 }; }
        if (p.active_symbols) return { active_symbols: KNOWN.map(s => ({ symbol: s, display_name: NAMES[s], pip: Math.pow(10, -(DEC[s] ?? 2)), exchange_is_open: 1 })) };
        if (p.proposal) {
            const r = E.estRatio(p.contract_type, p.barrier == null ? null : Number(p.barrier), SET.margin);
            return { msg_type: "proposal", proposal: { id: `demo-p-${++this.sid}`, ask_price: p.amount, payout: round2(p.amount * r), longcode: `DEMO estimate · ${cl(p.contract_type, p.barrier)}` } };
        }
        if (p.ping) return { pong: 1 };
        throw new Error("Not available on the DEMO feed.");
    },
    pump() {
        const now = Date.now(), seen = new Set();
        for (const sym of this.subs.values()) {
            if (seen.has(sym)) continue; seen.add(sym);
            const f = this.feed(sym);
            if (now - f.next > 120000) f.next = now;                           // tab slept: do not replay hours of ticks
            while (now >= f.next) {
                const t = this.step(f, Math.floor(f.next / 1000)); f.next += f.dt * 1000;
                const m = { msg_type: "tick", tick: { symbol: sym, quote: t.q, epoch: t.e, pip_size: f.dec } };
                this.listeners.forEach(fn => fn(m, this));
            }
        }
    }
};
DEMO.listeners.add(m => { if (m.msg_type === "tick" && MD.src === "DEMO") MD.onTick(m); });

/* ---------- request limiter: controlled concurrency + spacing so scans never flood the API ---------- */
const LIM = {
    active: 0, q: [], last: 0, t: 0,
    run(fn) { return new Promise((res, rej) => { this.q.push({ fn, res, rej }); this.pump(); }); },
    pump() {
        const max = clamp(num(SET.scanConc, 3), 1, 8);
        while (this.active < max && this.q.length) {
            const wait = this.last + 120 - Date.now();
            if (wait > 0) { clearTimeout(this.t); this.t = setTimeout(() => this.pump(), wait); return; }
            const j = this.q.shift(); this.active++; this.last = Date.now();
            Promise.resolve().then(j.fn).then(j.res, j.rej).finally(() => { this.active--; this.pump(); });
        }
    }
};

/* ================================================================
   MARKET DATA SERVICE — one shared stream per market, any number of consumers
================================================================ */
const MD = {
    src: null, syms: KNOWN.slice(), info: {}, stores: new Map(), discovered: false, tickCount: 0,
    tp() { return this.src === "DEMO" ? DEMO : TRADE.on ? TRADE : PUB && PUB.on ? PUB : null; },
    dec(sym) { return this.info[sym]?.dec ?? DEC[sym] ?? 2; },
    name(sym) { return this.info[sym]?.name || NAMES[sym] || sym; },
    store(sym) {
        let s = this.stores.get(sym);
        if (!s) { s = { sym, ticks: [], subs: new Set(), subId: null, tp: null, lastAt: 0, stale: false, pending: null, failAt: 0 }; this.stores.set(sym, s); }
        return s;
    },
    norm(sym, q, e) { return { q, e, d: E.digitOf(q, this.dec(sym)) }; },
    reset(src) {
        this.src = src;
        for (const s of this.stores.values()) Object.assign(s, { ticks: [], subId: null, tp: null, lastAt: 0, stale: false, pending: null });
        if (src === "DEMO") { this.syms = KNOWN.slice(); this.resubscribeAll(); }
    },
    async history(sym, count) {
        const t = this.tp(); if (!t) throw new Error("No market-data connection.");
        let out = [], end = "latest", left = count, guard = 0;
        while (left > 0 && guard++ < 6) {
            const c = Math.min(5000, left);
            const r = await LIM.run(() => t.send({ ticks_history: sym, count: c, end, style: "ticks" }, { timeout: 20000, type: `history ${sym}` }));
            const p = r.history?.prices || [], tm = r.history?.times || [];
            if (this.info[sym]?.dec == null && DEC[sym] == null && p.length) this.info[sym] = { ...(this.info[sym] || {}), dec: E.inferDec(p) };
            const H = p.map((x, k) => this.norm(sym, Number(x), Number(tm[k]))).filter(x => Number.isFinite(x.q) && Number.isFinite(x.e));
            if (!H.length) break;
            out = H.concat(out.filter(x => x.e > H[H.length - 1].e));
            left -= H.length; if (H.length < c) break; end = H[0].e - 1;
        }
        return out;
    },
    merge(s, H) {
        if (!H.length) return;
        if (!s.ticks.length) { s.ticks = H.slice(-CAP); return; }
        const first = s.ticks[0].e, last = s.ticks[s.ticks.length - 1].e;
        const older = H.filter(x => x.e < first), newer = H.filter(x => x.e > last);
        if (older.length || newer.length) s.ticks = older.concat(s.ticks, newer).slice(-CAP);
    },
    async load(sym, count) {
        const s = this.store(sym);
        if (s.ticks.length < count && this.tp()) this.merge(s, await this.history(sym, Math.min(count + 20, 20000)));
        return s.ticks.slice(-count);
    },
    subscribe(sym, fn) {
        const s = this.store(sym); s.subs.add(fn); this.ensure(s);
        return () => { s.subs.delete(fn); if (!s.subs.size) this.unsub(s); };
    },
    ensure(s) {
        if (s.subId || s.pending || !s.subs.size) return;
        const t = this.tp(); if (!t) return;
        s.pending = (async () => {
            try {
                const need = s.lastAt && s.ticks.length ? Math.min(5000, Math.ceil((Date.now() - s.lastAt) / 1000) + 60) : 1500;   // backfill the gap after a drop
                try { this.merge(s, await this.history(s.sym, need)); } catch (e) { log(`History ${s.sym} failed → ${errText(e)}`, "warn"); }
                const r = await LIM.run(() => t.send({ ticks: s.sym, subscribe: 1 }, { timeout: 8000, type: `ticks ${s.sym}` }));
                const id = r?.subscription?.id || null;
                if (t !== this.tp() || !s.subs.size) { if (id) t.send({ forget: id }, { timeout: 4000 }).catch(() => { }); return; }
                s.subId = id || "stream"; s.tp = t; s.lastAt = Date.now(); s.stale = false; s.failAt = 0;
            } catch (e) { s.failAt = Date.now(); log(`Stream ${s.sym} failed → ${errText(e)}`, classify(e) === "symbol" ? "error" : "warn"); }
            finally { s.pending = null; scheduleLive(); }
        })();
    },
    async unsub(s) { const id = s.subId, t = s.tp; s.subId = null; s.tp = null; if (id && t && t.on && id !== "stream") try { await t.send({ forget: id }, { timeout: 5000, type: "forget" }); } catch { } },
    resubscribeAll() { for (const s of this.stores.values()) { s.subId = null; s.pending = null; if (s.subs.size) this.ensure(s); } },
    onTick(m) {
        const t = m.tick; if (!t || !t.symbol) return;
        const s = this.stores.get(t.symbol); if (!s) return;
        if (t.pip_size != null && !this.info[t.symbol]?.pipSure) {
            const ps = Number(t.pip_size), dec = ps >= 1 || ps === 0 ? Math.round(ps) : ps > 0 ? Math.round(-Math.log10(ps)) : NaN;
            if (dec >= 0 && dec <= 10) {
                const prev = this.dec(t.symbol);
                this.info[t.symbol] = { ...(this.info[t.symbol] || {}), dec, pipSure: true };
                if (prev !== dec) { s.ticks.forEach(x => { x.d = E.digitOf(x.q, dec); }); log(`${t.symbol}: precision corrected to ${dec} decimals from the live feed.`, "warn"); }
            }
        }
        const q = Number(t.quote), e = Number(t.epoch);
        if (!Number.isFinite(q) || !Number.isFinite(e)) return;                       // malformed tick
        const last = s.ticks[s.ticks.length - 1]; if (last && e <= last.e) return;   // duplicate / out-of-order protection
        const x = { q, e, d: E.digitOf(q, this.dec(t.symbol)), at: Date.now() };
        s.ticks.push(x); if (s.ticks.length > CAP) s.ticks.splice(0, s.ticks.length - CAP);
        s.lastAt = Date.now(); this.tickCount++;
        if (s.stale) { s.stale = false; log(`${s.sym}: stream recovered.`, "win"); }
        s.subs.forEach(fn => { try { fn(x, s); } catch (err) { console.error(err); } });
    },
    fresh(sym) { const s = this.stores.get(sym); if (!s || !s.lastAt || s.stale) return false; return Date.now() - s.lastAt < Math.max(SET.staleSec * 1000, (/^1HZ/.test(sym) ? 1 : 2) * 5000); },
    health() {
        if (!this.tp()) return;
        const now = Date.now();
        for (const s of this.stores.values()) {
            if (!s.subs.size) continue;
            if (!s.subId) { if (!s.pending && (!s.failAt || now - s.failAt > 6000)) this.ensure(s); continue; }
            if (!s.stale && !this.fresh(s.sym)) {
                s.stale = true; log(`${s.sym}: no tick for ${Math.round((now - s.lastAt) / 1000)}s — stale data, resubscribing.`, "warn");
                const id = s.subId, t = s.tp; s.subId = null;
                if (id && t && t.on && id !== "stream") t.send({ forget: id }, { timeout: 4000 }).catch(() => { });
                this.ensure(s); EXEC.onStale(s.sym);
            }
        }
    },
    async discover() {
        const t = this.tp();
        if (!t || t === DEMO) { this.syms = KNOWN.slice(); return; }
        try {
            let r;
            try { r = await t.send({ active_symbols: "brief" }, { timeout: 10000, type: "active_symbols" }); }
            catch { r = await t.send({ active_symbols: "brief", product_type: "basic" }, { timeout: 10000, type: "active_symbols" }); }
            const L = (r.active_symbols || []).filter(a => /^(R_\d+|1HZ\d+V)$/.test(a.symbol || a.underlying_symbol || ""));
            if (!L.length) throw new Error("no volatility indices listed");
            L.forEach(a => {
                const sym = a.symbol || a.underlying_symbol, pip = Number(a.pip ?? a.pip_size), dec = pip > 0 && pip < 1 ? Math.round(-Math.log10(pip)) : undefined;
                this.info[sym] = { ...(this.info[sym] || {}), name: a.display_name || a.underlying_symbol_name || NAMES[sym] || sym, ...(dec != null ? { dec } : {}), open: a.exchange_is_open !== 0 };
            });
            this.syms = L.filter(a => a.exchange_is_open !== 0 && a.is_trading_suspended !== 1).map(a => a.symbol || a.underlying_symbol).sort(symSort);
            this.discovered = true; log(`Market discovery: ${this.syms.length} digit-compatible volatility markets active.`, "win");
        } catch (e) { this.syms = KNOWN.slice(); log(`Market discovery unavailable (${errText(e)}) — using the known volatility list.`, "warn"); }
    },
    ds(sym, ticks) { return E.mkDS(sym, ticks.map(t => t.q), ticks.map(t => t.e), this.dec(sym)); }
};
function setSource() {
    const want = authValid() || PUB ? "DERIV" : "DEMO";
    if (MD.src !== want) { MD.reset(want); log(want === "DEMO" ? "Data source → DEMO feed (synthetic ticks for exploring the lab — sign in to analyse real Deriv data)." : "Data source → Deriv."); }
    if (want === "DERIV") { if (authValid()) TRADE.open(); else if (PUB) PUB.open(); }
    topUI();
}

/* ---------- payouts: real proposals when available, labelled estimates otherwise ---------- */
const PAY = {
    map: ls.get("cat-pay", {}), calAt: 0, busy: false,
    key: (c, b) => `${c}|${b == null ? "" : b}`,
    ok(v) { return v && v.d === SET.duration && Date.now() - v.at < 12 * 3600e3; },
    ratio(c, b) { const v = this.map[this.key(c, b)]; return this.ok(v) ? { r: v.r, src: "live" } : { r: E.estRatio(c, b, SET.margin), src: "estimate" }; },
    table() { const o = {}; for (const k in this.map) if (this.ok(this.map[k])) o[k] = this.map[k].r; return o; },
    liveCount() { return Object.keys(this.table()).length; },
    async quote(sym, c, b, stake) {
        const t = MD.src === "DEMO" ? DEMO : TRADE.on ? TRADE : null;
        if (!t) throw new Error("Not connected — no proposal available.");
        const p = { proposal: 1, amount: round2(stake), basis: "stake", currency: ACC.cur || "USD", underlying_symbol: sym, contract_type: c, duration: SET.duration, duration_unit: "t" };
        if (b != null) p.barrier = String(b);
        const r = await t.send(p, { timeout: 7000, type: "proposal" }), pr = r.proposal;
        const ask = Number(pr?.ask_price), payout = Number(pr?.payout);
        if (!pr?.id || !(ask > 0) || !(payout > 0)) throw new Error("Invalid proposal (no id / price / payout).");
        const q = { id: String(pr.id), ask, payout, r: payout / ask, longcode: pr.longcode || "", at: Date.now(), src: t === DEMO ? "estimate" : "live" };
        if (t !== DEMO) { this.map[this.key(c, b)] = { r: q.r, at: q.at, d: SET.duration }; ls.set("cat-pay", this.map); }
        return q;
    },
    async calibrate(sym) {
        if (this.busy || MD.src !== "DERIV" || !TRADE.on) return;
        this.busy = true;
        const tg = E.targets({ experimental: SET.experimental }); let ok = 0;
        log(`Loading live payouts for ${tg.length} digit contracts…`);
        try {
            for (const [c, b] of tg) { if (!TRADE.on) break; try { await LIM.run(() => this.quote(sym || "R_100", c, b, 10)); ok++; } catch (e) { if (classify(e) === "rate") await sleep(2000); } }
        } finally { this.busy = false; }
        this.calAt = Date.now();
        log(`Live payouts loaded for ${ok}/${tg.length} contracts — EV now uses real payout data.`, ok ? "win" : "warn"); render();
    }
};

/* ---------- background computation: the engine runs in a Web Worker so big searches never freeze the UI ---------- */
const JOBS = {
    w: null, seq: 0, cb: new Map(), ok: false,
    init() {
        try {
            const src = `${CatEngine.toString()}\nconst E = CatEngine();\nself.onmessage = ev => { const { id, type, args } = ev.data; try { const res = E[type](...args, p => self.postMessage({ id, prog: p })); self.postMessage({ id, res }); } catch (e) { self.postMessage({ id, err: String((e && e.message) || e) }); } };`;
            this.w = new Worker(URL.createObjectURL(new Blob([src], { type: "text/javascript" })));
            this.w.onmessage = ev => {
                const { id, res, err, prog } = ev.data, c = this.cb.get(id); if (!c) return;
                if (prog) { c.prog?.(prog); return; }
                this.cb.delete(id); err ? c.rej(new Error(err)) : c.res(res);
            };
            this.w.onerror = e => { log(`Worker error → ${e.message}`, "error"); for (const c of this.cb.values()) c.rej(new Error("worker crashed")); this.cb.clear(); this.w = null; this.ok = false; };
            this.ok = true;
        } catch (e) { this.w = null; this.ok = false; log("Web Worker unavailable — analysis runs on the main thread.", "warn"); }
    },
    run(type, args, prog) {
        const id = ++this.seq;
        if (!this.w) return new Promise((res, rej) => setTimeout(() => { try { res(E[type](...args, prog || (() => { }))); } catch (e) { rej(e); } }, 30));
        return new Promise((res, rej) => { this.cb.set(id, { res, rej, prog }); this.w.postMessage({ id, type, args }); });
    }
};
async function job(label, type, args, onProg) {
    const j = { label, p: 0, msg: "", t0: Date.now() }; APP.jobs.push(j); jobUI(); topUI();
    try {
        return await JOBS.run(type, args, p => { j.p = p.p ?? j.p; j.msg = p.msg || j.msg; onProg?.(p); jobUI(); });
    } catch (e) { log(`${label} failed → ${errText(e)}`, "error"); toast(`${label} failed: ${errText(e)}`, 4000, "bad"); throw e; }
    finally { APP.jobs.splice(APP.jobs.indexOf(j), 1); jobUI(); topUI(); }
}
/* ================================================================
   APPLICATION STATE
================================================================ */
const LABD = { market: SETD.defMarket, contract: "DIGITOVER", barrier: 1, window: 1000, conds: [{ f: "dist", w: 50, op: ">=", t: 1, step: 0.25 }, { f: "trend", op: "abs>=", t: 1, step: 0.25 }], cooldown: 0, stake: 1, martMode: "OFF", martSteps: 2, martMult: 2, martAuto: false };
const APP = {
    view: ls.get("cat-view", "overview"), focus: ls.get("cat-focus", SET.defMarket), jobs: [],
    dig: { win: SET.defWindow, src: "live", follow: true, pat: "", an: null, fix: null, at: 0 },
    scan: { rows: {}, at: 0, running: false, done: 0, total: 0, filter: "", status: "ALL", fav: false, sort: "score", dir: -1, contract: "", ticks: SET.scanTicks },
    favs: new Set(ls.get("cat-favs", [])),
    best: null, arena: null, arenaSort: "rank", mart: null, plan: null, sim: null, opt: null, rb: null, livechk: null, selftest: null, lastCmd: null, steps: null,
    lab: Object.assign({}, LABD, ls.get("cat-labf", {})),
    arenaF: Object.assign({ market: SET.defMarket, contract: "DIGITOVER", barrier: "", window: 1000, depth: "full" }, ls.get("cat-arenaf", {})),
    martF: Object.assign({ src: "", market: SET.defMarket, window: 2000, stake: SET.defStake, mult: SET.martMult, auto: SET.martAuto, timing: SET.martTiming, steps: SET.martSteps, maxStake: SET.maxStake, maxCycleLoss: SET.maxCycleLoss, sessionLoss: SET.sessionLoss, balance: SET.balance, riskTol: 5, runs: 1000, target: SET.target }, ls.get("cat-martf", {})),
    planF: Object.assign({ market: SET.defMarket, contract: "ANY", barrier: "", window: SET.defWindow, goalType: "PROFIT_TARGET", goalValue: SET.target, stake: SET.defStake, martOn: false, martSteps: SET.martSteps, martTiming: SET.martTiming, martMult: SET.martMult, martAuto: SET.martAuto, rank: "overall" }, ls.get("cat-planf", {})),
    lib: ls.get("cat-lib", []), hist: ls.get("cat-hist", [])
};
const saveForms = () => { ls.set("cat-labf", APP.lab); ls.set("cat-arenaf", APP.arenaF); ls.set("cat-martf", APP.martF); ls.set("cat-planf", APP.planF); };

/* ---------- history (analysis runs, tests, discoveries, plans, scans, sessions) ---------- */
function compactArena(A) {
    if (!A) return null;
    const c = {}; Object.keys(A.cats || {}).forEach(k => { c[k] = E.slim(A.cats[k]); });
    return { sym: A.sym, n: A.n, window: A.window, segs: A.segs, total: A.total, validN: A.validN, candN: A.candN, luck: A.luck, cats: c, results: A.results.slice(0, 40).map(E.slim), depth: A.depth, at: A.at, brief: A.brief, F: A.F };
}
function addHist(kind, title, summary, data) {
    const rec = { id: uid(), t: Date.now(), kind, title, summary, data };
    APP.hist.unshift(rec); if (APP.hist.length > 40) APP.hist.length = 40;
    saveHist(); return rec;
}
function saveHist() {
    for (let k = 0; k < 8; k++) {
        try { localStorage.setItem("cat-hist", JSON.stringify(APP.hist)); return; }
        catch { APP.hist = APP.hist.slice(0, Math.max(1, Math.floor(APP.hist.length * 0.7))); }
    }
}
/* ---------- strategy library with versioning ---------- */
function saveStrategy(R, market, status) {
    const s = R.s, same = APP.lib.filter(x => x.key === s.id), version = same.length ? Math.max(...same.map(x => x.version)) + 1 : 1;
    const e = { uid: uid(), key: s.id, version, created: Date.now(), s, market, contract: s.contract, barrier: s.barrier, perf: R.m ? { n: R.m.n, wr: R.m.wr, evUnit: R.m.evUnit, maxDD: R.m.maxDD, maxLS: R.m.maxLS, oos: R.seg?.oos?.n ? R.seg.oos.evUnit : null, conf: R.v?.conf, score: R.score } : null, status: status || (R.v?.tradable ? "VALIDATED" : R.m ? "TESTING" : "DRAFT") };
    APP.lib.unshift(e); ls.set("cat-lib", APP.lib);
    log(`Saved ${e.key} v${version} (${e.status}).`, "win"); toast(`Saved ${e.key} · v${version}`, 2200, "ok");
    return e;
}

/* ================================================================
   EXECUTION ENGINE — paper + live share one decision pipeline; live always needs explicit authorization
================================================================ */
const EXEC = {
    S: null, unsub: null, busy: false,
    restore() {
        const s = ls.get("cat-session", null); if (!s) return;
        if (s.state !== "STOPPED") { s.state = "PAUSED"; s.why = "page reloaded"; s.pausedAt = Date.now(); s.autoResume = s.mode === "PAPER" && SET.autoResume; }
        s.liveAuth = false; this.S = s;
        if (s.state !== "STOPPED") { this.attach(); log(`Restored ${s.mode} session on ${s.sym} (paused: page reloaded${s.autoResume ? " — resumes when data is fresh" : ""}).`, "warn"); }
    },
    save() { if (this.S) ls.set("cat-session", { ...this.S, trades: this.S.trades.slice(-300), events: this.S.events.slice(0, 60) }); },
    attach() { this.unsub?.(); this.unsub = MD.subscribe(this.S.sym, (x, st) => this.onTick(x, st)); },
    detach() { this.unsub?.(); this.unsub = null; },
    ev(text, cls = "info") { const S = this.S; if (S) { S.events.unshift({ t: Date.now(), text, cls }); if (S.events.length > 120) S.events.length = 120; } log(text, cls === "trade" ? "trade" : cls); },
    active() { return Boolean(this.S && this.S.state !== "STOPPED"); },
    start(plan, mode, o = {}) {
        if (this.active()) { toast("A session is already active — stop it first.", 3000, "bad"); return false; }
        const R = plan.R || plan.sandbox; if (!R) { toast("No strategy in this plan.", 2500, "bad"); return false; }
        if (mode === "LIVE" && (!plan.tradable || o.liveAuth !== true)) { toast("LIVE needs a proven plan and explicit confirmation.", 3500, "bad"); return false; }
        if (mode === "PAPER" && !plan.tradable && !(plan.prelim && SET.allowPrelimPaper) && !SET.paperBypass) { toast("Nothing validated to paper-trade. Enable the paper sandbox in Settings to test the engine anyway.", 4000, "bad"); return false; }
        const rr = PAY.ratio(R.s.contract, R.s.barrier), wrRef = R.seg?.oos?.n >= SET.minOos ? R.seg.oos.wr : R.m.wr;
        const bal0 = mode === "LIVE" ? ACC.bal : SET.balance;
        this.S = {
            id: uid(), mode, state: "RUNNING", why: "", t0: Date.now(), sym: plan.market, s: R.s, R: E.slim(R), conf: R.v?.conf || "—", tradable: Boolean(plan.tradable), valid: Boolean(R.v?.valid), bypass: mode === "PAPER" && !plan.tradable && !(plan.prelim && SET.allowPrelimPaper),
            stake: plan.stake, mart: plan.mart || { mode: "OFF", steps: 0 }, goal: plan.goal, stops: { sessionLoss: plan.sessionLoss, maxStake: plan.maxStake, maxCycleLoss: plan.maxCycleLoss },
            settle: SET.settle, bal0, bal: bal0, pl: 0, peak: 0, dd: 0, maxDD: 0, wins: 0, losses: 0, n: 0, opp: 0, rej: 0, trades: [], events: [],
            k: 0, cyc: 0, pend: false, lossTick: 0, lossReg: -1, regCh: false, regCode: 0, reg: "—", tickN: 0, open: null, sig: "WAIT", sigVals: [], checks: [], lastReject: "",
            reval: { at: 0, ev: null, state: "VALID", note: "awaiting first re-validation" }, ratio: rr.r, rSrc: rr.src, wrRef,
            liveAuth: mode === "LIVE", acct: mode === "LIVE" ? { id: ACC.id, type: ACC.type } : null, lastTickAt: Date.now(), pausedAt: 0, planId: plan.id
        };
        this.ev(`${mode} session started · ${plan.market} · ${cl(R.s.contract, R.s.barrier)} · ${R.s.id}${this.S.bypass ? " · SANDBOX (unvalidated)" : !plan.tradable ? " · PRELIMINARY hypothesis" : ""}`, "trade");
        this.attach(); this.save(); go("exec"); topUI();
        return true;
    },
    onTick(x, st) {
        const S = this.S; if (!S || S.state === "STOPPED") return;
        S.tickN++; S.lastTickAt = Date.now();
        if (S.open) {
            if (S.open.kind === "paper") {
                S.open.seen++; S.open.path.push(x.d);
                if (S.open.seen >= S.settle) { const win = E.CONTRACTS[S.s.contract].win(x.d, S.s.barrier); this.settle(win ? S.open.stake * (S.open.r - 1) : -S.open.stake, win, x.d, "PAPER"); }
            } else if (Date.now() - S.open.at > 30000 && !S.open.polled) { S.open.polled = true; this.pollContract(); }
            if (S.open) { scheduleLive(); return; }
        }
        if (S.state === "STOPPING") { this.finalize(S.stopReq.why, S.stopReq.good); return; }
        if (S.state === "PAUSED") { this.tryResume(); scheduleLive(); return; }
        if (S.tickN % 50 === 0) this.revalidate(st);
        if (S.state === "RUNNING") this.evaluate(x, st);
        scheduleLive();
    },
    async evaluate(x, st) {
        const S = this.S; if (this.busy || !S || S.state !== "RUNNING" || S.open) return;
        const ticks = st.ticks.slice(-1600);
        if (ticks.length < 120) { S.sig = "WAIT"; S.sigNote = "warming up"; return; }
        const L = E.liveSignal(MD.ds(S.sym, ticks), S.s);
        S.sigVals = L.vals; S.reg = L.regLabel; S.regCode = L.reg; S.sigNote = "";
        if (S.pend && !S.regCh && L.reg !== S.lossReg) S.regCh = true;
        if (L.pass) S.opp++;
        const m = S.mart, mon = m && m.mode !== "OFF" && m.steps > 0;
        let want = false, why = "signal";
        if (S.pend && mon) {
            if (m.mode === "IMMEDIATE_NEXT_TICK") { want = true; why = "recovery · next tick"; }
            else if (m.mode === "SKIP_ONE") { if (S.tickN > S.lossTick) { want = true; why = "recovery · skipped one tick"; } }
            else if (m.mode === "NEXT_VALID_SIGNAL") { if (L.pass) { want = true; why = "recovery · next valid signal"; } }
            else if (m.mode === "REGIME_RESET") { if (S.regCh && L.pass) { want = true; why = "recovery · after regime reset"; } }
        } else if (L.pass) want = true;
        S.sig = S.reval.state === "INVALID" ? "INVALID" : !want ? "WAIT" : S.reval.state === "WEAKENING" ? "WEAKENING" : "VALID";
        if (!want) return;
        this.busy = true;
        try { await this.pipeline(x, why, L.pass); } catch (e) { this.ev(`Pipeline error → ${errText(e)}`, "error"); } finally { this.busy = false; scheduleLive(); }
    },
    async pipeline(x, why, pass) {
        const S = this.S, s = S.s, C = [];
        const add = (k, ok, note) => { C.push({ k, ok: Boolean(ok), note }); return Boolean(ok); };
        const fin = ok => {
            S.checks = C; S.lastEval = Date.now();
            if (!ok) { S.rej++; const f = C.find(c => !c.ok), r = f ? `${f.k}: ${f.note}` : ""; if (r !== S.lastReject) { this.ev(`Entry rejected — ${r}`, "warn"); S.lastReject = r; } }
            return ok;
        };
        const mon = S.mart && S.mart.mode !== "OFF" && S.mart.steps > 0;
        let stake = S.pend && mon ? E.martStake(S.mart, S.stake, S.ratio, S.k, S.cyc) : S.stake;
        if (S.pend && mon && (stake > S.stops.maxStake + 1e-9 || S.cyc + stake > S.stops.maxCycleLoss + 1e-9)) {
            this.ev(`Recovery stake ${money(stake)} would breach the risk budget — Martingale cycle abandoned.`, "warn");
            S.pend = false; S.k = 0; S.cyc = 0; stake = S.stake;
            if (!pass) return fin(false);
            why = "signal (recovery abandoned at cap)";
        }
        if (!add("MARKET VALID", MD.src === "DEMO" || MD.syms.includes(S.sym), S.sym)) return fin(false);
        const fresh = MD.fresh(S.sym) && (S.mode !== "LIVE" || MD.src === "DERIV");
        if (!add("DATA VALID", fresh, fresh ? `fresh · ${MD.src}` : "stale or wrong source")) return fin(false);
        const stratOK = S.reval.state !== "INVALID" || S.bypass;
        if (!add("STRATEGY VALID", stratOK && (S.tradable || S.mode === "PAPER"), `${S.bypass ? "SANDBOX · " : ""}${S.conf}${S.reval.state !== "VALID" ? " · " + S.reval.state : ""}`)) return fin(false);
        add("ENTRY CONDITIONS VALID", true, why);
        let q;
        try { q = await PAY.quote(S.sym, s.contract, s.barrier, stake); }
        catch (e) { add("PAYOUT VALID", false, `proposal failed: ${errText(e)}`); if (classify(e) === "contract") this.stop(`contract not offered: ${errText(e)}`); return fin(false); }
        if (this.S !== S || S.state !== "RUNNING" || S.open) return fin(false);
        S.ratio = q.r; S.rSrc = q.src;
        if (!add("PAYOUT VALID", q.r >= SET.minPayout, `${q.r.toFixed(3)}× (${q.src})`)) return fin(false);
        const ev = S.wrRef * q.r - 1;
        if (!add("EV VALID", ev > 0 || S.bypass, `${sg(ev)} per $1 at a ${pc(S.wrRef)} reference win rate`)) return fin(false);
        const bal = S.mode === "LIVE" ? ACC.bal : S.bal;
        if (!add("RISK VALID", S.pl - stake >= -S.stops.sessionLoss - 1e-9, `P/L ${money(S.pl)} · session limit -${money(S.stops.sessionLoss)}`)) { this.stop("session loss limit would be exceeded"); return fin(false); }
        if (!add("MARTINGALE VALID", !S.pend || (S.k <= S.mart.steps && stake <= S.stops.maxStake + 1e-9), S.pend ? `step ${S.k}/${S.mart.steps} · ${money(stake)}` : mon ? "armed — no recovery pending" : "off")) return fin(false);
        if (!add("STAKE VALID", stake >= 0.35 && stake <= bal + 1e-9, `${money(stake)} · balance ${money(bal)}`)) { if (stake > bal) this.stop("insufficient balance"); return fin(false); }
        const authOK = S.mode === "PAPER" || (S.liveAuth && TRADE.on && authValid() && ACC.id === S.acct?.id);
        if (!add("AUTHORIZATION VALID", authOK, S.mode === "PAPER" ? "paper — no real money" : authOK ? `LIVE · ${ACC.type.toUpperCase()} ${ACC.id}` : "live authorization missing")) return fin(false);
        add("EXECUTE", true, `${S.mode} · ${money(stake)}`);
        fin(true);
        if (S.mode === "PAPER") {
            S.open = { kind: "paper", seen: 0, stake, r: q.r, payout: round2(stake * q.r), at: Date.now(), e: x.e, ed: x.d, step: S.k, why, path: [] };
            this.ev(`PAPER ${cl(s.contract, s.barrier)} · ${money(stake)} @ ${q.r.toFixed(3)}× · signal digit ${x.d} · ${why}`, "trade");
        } else await this.buy(q, stake, x, why);
        this.save(); beep(740);
    },
    async buy(q, stake, x, why) {
        const S = this.S, s = S.s; let r;
        this.ev(`LIVE BUY ${cl(s.contract, s.barrier)} · ${S.sym} · ${money(q.ask)}`, "trade");
        try { r = await TRADE.send({ buy: q.id, price: Math.ceil(q.ask * (1 + SLIP) * 100) / 100, subscribe: 1 }, { timeout: 8000, type: "buy" }); }
        catch (e) {
            const k = classify(e);
            if (k === "timeout" || k === "network") { this.pause("BUY unconfirmed — check your Deriv statement, then resume"); this.ev("BUY unconfirmed (timeout / network) — session paused so it can never double-trade.", "error"); return; }
            if (k === "balance") { this.stop("insufficient balance"); return; }
            this.ev(`BUY refused → ${errText(e)}`, "error"); S.rej++; return;
        }
        const id = Number(r.buy?.contract_id);
        if (!Number.isInteger(id) || id <= 0) { this.ev(`Invalid contract_id: ${r.buy?.contract_id}`, "error"); return; }
        S.open = { kind: "live", id, stake: num(r.buy.buy_price, stake), payout: num(r.buy.payout, q.payout), r: q.r, at: Date.now(), e: x.e, ed: x.d, step: S.k, why, sub: r.subscription?.id || null, path: [] };
        if (num(r.buy.balance_after, NaN) >= 0) ACC.bal = num(r.buy.balance_after);
        this.ev(`LIVE BUY ACCEPTED → contract ${id}`, "trade"); this.save();
    },
    onContract(m) {
        const k = m.proposal_open_contract, S = this.S;
        if (!k || !S || !S.open || S.open.kind !== "live" || Number(k.contract_id) !== S.open.id) return;
        const f = (v, d) => (v === null || v === undefined || v === "" || !Number.isFinite(Number(v)) ? d : Number(v));
        S.open.live = f(k.profit, S.open.live);
        const fin = Number(k.is_expired) === 1 || Number(k.is_sold) === 1 || ["won", "lost", "sold"].includes(String(k.status || "").toLowerCase());
        if (fin && !S.open.done) {
            S.open.done = true;
            const profit = f(k.profit, f(k.sell_price, 0) - f(k.buy_price, S.open.stake));
            const xd = k.exit_tick != null ? E.digitOf(Number(k.exit_tick), MD.dec(S.sym)) : null, sub = S.open.sub;
            if (sub) TRADE.send({ forget: sub }, { timeout: 4000 }).catch(() => { });
            this.settle(profit, profit > 0, xd, `CONTRACT ${S.open.id}`);
        }
        scheduleLive();
    },
    async pollContract() {
        const S = this.S; if (!S?.open || S.open.kind !== "live" || !TRADE.on) return;
        try { const r = await TRADE.send({ proposal_open_contract: 1, contract_id: S.open.id, subscribe: 1 }, { timeout: 8000, type: "contract" }); if (S.open) S.open.sub = r.subscription?.id || S.open.sub; this.onContract(r); }
        catch (e) { this.ev(`Contract monitor → ${errText(e)}`, "warn"); }
    },
    settle(profit, win, xd, label) {
        const S = this.S, o = S.open; S.open = null;
        profit = round2(profit);
        S.pl = round2(S.pl + profit); S.n++; if (win) S.wins++; else S.losses++;
        if (S.mode === "PAPER") S.bal = round2(S.bal + profit);
        S.peak = Math.max(S.peak, S.pl); S.dd = round2(S.peak - S.pl); S.maxDD = Math.max(S.maxDD, S.dd);
        S.trades.push({ t: Date.now(), ed: o.ed, xd, stake: o.stake, r: o.r, win, pnl: profit, step: o.step, why: o.why, label, path: o.path });
        this.ev(`${label} ${win ? "WIN" : "LOSS"} ${profit >= 0 ? "+" : ""}${money(profit)} · exit digit ${xd ?? "?"} · session ${money(S.pl)}`, win ? "win" : "warn"); beep(win ? 988 : 330);
        const m = S.mart, mon = m && m.mode !== "OFF" && m.steps > 0;
        if (win) { S.k = 0; S.cyc = 0; S.pend = false; }
        else {
            S.cyc = round2(S.cyc + o.stake);
            if (mon && S.k < m.steps) { S.k++; S.pend = true; S.lossTick = S.tickN; S.lossReg = S.regCode; S.regCh = false; this.ev(`Martingale recovery step ${S.k}/${m.steps} armed · ${MART_LABEL[m.mode]}.`); }
            else { if (mon) this.ev(`Martingale cycle exhausted after ${m.steps} step(s) — cycle loss ${money(S.cyc)}.`, "warn"); S.k = 0; S.cyc = 0; S.pend = false; }
        }
        if (S.state === "STOPPING") return this.finalize(S.stopReq.why, S.stopReq.good);
        this.checkGoals(); this.save();
    },
    checkGoals() {
        const S = this.S; if (!S || S.state === "STOPPED" || S.state === "STOPPING") return;
        if (S.pl <= -S.stops.sessionLoss + 1e-9) return this.stop(`session loss limit reached (${money(S.pl)})`);
        const g = S.goal; if (!g) return;
        const v = Number(g.value);
        if (g.type === "PROFIT_TARGET" && S.pl >= v) return this.stop(`profit target ${money(v)} reached`, true);
        if (g.type === "WIN_COUNT" && S.wins >= v) return this.stop(`${v} wins reached`, true);
        if (g.type === "TRADE_COUNT" && S.n >= v) return this.stop(`${v} trades completed`, true);
        if (g.type === "LOSS_LIMIT" && S.pl <= -v) return this.stop(`loss limit ${money(v)} reached`);
        if (g.type === "TIME_LIMIT" && Date.now() - S.t0 >= v * 60000) return this.stop(`time limit of ${v} min reached`, true);
    },
    revalidate(st) {
        const S = this.S, ticks = st.ticks.slice(-1200); if (ticks.length < 400) return;
        try {
            const R = E.evalStrat(MD.ds(S.sym, ticks), S.s, ecfg({ holdout: false }));
            const n = R.m.n, ev = n >= 15 ? R.m.wr * S.ratio - 1 : null, evHi = n >= 15 ? R.m.wrHi * S.ratio - 1 : null, prev = S.reval.state;
            let state = "VALID", note = n >= 15 ? `rolling ${n} trades · ${pc(R.m.wr)} · EV ${sg(ev)}` : `only ${n} rolling trades`;
            if (evHi !== null && evHi < 0) state = "INVALID"; else if (ev !== null && ev < 0) state = "WEAKENING";
            if (S.ratio < SET.minPayout) { state = "INVALID"; note = `payout ${S.ratio.toFixed(3)}× below minimum`; }
            S.reval = { at: Date.now(), ev, state, note, n };
            if (state !== prev) this.ev(`Re-validation: ${prev} → ${state} (${note}).`, state === "INVALID" ? "error" : state === "WEAKENING" ? "warn" : "win");
            if (state === "INVALID" && !S.bypass && !S.open) this.stop("strategy invalidated by live re-validation");
        } catch (e) { console.error(e); }
    },
    pause(why) { const S = this.S; if (!S || S.state !== "RUNNING") return; S.state = "PAUSED"; S.why = why; S.pausedAt = Date.now(); this.ev(`Session paused — ${why}.`, "warn"); this.save(); scheduleLive(); topUI(); },
    tryResume() {
        const S = this.S; if (!S || S.state !== "PAUSED") return;
        const auto = /connection|stale/.test(S.why) || (/reloaded/.test(S.why) && S.autoResume);
        if (!auto) return;
        if (/connection|stale/.test(S.why) && Date.now() - S.pausedAt > SET.graceSec * 1000) return;
        if (S.mode === "LIVE" && (!TRADE.on || !S.liveAuth)) return;
        if (!MD.fresh(S.sym)) return;
        const gap = Math.round((Date.now() - S.pausedAt) / 1000);
        S.state = "RUNNING"; this.ev(`Session continued after ${S.why} (${gap}s gap).`, "win"); S.why = ""; S.pausedAt = 0; S.autoResume = false; this.save(); topUI();
    },
    resume() {
        const S = this.S; if (!S || S.state !== "PAUSED") return;
        if (S.mode === "LIVE" && !S.liveAuth) return void openLiveConfirm({ resume: true });
        if (!MD.fresh(S.sym)) return void toast("Waiting for fresh market data…", 2500, "bad");
        S.state = "RUNNING"; S.why = ""; S.pausedAt = 0; this.ev("Session resumed by user.", "win"); this.save(); render();
    },
    stop(why, good = false) {
        const S = this.S; if (!S || S.state === "STOPPED") return;
        if (S.open) { S.state = "STOPPING"; S.stopReq = { why, good }; this.ev(`Stopping (${why}) — waiting for the open contract to settle.`, "warn"); this.save(); scheduleLive(); return; }
        this.finalize(why, good);
    },
    finalize(why, good) {
        const S = this.S; S.state = "STOPPED"; S.why = why; S.t1 = Date.now(); S.liveAuth = false; this.detach();
        this.ev(`Session stopped — ${why}. ${S.n} trades · ${S.wins}W/${S.losses}L · P/L ${money(S.pl)}.`, good ? "win" : "warn");
        toast(`Session stopped: ${why}`, 4000, good ? "ok" : "bad");
        addHist("session", `${S.mode} session · ${S.sym} · ${cl(S.s.contract, S.s.barrier)}`, `${why} · ${S.n} trades · ${S.wins}W/${S.losses}L · ${money(S.pl)}`, { ...S, trades: S.trades.slice(-200), events: S.events.slice(0, 60) });
        this.save(); render();
    },
    onLinkDown() { const S = this.S; if (S && S.state === "RUNNING" && (S.mode === "LIVE" || MD.src === "DERIV")) this.pause("connection lost"); },
    onStale(sym) { const S = this.S; if (S && S.state === "RUNNING" && S.sym === sym) this.pause("data stale"); },
    onReconnect() { const S = this.S; if (S?.open?.kind === "live") this.pollContract(); },
    timer() {
        const S = this.S; if (!S || S.state === "STOPPED") return;
        if (S.state === "PAUSED" && /connection|stale/.test(S.why) && Date.now() - S.pausedAt > SET.graceSec * 1000) this.stop(`${S.why} — ${SET.graceSec}s grace period expired`);
        if (S.state === "RUNNING") this.checkGoals();
        if (S.state === "RUNNING" && !MD.fresh(S.sym) && S.lastTickAt && Date.now() - S.lastTickAt > Math.max(SET.staleSec * 1000, 10000)) this.pause("data stale");
    }
};

/* ================================================================
   ACTIONS — every button, template and natural-language command lands here
================================================================ */
async function getDS(sym, count) {
    if (!MD.tp()) throw new Error(authValid() ? "Deriv link is reconnecting — try again in a moment." : "No market-data connection.");
    const ticks = await MD.load(sym, count);
    if (ticks.length < Math.min(count, 60)) throw new Error(`Only ${ticks.length} ticks available for ${sym}.`);
    return MD.ds(sym, ticks);
}
const PLAN_STEPS = ["Scan the selected market(s)", "Collect tick data", "Analyse digits", "Analyse sequences", "Analyse transitions", "Analyse trend", "Classify regime", "Generate strategies", "Simulate strategies", "Validate out-of-sample", "Test parameter robustness", "Test risk", "Compare Martingale OFF / ON", "Rank strategies", "Produce the strongest setup"];
function stepsInit() { APP.steps = PLAN_STEPS.map(t => ({ t, s: "wait", note: "" })); }
function stepTo(n, note) { if (!APP.steps) return; APP.steps.forEach((x, i) => { if (i < n - 1 && x.s !== "ok") x.s = "ok"; }); const x = APP.steps[n - 1]; if (x) { x.s = "run"; if (note) x.note = note; } scheduleLive(); }
function stepOk(n, note) { const x = APP.steps?.[n - 1]; if (x) { x.s = "ok"; if (note) x.note = note; } scheduleLive(); }

async function runPlan(cmd) {
    if (APP.planBusy) return toast("The planner is already running.", 2000);
    const F = APP.planF; cmd = cmd || {};
    const window = cmd.analysisTicks || Number(F.window) || SET.defWindow;
    const contract = cmd.contractType || (F.contract !== "ANY" ? F.contract : null);
    const barrier = cmd.barrier ?? (F.barrier !== "" && F.barrier != null ? Number(F.barrier) : null);
    const mart = cmd.martingale || { enabled: Boolean(F.martOn), steps: Number(F.martSteps), timing: F.martTiming };
    const goal = cmd.objective || { type: F.goalType, value: Number(F.goalValue) };
    const rank = cmd.rank && cmd.rank !== "overall" ? cmd.rank : F.rank;
    const all = Boolean(cmd.allMarkets) || F.market === "ALL";
    let sym = cmd.market || (F.market !== "ALL" ? F.market : null) || APP.focus;
    APP.planBusy = true; stepsInit(); APP.plan = null; go("plan");
    try {
        if (all) { stepTo(1, "scanning every market…"); const top = await scanMarkets({ contract: contract || "", quiet: true }); if (top) sym = top.sym; stepOk(1, `${sym} ranked first`); }
        else stepOk(1, sym);
        stepTo(2, `${sym}…`);
        const hold = window < 1000 ? SET.holdoutTicks : 0, ds = await getDS(sym, window + hold);
        stepOk(2, `${ds.n} ticks${hold ? ` (${window} discovery + ${ds.n - window} earlier holdout)` : ""}`);
        const stake = Number(F.stake) || SET.defStake;
        const o = ecfg({ window, families: all ? MD.syms.length : 1, contract: contract || undefined, barrier: barrier ?? undefined, stake, holdout: hold > 0, steps: mart.steps || SET.martSteps, timing: mart.timing || SET.martTiming, mult: Number(F.martMult) || SET.martMult, auto: Boolean(F.martAuto), target: goal.type === "PROFIT_TARGET" ? goal.value : 0 });
        const res = await job(`Best setup · ${sym}`, "bestSetup", [ds, o], p => { if (p.step) stepTo(p.step, p.msg); });
        APP.steps.forEach(x => { x.s = "ok"; });
        res.arena.F = { market: sym, contract: contract || "ANY", barrier: barrier ?? "", window, depth: "full" };
        APP.best = { ...res, sym, window, at: Date.now(), cmd };
        APP.arena = { ...res.arena, sym, brief: res.brief };
        const plan = makePlan(res, { sym, goal, rank, mart, stake, window });
        APP.plan = plan;
        const R = plan.R;
        addHist("plan", `Plan · ${sym} · ${R ? cl(R.s.contract, R.s.barrier) : "no setup"}`, plan.tradable ? `${R.s.id} · ${R.v.conf}` : plan.prelim ? `PRELIMINARY ${R.s.id} · paper only` : "NO VALID SETUP — WAIT",
            { plan: { ...plan, R: E.slim(plan.R), closest: E.slim(plan.closest), sandbox: E.slim(plan.sandbox) }, arena: compactArena(APP.arena), analysis: res.analysis, brief: res.brief, sym, window });
        log(plan.tradable ? `Plan ready: ${R.s.id} on ${sym} (${R.v.conf}).` : `Planner: NO VALID SETUP on ${sym} — WAIT.`, plan.tradable ? "win" : "warn");
        return plan;
    } catch (e) { if (APP.steps) { const r = APP.steps.find(x => x.s === "run"); if (r) { r.s = "bad"; r.note = errText(e); } } toast(errText(e), 4000, "bad"); log(`Planner → ${errText(e)}`, "error"); return null; }
    finally { APP.planBusy = false; render(); }
}
function makePlan(res, ctx) {
    const A = res.arena, C = A.cats;
    const pick = { overall: C.overall, ev: C.ev, winrate: C.winrate, stability: C.stability, safety: C.lowdd || C.stability }[ctx.rank] || C.overall;
    const R = pick || null, cand = R ? null : C.candidate;
    const use = R || cand;
    const plan = { id: uid(), at: Date.now(), market: ctx.sym, window: ctx.window, goal: ctx.goal, rank: ctx.rank, tradable: Boolean(R), prelim: !R && Boolean(cand), R: use, brief: res.brief, reasons: [], stake: ctx.stake, sessionLoss: SET.sessionLoss, maxStake: SET.maxStake, maxCycleLoss: SET.maxCycleLoss, cats: C };
    if (!use) { plan.closest = A.results[0] || null; plan.reasons = plan.closest ? plan.closest.v.why.slice() : ["no strategy produced signals"]; if (SET.paperBypass) plan.sandbox = plan.closest; return plan; }
    if (!R) plan.reasons = use.v.warn.slice();
    const ml = res.mart[use.s.id] || null;
    let mart = { mode: "OFF", steps: 0, mult: Number(APP.planF.martMult) || SET.martMult, auto: Boolean(APP.planF.martAuto), maxStake: SET.maxStake, maxCycleLoss: SET.maxCycleLoss };
    if (ctx.mart && ctx.mart.enabled) {
        const allowed = ml ? ml.recSteps : 0;
        if (allowed > 0) { mart = { ...mart, mode: ctx.mart.timing || SET.martTiming, steps: Math.min(ctx.mart.steps || allowed, allowed) }; plan.martNote = `Martingale ON (${mart.steps} step${mart.steps > 1 ? "s" : ""}, ${MART_LABEL[mart.mode]}). ${ml.rec}`; }
        else plan.martNote = `Martingale requested but kept OFF. ${ml ? ml.rec : ""}`;
    } else plan.martNote = ml ? `Martingale OFF (not requested). Lab verdict: ${ml.rec}` : "Martingale OFF.";
    plan.mart = mart; plan.ml = ml;
    const bal = MD.src === "DERIV" && ACC.bal > 0 ? ACC.bal : SET.balance;
    plan.bank = E.bankroll({ r: use.r, stake: plan.stake, mart, maxStake: SET.maxStake, maxCycleLoss: SET.maxCycleLoss, sessionLoss: SET.sessionLoss, balance: bal });
    if (plan.bank.viol.length) { plan.reasons.unshift(...plan.bank.viol.map(v => `risk too high: ${v}`)); plan.tradable = false; plan.prelim = false; plan.riskBlocked = true; }
    const tickSec = /^1HZ/.test(ctx.sym) ? 1 : 2, tph = use.freq * 3600 / tickSec, ev = use.m.evUnit, v = Number(ctx.goal?.value) || 0;
    plan.expect = { evTrade: ev * plan.stake, tph, ticksPerTrade: use.freq ? 1 / use.freq : null };
    if (ctx.goal?.type === "PROFIT_TARGET" && ev > 0) { plan.expect.trades = Math.ceil(v / (ev * plan.stake)); plan.expect.minutes = tph ? plan.expect.trades / tph * 60 : null; }
    if (ctx.goal?.type === "WIN_COUNT" && use.m.wr > 0) { plan.expect.trades = Math.ceil(v / use.m.wr); plan.expect.minutes = tph ? plan.expect.trades / tph * 60 : null; }
    plan.explain = E.explain(use, { sym: ctx.sym });
    return plan;
}
async function scanMarkets(o = {}) {
    const S = APP.scan; if (S.running) return null;
    if (!MD.tp()) { toast("No market-data connection.", 2500, "bad"); return null; }
    if (o.contract !== undefined) S.contract = o.contract;
    S.running = true; S.done = 0; const syms = MD.syms.slice(); S.total = syms.length;
    if (!o.quiet) render(); else scheduleLive();
    const cnt = Number(S.ticks) || SET.scanTicks; let i = 0;
    log(`Scanning ${syms.length} markets · ${cnt} ticks each · ${S.contract ? E.CONTRACTS[S.contract].short : "all contracts"}…`);
    const worker = async () => {
        while (i < syms.length) {
            const sym = syms[i++];
            S.rows[sym] = { ...(S.rows[sym] || {}), sym, state: "running" }; scheduleLive();
            try {
                const ds = await getDS(sym, cnt);
                const r = await JOBS.run("scanMarket", [ds, ecfg({ window: ds.n, contract: S.contract || undefined, holdout: false, families: syms.length })]);
                S.rows[sym] = { ...r, state: "done" };
            } catch (e) { S.rows[sym] = { sym, state: "error", err: errText(e), status: "INSUFFICIENT DATA" }; log(`Scan ${sym} → ${errText(e)}`, "warn"); }
            S.done++; scheduleLive();
        }
    };
    try { await Promise.all(Array.from({ length: clamp(num(SET.scanConc, 3), 1, 6) }, worker)); }
    finally { S.running = false; S.at = Date.now(); }
    const rows = Object.values(S.rows).filter(r => r.state === "done").sort((a, b) => rankKey(b) - rankKey(a));
    const top = rows[0];
    addHist("scan", `Scan · ${rows.length} markets${S.contract ? " · " + E.CONTRACTS[S.contract].short : ""}`, top ? `${top.sym} · ${top.status} · score ${top.best?.score ?? "—"}` : "no data", { rows: S.rows, at: S.at, contract: S.contract });
    log(top ? `Scan done — strongest: ${top.sym} (${top.status}).` : "Scan done — no data.", "win");
    if (!o.quiet) render();
    return top || null;
}
const STATUS_RANK = { STRONG: 5, PROMISING: 4, NEUTRAL: 3, WEAK: 2, WAIT: 1, "INSUFFICIENT DATA": 0 };
const rankKey = r => (STATUS_RANK[r.status] || 0) * 1000 + (r.best?.score || 0);
let scanTimer = 0;
function scheduleScan() { clearInterval(scanTimer); if (SET.refreshMin > 0) scanTimer = setInterval(() => { if (!APP.scan.running) scanMarkets({ quiet: APP.view !== "scanner" }); }, SET.refreshMin * 60000); }

async function runArena(over = {}) {
    const F = Object.assign(APP.arenaF, over); saveForms();
    const window = Number(F.window) || 1000, hold = window < 1000 ? SET.holdoutTicks : 0;
    go("arena");
    try {
        const ds = await getDS(F.market, window + hold);
        const o = ecfg({ window, contract: F.contract === "ANY" ? undefined : F.contract, barrier: F.barrier === "" || F.barrier == null ? undefined : Number(F.barrier), depth: F.depth, holdout: hold > 0 });
        const A = await job(`Strategy arena · ${F.market}`, "arena", [ds, o]);
        A.brief = E.narrate(A, { sym: F.market });
        APP.arena = { ...A, sym: F.market, F: { ...F } }; APP.rb = null;
        addHist("arena", `Arena · ${F.market} · ${F.contract === "ANY" ? "all contracts" : cl(F.contract, F.barrier === "" ? null : F.barrier)}`, `${A.total} strategies · ${A.validN} proven · ${A.candN} candidates`, compactArena(APP.arena));
        log(`Arena: ${A.total} strategies on ${F.market} · ${A.validN} proven.`, A.validN ? "win" : "info");
    } catch (e) { toast(errText(e), 4000, "bad"); }
    render();
}
function stratSources() {
    const out = [];
    if (APP.plan?.R) out.push({ key: "plan", label: `Plan · ${APP.plan.R.s.id} (${APP.plan.market})`, s: APP.plan.R.s, sym: APP.plan.market });
    (APP.arena?.results || []).slice(0, 10).forEach((R, i) => out.push({ key: `arena:${i}`, label: `Arena #${i + 1} · ${R.s.id} (${APP.arena.sym})`, s: R.s, sym: APP.arena.sym }));
    APP.lib.slice(0, 20).forEach(L => out.push({ key: `lib:${L.uid}`, label: `Library · ${L.key} v${L.version} (${L.market})`, s: L.s, sym: L.market }));
    if (APP.sim?.R) out.push({ key: "lab", label: `Lab · ${APP.sim.R.s.id}`, s: APP.sim.R.s, sym: APP.sim.sym });
    return out;
}
async function runMart(src) {
    const F = APP.martF; saveForms();
    const S = src || stratSources().find(x => x.key === F.src) || stratSources()[0];
    if (!S) return void toast("Run the planner, arena or lab first — the Martingale lab needs a strategy.", 3500, "bad");
    F.src = S.key; if (src?.sym) F.market = src.sym;
    go("mart");
    try {
        const ds = await getDS(F.market, Number(F.window) || 2000);
        const o = ecfg({ stake: Number(F.stake), mult: Number(F.mult), auto: Boolean(F.auto), timing: F.timing, steps: Number(F.steps), maxStake: Number(F.maxStake), maxCycleLoss: Number(F.maxCycleLoss), sessionLoss: Number(F.sessionLoss), balance: Number(F.balance), riskTol: Number(F.riskTol) / 100, runs: Number(F.runs), target: Number(F.target), holdout: false });
        const ML = await job(`Martingale lab · ${S.s.id}`, "martLab", [ds, S.s, o]);
        APP.mart = { ...ML, sym: F.market, label: S.label };
        addHist("mart", `Martingale lab · ${S.s.id} · ${F.market}`, ML.rec, { ...APP.mart });
    } catch (e) { toast(errText(e), 4000, "bad"); }
    render();
}
function labStrat() {
    const F = APP.lab, s = E.mkStrat(F.contract, F.contract === "DIGITODD" || F.contract === "DIGITEVEN" ? null : Number(F.barrier), F.conds.length ? F.conds : [{ f: "always" }], 1);
    s.id = `CUSTOM_${s.id}`; return s;
}
async function labSimulate() {
    const F = APP.lab; saveForms();
    try {
        const ds = await getDS(F.market, Number(F.window) || 1000);
        const mart = F.martMode !== "OFF" ? { mode: F.martMode, steps: Number(F.martSteps), mult: Number(F.martMult), auto: Boolean(F.martAuto), maxStake: SET.maxStake, maxCycleLoss: SET.maxCycleLoss } : null;
        const R = await job("Strategy simulation", "evalStrat", [ds, labStrat(), ecfg({ keep: true, robust: true, mart, stake: Number(F.stake) || 1, cooldown: Number(F.cooldown) || 0, holdout: false })]);
        APP.sim = { R, sym: F.market, at: Date.now(), n: ds.n, mart };
        addHist("test", `Strategy test · ${R.s.id} · ${F.market}`, `${R.m.n} trades · ${pc(R.m.wr)} · EV ${sg(R.m.evUnit)} · ${R.v.conf}`, { R: { ...E.slim(R) }, sym: F.market });
    } catch (e) { toast(errText(e), 4000, "bad"); }
    render();
}
async function labOptimize() {
    const F = APP.lab;
    try { const ds = await getDS(F.market, Number(F.window) || 1000); APP.opt = await job("Parameter sensitivity", "optimize", [ds, labStrat(), ecfg({ holdout: false })]); }
    catch (e) { toast(errText(e), 4000, "bad"); }
    render();
}
async function labAnalyze() {
    const F = APP.lab, st = MD.store(F.market);
    try { if (st.ticks.length < 200) await MD.load(F.market, 1600); APP.livechk = { ...E.liveSignal(MD.ds(F.market, st.ticks.slice(-1600)), labStrat()), at: Date.now(), sym: F.market }; }
    catch (e) { toast(errText(e), 3000, "bad"); }
    render();
}
async function runBaseline(R, sym) {
    try {
        const ds = await getDS(sym, Math.max(1000, Number(APP.arenaF.window) || 1000));
        APP.rb = { ...(await job("Random baseline experiment", "randomBaseline", [ds, R.s, ecfg({ holdout: false, reps: 400, mart: { mode: "NEXT_VALID_SIGNAL", steps: SET.martSteps, mult: SET.martMult, auto: true, maxStake: SET.maxStake, maxCycleLoss: SET.maxCycleLoss } })])), sym };
    } catch (e) { toast(errText(e), 3500, "bad"); }
    render();
}
function startPaper(plan) {
    plan = plan || APP.plan;
    if (!plan) return void toast("Build a plan first — CAT never trades without one.", 3000, "bad");
    EXEC.start(plan, "PAPER");
}
async function openLiveConfirm(o = {}) {
    const S = EXEC.S, resume = o.resume && S && S.mode === "LIVE";
    const plan = resume ? null : (o.plan || APP.plan);
    const fail = msg => { toast(msg, 4500, "bad"); log(`LIVE refused · ${msg}`, "warn"); };
    if (!authValid() || MD.src !== "DERIV") return fail("Sign in with Deriv first — live trading uses your Deriv account.");
    if (!TRADE.on) return fail("The Deriv link is not connected.");
    if (!resume) {
        if (!plan) return fail("Build a plan first.");
        if (!plan.tradable) return fail(plan.prelim ? "This setup is PRELIMINARY — paper only. LIVE needs a proven strategy." : "NO VALID SETUP — CAT will not trade live.");
        if (EXEC.active()) return fail("Stop the current session first.");
    }
    const R = resume ? S.R : plan.R, s = R.s, sym = resume ? S.sym : plan.market, stake = resume ? S.stake : plan.stake, mart = resume ? S.mart : plan.mart;
    let q = null; try { q = await PAY.quote(sym, s.contract, s.barrier, stake); } catch (e) { return fail(`Proposal failed: ${errText(e)}`); }
    const bank = E.bankroll({ r: q.r, stake, mart, maxStake: SET.maxStake, maxCycleLoss: SET.maxCycleLoss, sessionLoss: resume ? S.stops.sessionLoss : plan.sessionLoss, balance: ACC.bal });
    const row = (k, v, cls = "") => `<div class="lm-r"><span>${k}</span><b class="${cls}">${v}</b></div>`;
    $("lmSum").innerHTML = row("Account", `${ACC.type.toUpperCase()} · ${esc(ACC.id)} · ${money(ACC.bal)}`, ACC.type === "real" ? "dn" : "")
        + row("Market", `${sym} · ${esc(MD.name(sym))}`) + row("Contract", esc(cl(s.contract, s.barrier)) + ` · ${SET.duration} tick`) + row("Barrier", s.barrier ?? "—")
        + row("Stake", money(stake)) + row("Payout", `${money(q.payout)} (${q.r.toFixed(3)}× · live proposal)`)
        + row("Strategy", esc(s.id)) + row("Reason", esc(E.explain(R, { sym }).found))
        + row("Risk", `session loss limit ${money(resume ? S.stops.sessionLoss : plan.sessionLoss)} · max stake ${money(SET.maxStake)}`)
        + row("Martingale", mart.mode === "OFF" ? "OFF" : `${mart.steps} step(s) · ${MART_LABEL[mart.mode]} · ${mart.auto ? "auto-recovery" : "×" + mart.mult}`)
        + row("Maximum exposure", `${money(bank.cycleExp)} per cycle${bank.viol.length ? " · ⚠ " + esc(bank.viol[0]) : ""}`, bank.viol.length ? "dn" : "")
        + row("Confidence", `${R.v?.conf || "—"} · ${R.m.n} simulated trades`);
    const real = ACC.type === "real";
    $("lmTypeWrap").hidden = !real; $("lmType").value = ""; $("lmAck").checked = false;
    const gate = () => { $("lmGo").disabled = !($("lmAck").checked && (!real || $("lmType").value.trim().toUpperCase() === "LIVE")) || bank.viol.length > 0; };
    $("lmAck").onchange = gate; $("lmType").oninput = gate; gate();
    $("lmGo").onclick = () => {
        $("liveModal").hidden = true;
        if (resume) { S.liveAuth = true; S.acct = { id: ACC.id, type: ACC.type }; EXEC.resume(); }
        else EXEC.start(plan, "LIVE", { liveAuth: true });
    };
    $("liveModal").hidden = false;
}

/* ---------- natural-language command routing (never authorizes live on its own) ---------- */
async function runCommand(text) {
    text = String(text || "").trim(); if (!text) return;
    const c = E.parse(text); APP.lastCmd = c; cmdPreview(c);
    log(`Command → ${c.intent}${c.market ? " · " + c.market : ""}${c.contractType ? " · " + cl(c.contractType, c.barrier) : ""}${c.analysisTicks ? " · " + c.analysisTicks + " ticks" : ""}`, "trade");
    if (c.market && c.market !== APP.focus && (MD.syms.includes(c.market) || KNOWN.includes(c.market))) setFocus(c.market);
    switch (c.intent) {
        case "scan": go("scanner"); return scanMarkets({ contract: c.contractType || "" });
        case "arena": case "test":
            return runArena({ market: c.market || APP.focus, contract: c.contractType || "ANY", barrier: c.barrier ?? "", window: c.analysisTicks || APP.arenaF.window, depth: "full" });
        case "mart_compare": {
            if (c.martingale?.steps) APP.martF.steps = c.martingale.steps;
            if (c.martingale?.timing) APP.martF.timing = c.martingale.timing;
            if (!stratSources().length) { const p = await runPlan({ ...c, martingale: { enabled: true, steps: c.martingale?.steps || 2, timing: c.martingale?.timing } }); if (!p) return; }
            return runMart();
        }
        case "paper": {
            let p = APP.plan;
            if (!p || (c.market && p.market !== c.market) || (c.contractType && p.R?.s.contract !== c.contractType)) p = await runPlan(c);
            if (p) startPaper(p);
            return;
        }
        case "live": return openLiveConfirm();
        case "digits": if (c.analysisTicks) APP.dig.win = c.analysisTicks; return go("digits");
        case "help": toast("Try: “Find the best OVER 1 setup”, “Scan all markets”, “Run 100 ticks on R_50”, “Compare Martingale and no Martingale”.", 6000); return;
        case "run_ticks": APP.dig.win = c.analysisTicks || APP.dig.win; return runPlan(c);
        default: return runPlan(c);
    }
}
function cmdPreview(c) {
    const e = $("cmdParse"); if (!e) return;
    if (!c || !c.raw) { e.innerHTML = ""; return; }
    const chip = (k, v) => (v === null || v === undefined || v === "" ? "" : `<span class="pchip"><i>${k}</i>${esc(v)}</span>`);
    e.innerHTML = chip("intent", c.intent) + chip("market", c.allMarkets && !c.market ? "ALL" : c.market) + chip("contract", c.contractType ? cl(c.contractType, c.barrier) : null)
        + chip("ticks", c.analysisTicks) + chip("goal", c.objective ? `${c.objective.type} ${c.objective.value}` : null)
        + chip("martingale", c.martingale ? (c.martingale.enabled ? `ON${c.martingale.steps ? " ×" + c.martingale.steps + " steps" : ""} · ${MART_LABEL[c.martingale.timing] || ""}` : "OFF") : null)
        + chip("rank", c.rank !== "overall" ? c.rank : null) + chip("execution", c.execution);
}
/* ================================================================
   UI PRIMITIVES
================================================================ */
const card = (title, body, o = {}) => `<section class="card ${o.cls || ""}"${o.id ? ` id="${o.id}"` : ""}>${title ? `<header class="card-h"><h3>${title}</h3>${o.right || ""}</header>` : ""}<div class="card-b">${body}</div></section>`;
const kpi = (label, val, sub = "", cls = "") => `<div class="kpi ${cls}"><span>${label}</span><b>${val}</b>${sub ? `<small>${sub}</small>` : ""}</div>`;
const mm = (k, v, sub = "", cls = "") => `<div class="mm ${cls}"><span>${k}</span><b>${v}</b>${sub ? `<small>${sub}</small>` : ""}</div>`;
const opts = (list, cur) => list.map(([v, l]) => `<option value="${esc(v)}"${String(v) === String(cur) ? " selected" : ""}>${esc(l)}</option>`).join("");
const symOpts = (cur, extra = []) => opts([...extra, ...MD.syms.map(s => [s, `${s} · ${MD.name(s)}`])], cur);
const ctOpts = (cur, any) => opts([...(any ? [["ANY", "Any contract"]] : []), ...CTYPES.filter(c => SET.experimental || !E.CONTRACTS[c].experimental).map(c => [c, `${c} · ${E.CONTRACTS[c].short}`])], cur);
const barOpts = (c, cur, all) => { const C = E.CONTRACTS[c]; if (!C || C.barriers[0] === null) return opts([["", "—"]], ""); return opts([...(all ? [["", "All barriers"]] : []), ...C.barriers.map(b => [b, `${C.short} ${b} · baseline ${pc(C.p0(b), 0)}`])], cur); };
const fld = (label, inner, cls = "") => `<label class="fld ${cls}"><span>${label}</span>${inner}</label>`;
const inp = (k, v, a = "") => `<input data-f="${k}" value="${esc(v)}" ${a}>`;
const sel = (k, o) => `<select data-f="${k}">${o}</select>`;
const tog = (k, v, label) => `<label class="tog"><input type="checkbox" data-f="${k}"${v ? " checked" : ""}><i></i><span>${label}</span></label>`;
const priceHtml = (q, dec) => { const s = Number(q).toFixed(dec); return `${esc(s.slice(0, -1))}<b class="ld">${s.slice(-1)}</b>`; };
const dg = d => `<span class="dg d${d}">${d}</span>`;
const STATUS_CLS = { STRONG: "st-strong", PROMISING: "st-prom", NEUTRAL: "st-neu", WEAK: "st-weak", "INSUFFICIENT DATA": "st-ins", WAIT: "st-wait" };
const statusChip = s => `<span class="status ${STATUS_CLS[s] || ""}">${esc(s || "—")}</span>`;
const confCls = c => ({ STRONG: "c-strong", MODERATE: "c-mod", PRELIMINARY: "c-pre", REJECTED: "c-rej" }[c] || "");
const confBadge = v => `<span class="conf ${confCls(v?.conf)}" title="${esc([...(v?.why || []), ...(v?.warn || [])].join(" · "))}">${v?.conf || "—"}</span>`;
const evCls = v => (v > 0 ? "up" : v < 0 ? "dn" : "");
const units = v => (Number.isFinite(v) ? `${v.toFixed(1)}u` : "—");
const empty = (t, sub = "", act = "") => `<div class="empty"><div class="empty-i">◌</div><b>${t}</b>${sub ? `<p>${sub}</p>` : ""}${act}</div>`;
const DEFCOND = {
    always: { f: "always" }, dist: { f: "dist", w: 50, op: ">=", t: 1, step: 0.25 }, trans: { f: "trans", op: ">=", t: 1, step: 0.25 }, seq: { f: "seq", op: ">=", t: 1, step: 0.25 },
    trend: { f: "trend", op: "abs>=", t: 1, step: 0.25 }, mom: { f: "mom", op: ">=", t: 1, step: 0.25 }, vol: { f: "vol", op: "<=", t: 0.9, step: 0.05 },
    streak: { f: "streak", side: "loss", op: ">=", t: 2, step: 1 }, gap: { f: "gap", op: ">=", t: 2, step: 0.5 }, regime: { f: "regime", in: [1, 2] }, digit: { f: "digit", in: [0] }
};
const TEMPLATES = [["BEST OVER", "Find the best OVER setup"], ["BEST UNDER", "Find the best UNDER setup"], ["BEST DIFFER", "Find the best DIFF setup"], ["BEST MATCH", "Find the best MATCH setup"],
["BEST NO-MARTINGALE", "Find the best setup without martingale"], ["BEST LOW-DRAWDOWN", "Find the safest strategy"], ["BEST EV", "Find the strategy with the highest EV"], ["BEST WIN RATE", "Find the strategy with the best win rate"],
["FAST 50-TICK", "Run 50 ticks"], ["STANDARD 100-TICK", "Run 100 ticks"], ["DEEP ANALYSIS", "Run 2500 ticks and find the best setup"], ["ALL-MARKET SCAN", "Scan all markets"],
["STRATEGY ARENA", "Test all possible strategies for OVER 1"], ["MARTINGALE LAB", "Compare martingale and no martingale"], ["PAPER SESSION", "Use the best validated setup in paper mode"]];

/* ---------- canvas helpers (no libraries) ---------- */
const CV = () => { const s = getComputedStyle(document.documentElement); const g = k => s.getPropertyValue(k).trim(); return { acc: g("--acc"), cyan: g("--cyan"), up: g("--up"), dn: g("--dn"), mut: g("--mut"), line: g("--line"), txt: g("--txt") }; };
function prep(cv) {
    if (!cv) return null; const r = cv.getBoundingClientRect(); if (r.width < 4 || r.height < 4) return null;
    const dpr = window.devicePixelRatio || 1; cv.width = Math.round(r.width * dpr); cv.height = Math.round(r.height * dpr);
    const g = cv.getContext("2d"); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, r.width, r.height); return { g, W: r.width, H: r.height };
}
function spark(cv, vals, color) {
    const c = prep(cv); if (!c || vals.length < 2) return;
    const { g, W, H } = c; let lo = Infinity, hi = -Infinity; vals.forEach(v => { if (v < lo) lo = v; if (v > hi) hi = v; }); if (hi === lo) { hi += 1; lo -= 1; }
    const X = i => (i / (vals.length - 1)) * (W - 2) + 1, Y = v => H - 2 - ((v - lo) / (hi - lo)) * (H - 4);
    const gr = g.createLinearGradient(0, 0, 0, H); gr.addColorStop(0, color + "55"); gr.addColorStop(1, color + "00");
    g.beginPath(); g.moveTo(X(0), H); vals.forEach((v, i) => g.lineTo(X(i), Y(v))); g.lineTo(X(vals.length - 1), H); g.closePath(); g.fillStyle = gr; g.fill();
    g.beginPath(); vals.forEach((v, i) => (i ? g.lineTo(X(i), Y(v)) : g.moveTo(X(i), Y(v)))); g.strokeStyle = color; g.lineWidth = 1.4; g.stroke();
    g.fillStyle = color; g.beginPath(); g.arc(X(vals.length - 1), Y(vals[vals.length - 1]), 2.2, 0, 7); g.fill();
}
function equityChart(cv, pnls, o = {}) {
    const c = prep(cv); if (!c) return; const { g, W, H } = c, K = CV();
    if (pnls.length < 1) { g.fillStyle = K.mut; g.font = "12px var(--mono)"; g.fillText("no trades", 10, H / 2); return; }
    const eq = [0]; pnls.forEach(p => eq.push(eq[eq.length - 1] + p));
    let lo = Math.min(...eq), hi = Math.max(...eq); if (hi === lo) { hi += 1; lo -= 1; } const pad = (hi - lo) * 0.1; lo -= pad; hi += pad;
    const L = 44, X = i => L + (i / Math.max(1, eq.length - 1)) * (W - L - 8), Y = v => 8 + (1 - (v - lo) / (hi - lo)) * (H - 22);
    g.font = "10px ui-monospace,monospace"; g.fillStyle = K.mut; g.strokeStyle = K.line; g.lineWidth = 1;
    for (let k = 0; k <= 4; k++) { const v = lo + (hi - lo) * k / 4, y = Y(v); g.beginPath(); g.moveTo(L, y); g.lineTo(W - 8, y); g.stroke(); g.fillText(v.toFixed(1), 4, y + 3); }
    const y0 = Y(0); g.setLineDash([4, 4]); g.strokeStyle = K.mut; g.beginPath(); g.moveTo(L, y0); g.lineTo(W - 8, y0); g.stroke(); g.setLineDash([]);
    if (o.segs) o.segs.forEach(([a, b, col]) => { g.fillStyle = col; g.fillRect(X(a), 8, Math.max(1, X(b) - X(a)), H - 22); });
    let pk = -Infinity; g.fillStyle = K.dn + "22";
    for (let i = 0; i < eq.length; i++) { pk = Math.max(pk, eq[i]); if (eq[i] < pk) g.fillRect(X(i) - 0.5, Y(pk), 1.5, Y(eq[i]) - Y(pk)); }
    g.beginPath(); eq.forEach((v, i) => (i ? g.lineTo(X(i), Y(v)) : g.moveTo(X(i), Y(v)))); g.strokeStyle = eq[eq.length - 1] >= 0 ? K.up : K.dn; g.lineWidth = 1.8; g.stroke();
    g.fillStyle = K.mut; g.fillText(`${eq.length - 1} trades · net ${eq[eq.length - 1].toFixed(2)}${o.unit || "u"}`, L + 4, H - 4);
}
function histChart(cv, h, o = {}) {
    const c = prep(cv); if (!c || !h) return; const { g, W, H } = c, K = CV(), mx = Math.max(1, ...h.h), bw = (W - 20) / h.h.length;
    h.h.forEach((v, i) => { const x0 = h.lo + (h.hi - h.lo) * i / h.h.length; g.fillStyle = x0 < 0 ? K.dn : K.up; g.globalAlpha = 0.75; const bh = (v / mx) * (H - 24); g.fillRect(10 + i * bw + 1, H - 16 - bh, bw - 2, bh); });
    g.globalAlpha = 1; g.fillStyle = K.mut; g.font = "10px ui-monospace,monospace"; g.fillText(`${h.lo.toFixed(1)}`, 10, H - 3); g.fillText(`${h.hi.toFixed(1)}`, W - 40, H - 3); g.fillText(o.label || "final P/L distribution", W / 2 - 50, H - 3);
}
const heat = v => { const d = clamp((v - 0.1) / 0.07, -1, 1); return d >= 0 ? `rgba(var(--acc-rgb),${(0.06 + d * 0.78).toFixed(2)})` : `rgba(var(--cyan-rgb),${(0.06 - d * 0.6).toFixed(2)})`; };

/* ---------- strategy card ---------- */
function stratCard(R, o = {}) {
    if (!R) return "";
    const v = R.v || {}, s = R.s, oo = R.seg?.oos || { n: 0 }, sym = o.sym || "";
    const why = E.explain(R, { sym });
    return `<div class="scard ${v.tradable ? "ok" : v.valid ? "pre" : "rej"}">
      <div class="sc-h"><div><div class="sc-id">${esc(s.id)}</div><div class="sc-nm">${esc(s.name)}</div></div><div class="sc-score" title="Composite score: EV, out-of-sample, robustness, walk-forward, sample, significance, drawdown, streaks, frequency — penalised for overfitting & complexity"><b>${R.score ?? "—"}</b><small>SCORE</small></div></div>
      <div class="sc-tags">${sym ? `<span class="chip">${esc(sym)}</span>` : ""}<span class="chip acc">${esc(cl(s.contract, s.barrier))}</span>${confBadge(v)}<span class="chip" title="${R.rSrc === "live" ? "from a real Deriv proposal" : "estimated from the assumed margin — not a real quote"}">${R.rSrc === "live" ? "payout live" : "payout est."} ${fx(R.r, 3)}×</span></div>
      <ul class="conds">${s.conds.map(c => `<li>${esc(E.condText(c, s.contract, s.barrier))}</li>`).join("")}<li class="entry">ENTRY → ${esc(s.contract)}${s.barrier == null ? "" : " " + s.barrier} · ${esc(E.CONTRACTS[s.contract].text(s.barrier))}</li></ul>
      <div class="sc-grid">
        ${mm("Sample", `${R.m.n}`, "simulated trades")}
        ${mm("Win rate", pc(R.m.wr), `95% CI ${pc(R.m.wrLo, 0)}–${pc(R.m.wrHi, 0)} · baseline ${pc(R.p0, 0)}`)}
        ${mm("EV / $1", `<span class="${evCls(R.m.evUnit)}">${sg(R.m.evUnit)}</span>`, `break-even ${pc(R.m.be)}`)}
        ${mm("Profit factor", fx(R.m.pf))}
        ${mm("Max drawdown", units(R.m.maxDD), "in base stakes")}
        ${mm("Max losing streak", R.m.maxLS)}
        ${mm("Out-of-sample", oo.n ? `<span class="${evCls(oo.evUnit)}">${sg(oo.evUnit)}</span>` : "—", oo.n ? `${oo.n} trades · p ${fx(oo.pbe, 3)} vs break-even` : "")}
        ${mm("Robustness", R.rob == null ? "untested" : pc(R.rob, 0), "nearby thresholds")}
        ${mm("Walk-forward", pc(R.wf, 0), "positive folds")}
        ${mm("Signal frequency", `${fx(R.freq * 100, 1)}`, "trades / 100 ticks")}
        ${mm("Lift vs fixed", `<span class="${evCls(R.lift)}">${sg(R.lift)}</span>`, "per $1")}
        ${mm("Martingale", o.mart ? `${o.mart}` : "not used", "dependency")}
      </div>
      <div class="why"><b>WHY THIS STRATEGY?</b><p>${esc(why.found)} ${esc(why.why)}</p><p class="mut">${esc(why.risks)}</p></div>
      ${v.why?.length ? `<div class="reasons bad"><b>NOT TRADABLE</b><ul>${v.why.map(x => `<li>${esc(x)}</li>`).join("")}</ul></div>` : v.warn?.length ? `<div class="reasons warn"><b>${v.tradable ? "NOTES" : "WHY ONLY PRELIMINARY"}</b><ul>${v.warn.map(x => `<li>${esc(x)}</li>`).join("")}</ul></div>` : ""}
      ${o.actions || ""}
    </div>`;
}
const disclaimer = `<p class="disc">Simulated results over a finite sample. Historical performance ≠ future results. Nothing here is a prediction or a guarantee.</p>`;

/* ================================================================
   VIEWS
================================================================ */
const VIEWS = {};
const AFTER = {};
const NAV = [["overview", "◎", "Overview"], ["scanner", "▦", "Market Scanner"], ["digits", "⌗", "Digit Lab"], ["lab", "⚗", "Strategy Lab"], ["arena", "⚔", "Strategy Arena"], ["mart", "↻", "Martingale Lab"], ["plan", "◆", "Trade Planner"], ["exec", "▶", "Paper / Live"], ["hist", "☰", "History"], ["set", "⚙", "Settings"]];

/* ----- OVERVIEW ----- */
function focusPanel() {
    const sym = APP.focus, st = MD.stores.get(sym), T = st?.ticks || [], n = T.length, x = T[n - 1], p = T[n - 2], dec = MD.dec(sym);
    if (!x) return `<div class="fp-empty"><div class="spinner"></div>${MD.tp() ? `Loading ${esc(sym)}…` : "Waiting for a market-data connection…"}</div>`;
    const dir = p ? Math.sign(x.q - p.q) : 0, k = Math.min(20, n - 1), span = k > 0 ? T[n - 1].e - T[n - 1 - k].e : 0;
    return `<div class="fp-top"><div><div class="fp-sym">${esc(sym)} <small>${esc(MD.name(sym))}</small>${MD.src === "DEMO" ? ` <span class="chip warn">DEMO</span>` : ""}${st.stale ? ` <span class="chip bad">STALE</span>` : ""}</div>
        <div class="fp-px ${dir > 0 ? "up" : dir < 0 ? "dn" : ""}">${priceHtml(x.q, dec)} <i>${dir > 0 ? "▲" : dir < 0 ? "▼" : "■"}</i></div></div>
        <div class="bigdigit d${x.d}" title="current last digit">${x.d}</div></div>
      <div class="fp-meta"><span>prev <b>${p ? p.d : "—"}</b></span><span>transition <b>${p ? `${p.d}→${x.d}` : "—"}</b></span><span>Δ digit <b>${p ? (x.d - p.d >= 0 ? "+" : "") + (x.d - p.d) : "—"}</b></span><span>Δ price <b class="${dir > 0 ? "up" : dir < 0 ? "dn" : ""}">${p ? (x.q - p.q >= 0 ? "+" : "") + (x.q - p.q).toFixed(dec) : "—"}</b></span><span>rate <b>${span ? (k / span).toFixed(2) + "/s" : "—"}</b></span></div>
      <div class="stream">${streamRows(T, dec, 8)}</div>`;
}
function streamRows(T, dec, k) {
    let h = "";
    for (let i = T.length - 1; i >= Math.max(1, T.length - k); i--) {
        const x = T[i], p = T[i - 1], d = Math.sign(x.q - p.q);
        h += `<div class="sr${i === T.length - 1 ? " now" : ""}"><span class="t">${tms(x.at || x.e * 1000)}</span><span class="p ${d > 0 ? "up" : d < 0 ? "dn" : ""}">${priceHtml(x.q, dec)}</span><span class="ar">${d > 0 ? "↗" : d < 0 ? "↘" : "→"}</span>${dg(x.d)}</div>`;
    }
    return h;
}
function curRegime(sym) { const T = MD.stores.get(sym)?.ticks || []; if (T.length < 60) return null; return E.regimeNow(MD.ds(sym, T.slice(-300))); }
function ovKpis() {
    const rows = Object.values(APP.scan.rows).filter(r => r.state === "done"), top = rows.slice().sort((a, b) => rankKey(b) - rankKey(a))[0];
    const streams = [...MD.stores.values()].filter(s => s.subId).length, T = MD.stores.get(APP.focus)?.ticks || [], x = T[T.length - 1], rg = curRegime(APP.focus);
    const A = APP.arena, S = EXEC.S, P = APP.plan;
    const conn = MD.src === "DEMO" ? ["DEMO FEED", "warn"] : TRADE.on ? ["CONNECTED", "up"] : TRADE.state === "wait" ? ["RECONNECTING", "warn"] : TRADE.state === "mid" ? ["CONNECTING", "warn"] : ["OFFLINE", "dn"];
    return kpi("Markets scanned", rows.length, APP.scan.at ? ago(APP.scan.at) : "not yet")
        + kpi("Active streams", streams, `${MD.src || "—"} · ${MD.syms.length} markets`)
        + kpi("Proven strategies", A ? A.validN : "—", A ? `${A.candN} candidates · ${A.total} tested` : "run the planner / arena", A?.validN ? "up" : "")
        + kpi("Best market", top ? top.sym : "—", top ? top.status : "scan to rank")
        + kpi("Best strategy", P?.R ? `<span class="sm">${esc(P.R.s.id)}</span>` : A?.cats?.overall ? `<span class="sm">${esc(A.cats.overall.s.id)}</span>` : "WAIT", P?.R ? (P.tradable ? P.R.v.conf : "PRELIMINARY") : "no proven setup")
        + kpi("Mode", curMode(), EXEC.active() ? EXEC.S.state : "research", `m-${curMode().toLowerCase()}`)
        + kpi("Connection", conn[0], TRADE.on ? `${ACC.type.toUpperCase()} ${ACC.id}` : MD.src === "DEMO" ? "synthetic ticks" : "", conn[1])
        + kpi("Current digit", x ? dg(x.d) : "—", APP.focus)
        + kpi("Regime", rg ? rg.label.replace("_", " ") : "—", rg ? `trend z ${fx(rg.trend, 2)}` : "")
        + kpi("Volatility", rg ? rg.volLabel : "—", rg ? `σ ratio ${fx(rg.volR, 2)}` : "")
        + kpi("Session P/L", S ? money(S.pl) : "—", S ? `${S.mode} · ${S.wins}W / ${S.losses}L` : "no session", S ? evCls(S.pl) : "")
        + kpi("Risk", S ? `${pc(Math.max(0, -S.pl) / S.stops.sessionLoss, 0)}` : money(SET.sessionLoss), S ? "of session loss limit used" : "session loss limit")
        + kpi("Martingale", S ? (S.mart.mode === "OFF" ? "OFF" : `step ${S.k}/${S.mart.steps}`) : P?.mart ? (P.mart.mode === "OFF" ? "OFF" : `${P.mart.steps} steps`) : "OFF", S?.pend ? "recovery pending" : "recovery mechanism, not a strategy");
}
function briefHtml() {
    const P = APP.plan;
    if (P) {
        const ex = P.explain;
        return `<p class="brief">${esc(P.brief || "")}</p>${ex ? `<dl class="five">
          <dt>What it found</dt><dd>${esc(ex.found)}</dd><dt>Why it matters</dt><dd>${esc(ex.why)}</dd><dt>What the risks are</dt><dd>${esc(ex.risks)}</dd>
          <dt>What would invalidate it</dt><dd>${esc(ex.inval)}</dd><dt>What CAT would do next</dt><dd>${esc(P.tradable ? ex.next : P.prelim ? "WAIT for live. Paper-test the hypothesis if you want more evidence." : "WAIT.")}</dd></dl>` : ""}
          <div class="row"><button class="btn sm" data-act="go" data-v="plan">OPEN PLAN</button><button class="btn sm ghost" data-act="report">RESEARCH REPORT</button></div>`;
    }
    if (APP.arena) return `<p class="brief">${esc(APP.arena.brief || E.narrate(APP.arena, { sym: APP.arena.sym }))}</p>`;
    return `<p class="brief">Nothing analysed yet. Ask CAT a question above — e.g. <b>“Find the best OVER 1 setup”</b> or <b>“Scan all markets”</b>. CAT collects ticks, analyses digits, sequences, transitions and regime, generates and simulates candidate strategies, validates them out-of-sample, corrects for the number of strategies tried and only then answers — often with <b>WAIT</b>.</p>
      <p class="mut">${MD.src === "DEMO" ? "You are on the DEMO feed (synthetic, uniform digits). Sign in to analyse real Deriv ticks." : "Connected to Deriv."} Payouts: ${PAY.liveCount() ? `${PAY.liveCount()} live quotes loaded` : `estimated with a ${pc(SET.margin, 1)} margin until live proposals load`}.</p>`;
}
function miniDist(sym) {
    const T = MD.stores.get(sym)?.ticks || []; if (T.length < 20) return `<div class="mut">waiting for ticks…</div>`;
    const d = Uint8Array.from(T.slice(-100).map(x => x.d)), s = E.digitStats(d);
    return distBars(s, false) + `<div class="dist-meta"><span>n ${s.n}</span><span>χ² p ${fx(s.chiP, 3)}</span><span>entropy ${fx(s.ent, 3)}</span><span class="chip ${s.n < SET.minTicks ? "warn" : ""}">${s.n < SET.minTicks ? "PRELIMINARY" : "OK"}</span></div>`;
}
function pulseHtml() {
    return MD.syms.map(sym => {
        const st = MD.stores.get(sym), T = st?.ticks || [], x = T[T.length - 1], p = T[T.length - 2], r = APP.scan.rows[sym], dir = x && p ? Math.sign(x.q - p.q) : 0;
        return `<div class="pt${sym === APP.focus ? " on" : ""}${st?.stale ? " stale" : ""}" data-act="focus" data-sym="${sym}" title="click: focus · double-click: market profile">
          <div class="pt-h"><b>${sym}</b>${r?.status ? statusChip(r.status) : ""}</div>
          <div class="pt-m"><span class="pt-px ${dir > 0 ? "up" : dir < 0 ? "dn" : ""}">${x ? priceHtml(x.q, MD.dec(sym)) : "—"}</span>${x ? `<span class="pt-d d${x.d}">${x.d}</span>` : ""}</div>
          <canvas class="spk" data-spk="${sym}"></canvas></div>`;
    }).join("");
}
function drawPulse() { const K = CV(); document.querySelectorAll("canvas[data-spk]").forEach(cv => { const T = MD.stores.get(cv.dataset.spk)?.ticks || []; const v = T.slice(-60).map(x => x.q); spark(cv, v, v.length > 1 && v[v.length - 1] >= v[0] ? K.up : K.dn); }); }
VIEWS.overview = () => `
  <div class="hero">
    <div class="hero-txt">
      <div class="eyebrow"><span class="eye"></span>CLINTON'S AUTOMATED TRADING · DIGIT INTELLIGENCE LAB</div>
      <h1>Start with information.<br><em>Trade only what survives.</em></h1>
      <p>Every candidate is simulated tick-by-tick without look-ahead, validated out-of-sample, stress-tested for parameter robustness and corrected for the number of strategies tried. When nothing earns it, CAT answers <b>WAIT</b>.</p>
      <div class="qc">${[["BEST SETUP", "Find the best setup"], ["SCAN MARKETS", "Scan all markets"], ["100-TICK TEST", "Run 100 ticks"], ["OVER LAB", "Test all possible strategies for OVER"], ["UNDER LAB", "Test all possible strategies for UNDER"], ["DIFF LAB", "Test all possible strategies for DIFF"], ["MATCH LAB", "Test all possible strategies for MATCH"], ["MARTINGALE LAB", "Compare martingale and no martingale"], ["NO-MARTINGALE", "Find the best setup without martingale"]].map(([l, c]) => `<button class="qbtn" data-cmd="${esc(c)}">${l}</button>`).join("")}</div>
      <details class="tpl"><summary>PRESET TEMPLATES</summary><div>${TEMPLATES.map(([l, c]) => `<button class="tchip" data-cmd="${esc(c)}" title="${esc(c)}">${l}</button>`).join("")}</div></details>
    </div>
    <div class="focus card" id="ovFocus">${focusPanel()}</div>
  </div>
  <div class="kpis" id="ovKpis">${ovKpis()}</div>
  <div class="grid g-3-2">
    ${card("CAT BRIEF", `<div id="ovBrief">${briefHtml()}</div>`, { right: `<span class="chip acc">intelligence layer</span>` })}
    ${card(`LIVE DISTRIBUTION · ${esc(APP.focus)} · LAST 100`, `<div id="ovDist">${miniDist(APP.focus)}</div>`, { right: `<button class="btn xs ghost" data-act="go" data-v="digits">DIGIT LAB →</button>` })}
  </div>
  ${card("LIVE MARKET PULSE", `<div class="pulse" id="ovPulse">${pulseHtml()}</div>`, { right: `<span class="mut sm">${MD.syms.length} markets · ${SET.pulse ? "streaming" : "pulse off (Settings)"}</span>` })}`;
AFTER.overview = () => drawPulse();

/* ----- MARKET SCANNER ----- */
function scanTable() {
    const S = APP.scan, f = S.filter.trim().toLowerCase();
    let rows = MD.syms.map(sym => S.rows[sym] || { sym, state: "idle" });
    if (f) rows = rows.filter(r => r.sym.toLowerCase().includes(f) || MD.name(r.sym).toLowerCase().includes(f));
    if (S.status !== "ALL") rows = rows.filter(r => r.status === S.status);
    if (S.fav) rows = rows.filter(r => APP.favs.has(r.sym));
    const key = { score: rankKey, ev: r => r.best?.m.evUnit ?? -9, wr: r => r.best?.m.wr ?? -9, dd: r => -(r.best?.m.maxDD ?? 99), sym: r => -symSort(r.sym, "R_0"), ent: r => r.ent ?? 0 }[S.sort] || rankKey;
    rows.sort((a, b) => S.dir * (key(a) - key(b)) || symSort(a.sym, b.sym));
    const bc = (r, k) => { const B = r.byC?.[k]; if (!B) return `<td class="mut">—</td>`; return `<td title="${esc(B.s.id)} · ${B.v.conf}${B.v.tradable ? "" : " · in-sample only, not evidence"}"><b>${esc(cl(B.s.contract, B.s.barrier))}</b> <span class="${B.v.tradable ? evCls(B.m.evUnit) : "mut"}">${sg(B.m.evUnit, 0)}</span>${B.v.tradable ? ` <i class="ok">✓</i>` : B.v.valid ? ` <i class="pre">?</i>` : ""}</td>`; };
    const th = (k, l) => `<th data-act="scanSort" data-v="${k}" class="${S.sort === k ? "on" : ""}">${l}${S.sort === k ? (S.dir < 0 ? " ▾" : " ▴") : ""}</th>`;
    return `<div class="tbl"><table class="scan"><thead><tr><th></th>${th("sym", "SYMBOL")}<th>PRICE</th><th>DIGIT</th><th>REGIME</th><th>VOL</th><th>DOMINANT</th><th>BEST OVER</th><th>BEST UNDER</th><th>BEST DIFF</th><th>BEST MATCH</th>${th("wr", "WIN RATE")}${th("ev", "EV/$1")}${th("dd", "DRAWDOWN")}${th("score", "SCORE")}<th>STATUS</th></tr></thead><tbody>${rows.map(r => {
        const st = MD.stores.get(r.sym), T = st?.ticks || [], x = T[T.length - 1], B = r.best;
        return `<tr data-act="profile" data-sym="${r.sym}" class="${r.state === "running" ? "running" : ""}">
          <td><button class="star${APP.favs.has(r.sym) ? " on" : ""}" data-act="fav" data-sym="${r.sym}" title="favorite">★</button></td>
          <td><b>${r.sym}</b><small>${esc(MD.name(r.sym))}</small></td>
          <td class="mono">${x ? priceHtml(x.q, MD.dec(r.sym)) : r.price != null ? fx(r.price, MD.dec(r.sym)) : "—"}</td>
          <td>${x ? dg(x.d) : r.digit != null ? dg(r.digit) : "—"}</td>
          <td>${r.regime ? `<span class="reg">${esc(r.regime.replace("_", " "))}</span>` : "—"}</td>
          <td class="${r.volLabel === "HIGH" ? "warn" : ""}">${r.volLabel || "—"}</td>
          <td>${r.dominant?.length ? r.dominant.slice(0, 3).map(dg).join("") : r.state === "done" ? `<span class="mut">none</span>` : "—"}</td>
          ${bc(r, "OVER")}${bc(r, "UNDER")}${bc(r, "DIFF")}${bc(r, "MATCH")}
          <td class="${B && !B.v.tradable ? "mut" : ""}">${B ? pc(B.m.wr) : "—"}</td><td class="${B && B.v.tradable ? evCls(B.m.evUnit) : "mut"}">${B ? sg(B.m.evUnit) : "—"}</td><td>${B ? units(B.m.maxDD) : "—"}</td>
          <td>${B ? `<div class="scbar"><i style="width:${B.score}%"></i><b>${B.score}</b></div>` : r.state === "running" ? `<div class="spinner sm"></div>` : "—"}</td>
          <td>${r.state === "error" ? `<span class="status st-ins" title="${esc(r.err)}">ERROR</span>` : r.state === "done" ? statusChip(r.status) : r.state === "running" ? `<span class="mut">scanning…</span>` : `<span class="mut">idle</span>`}</td></tr>`;
    }).join("")}</tbody></table></div>`;
}
VIEWS.scanner = () => {
    const S = APP.scan, sts = ["ALL", "STRONG", "PROMISING", "NEUTRAL", "WEAK", "INSUFFICIENT DATA"];
    return `<div class="vh"><div><h2>Market Scanner</h2><p>Every market discovered from the API, analysed and run through the strategy factory with controlled concurrency. Status reflects proof, not hope.</p></div>
      <div class="vh-r">${S.running ? `<div class="prog"><i style="width:${S.total ? S.done / S.total * 100 : 0}%"></i><span>${S.done}/${S.total}</span></div>` : ""}<button class="btn pri" data-act="scan"${S.running ? " disabled" : ""}>${S.running ? "SCANNING…" : "SCAN ALL MARKETS"}</button></div></div>
      ${card("", `<div class="frow">
        ${fld("Ticks per market", sel("scan.ticks", opts([[500, "500"], [1000, "1000"], [2500, "2500"], [5000, "5000"]], S.ticks)))}
        ${fld("Contract focus", sel("scan.contract", opts([["", "All contracts"], ...CTYPES.filter(c => SET.experimental || !E.CONTRACTS[c].experimental).map(c => [c, E.CONTRACTS[c].short])], S.contract)))}
        ${fld("Concurrency", sel("set.scanConc", opts([1, 2, 3, 4, 5, 6].map(x => [x, `${x} at a time`]), SET.scanConc)))}
        ${fld("Auto refresh", sel("set.refreshMin", opts([[0, "Off"], [5, "5 min"], [15, "15 min"], [60, "60 min"]], SET.refreshMin)))}
        ${fld("Search", `<input data-f="scan.filter" value="${esc(S.filter)}" placeholder="symbol or name…">`)}
      </div><div class="chips">${sts.map(s => `<button class="fchip${S.status === s ? " on" : ""}" data-act="scanStatus" data-v="${s}">${s}</button>`).join("")}<button class="fchip${S.fav ? " on" : ""}" data-act="scanFav">★ FAVORITES</button>
        <span class="mut sm" style="margin-left:auto">${S.at ? `last scan ${ago(S.at)}` : "not scanned yet"} · ✓ proven · <i class="pre">?</i> unproven (grey numbers are in-sample, not evidence)</span></div>`)}
      <div id="scanTable">${scanTable()}</div>${disclaimer}`;
};

/* ----- DIGIT LAB ----- */
function distBars(dd, big = true) {
    const mx = Math.max(0.16, ...dd.pct);
    return `<div class="dbars${big ? " big" : ""}">${dd.pct.map((p, k) => `<div class="db ${dd.role[k].toLowerCase()}" title="digit ${k}: ${dd.counts[k]} of ${dd.n} (${pc(p)}) · z ${fx(dd.z[k])} · ${dd.status[k]} · ${dd.trend[k]}">
        <small>${pc(p, 1)}</small><div class="db-col"><i style="height:${p / mx * 100}%"></i><s style="bottom:${0.1 / mx * 100}%"></s></div><b class="d${k}">${k}</b>
        ${big ? `<em class="${dd.dev[k] >= 0 ? "up" : "dn"}">${dd.dev[k] >= 0 ? "+" : ""}${(dd.dev[k] * 100).toFixed(1)}</em><u class="${dd.status[k].toLowerCase()}">${dd.status[k] === "NEUTRAL" ? "·" : dd.status[k]}</u><span class="tr">${dd.trend[k] === "ACCELERATING" ? "▲ accel" : dd.trend[k] === "DECLINING" ? "▼ decl" : ""}</span>` : ""}</div>`).join("")}</div>`;
}
function digData() {
    const D = APP.dig;
    if (D.src !== "live") {
        if (!D.fix || D.fix.kind !== D.src || D.fix.n < D.win) D.fix = { kind: D.src, n: Math.max(D.win, 600) + 200, ds: E.fixture(D.src, Math.max(D.win, 600) + 200, hash(D.src) % 997, 2) };
        return { an: E.analyze(D.fix.ds, { window: D.win, minTicks: SET.minTicks }), d: D.fix.ds.d, T: null };
    }
    const T = MD.stores.get(APP.focus)?.ticks || []; if (T.length < 30) return null;
    const ds = MD.ds(APP.focus, T.slice(-Math.max(D.win, 300)));
    return { an: E.analyze(ds, { window: D.win, minTicks: SET.minTicks }), d: ds.d.slice(-D.win), T };
}
function digBody() {
    const r = digData(); if (!r) return empty("Waiting for ticks…", MD.tp() ? "Collecting history for " + esc(APP.focus) : "No market-data connection.");
    const { an } = r, dd = an.digits, tr = an.trans, sq = an.seq, rg = an.regime, have = r.T ? Math.min(r.T.length, APP.dig.win) : an.n;
    APP.dig.an = an;
    const pat = APP.dig.pat ? E.findPattern(r.d, APP.dig.pat) : null;
    const gram = k => sq.grams[k] ? `<table class="mini"><thead><tr><th>${k}-gram</th><th>seen</th><th>exp</th><th>z</th></tr></thead><tbody>${sq.grams[k].top.slice(0, 6).map(g => `<tr><td class="mono">${g.p.split("").map(dg).join("")}</td><td>${g.c}</td><td>${fx(g.e, 1)}</td><td class="${Math.abs(g.z) >= 3 ? "acc" : ""}">${fx(g.z, 1)}</td></tr>`).join("")}</tbody></table>` : `<p class="mut sm">${k}-grams need ${k === 4 ? 1000 : k === 3 ? 200 : 30}+ ticks</p>`;
    const zc = x => (Math.abs(x) >= 3 ? "acc" : Math.abs(x) >= 2 ? "warn" : "");
    return `${an.preliminary ? `<div class="banner warn"><b>PRELIMINARY</b> ${an.n} ticks${have < APP.dig.win ? ` (of ${APP.dig.win} requested — history still loading)` : ""}. In samples this small each digit routinely swings ±${pc(Math.sqrt(0.09 / an.n) * 2, 1)} from 10% by chance alone. Treat everything below as observation, not evidence.</div>` : ""}
    <div class="grid g-dl">
      ${card(`DIGIT DISTRIBUTION · ${an.n} TICKS`, `${distBars(dd)}
        <div class="legend"><span><i class="lg-b"></i>observed share</span><span><i class="lg-l"></i>10% uniform baseline</span><span><u class="observed">OBSERVED</u> deviation ≥2pp or |z|≥1.64</span><span><u class="supported">SUPPORTED</u> |z| ≥ ${dd.zc} (Bonferroni, 5%)</span></div>
        <div class="kpis k5">${kpi("χ² vs uniform", `p ${fx(dd.chiP, 3)}`, dd.chiP < 0.05 ? "distribution differs from uniform" : "consistent with uniform", dd.chiP < 0.05 ? "acc" : "")}${kpi("Entropy", fx(dd.ent, 3), "1.000 = perfectly uniform")}${kpi("Concentration", fx(dd.conc, 3), "1.0 uniform · 10 single digit")}${kpi("Stability", dd.stab == null ? "—" : pc(dd.stab, 0), "across sub-windows")}${kpi("Dominant / rare", `${dd.dominant.join(",") || "—"} / ${dd.rare.join(",") || "—"}`, "observed, not predictive")}</div>`, { cls: "span2" })}
      ${card("ROLLING DISTRIBUTION HEATMAP", `<div class="heat" style="grid-template-columns:28px repeat(${dd.heat.length},1fr)">${Array.from({ length: 10 }, (_, k) => `<b class="d${k}">${k}</b>${dd.heat.map((col, j) => `<i style="background:${heat(col[k])}" title="slice ${j + 1}: digit ${k} ${pc(col[k])}"></i>`).join("")}`).join("")}</div><div class="axis"><span>older</span><span>${dd.heat.length} slices of ${Math.floor(dd.n / Math.max(1, dd.heat.length))} ticks</span><span>recent</span></div>`)}
      ${card("TRANSITION MATRIX · P(next | previous)", `<div class="tm"><span></span>${Array.from({ length: 10 }, (_, b) => `<b class="d${b}">${b}</b>`).join("")}${tr.P.map((row, a) => `<b class="d${a}">${a}</b>${row.map((p, b) => `<i style="background:${heat(p)}" title="${a}→${b}: ${tr.M[a][b]} of ${tr.row[a]} (${pc(p)})">${tr.row[a] ? Math.round(p * 100) : ""}</i>`).join("")}`).join("")}</div>
        <div class="dist-meta"><span>independence χ² p ${fx(tr.p, 3)}</span><span>repeat rate ${pc(tr.diag)} (exp 10%)</span><span>${tr.N} transitions</span></div>
        <p class="mut sm">Transition probabilities describe the past window. They are features for strategy discovery — never a statement about the next digit.</p>`)}
      ${card("DIGIT GAP ANALYSIS · research only", `<table class="mini"><thead><tr><th>digit</th><th>current gap</th><th>avg</th><th>median</th><th>min</th><th>max</th><th>recent gaps</th><th title="probability of a gap this long or longer if digits are uniform">P(≥ gap)</th></tr></thead><tbody>${an.gaps.map(g => `<tr><td>${dg(g.k)}</td><td class="${g.pLong < 0.05 ? "acc" : ""}">${g.cur}</td><td>${fx(g.avg, 1)}</td><td>${fx(g.med, 0)}</td><td>${g.min ?? "—"}</td><td>${g.max ?? "—"}</td><td class="mono sm">${g.recent.join(" ")}</td><td>${pc(g.pLong, 1)}</td></tr>`).join("")}</tbody></table><p class="mut sm">A long gap does <b>not</b> make a digit “due”. Independent draws have no memory; gaps are tested as strategy features and must earn their place out-of-sample.</p>`)}
      ${card("STREAKS & POST-STREAK BEHAVIOUR", `<table class="mini"><thead><tr><th>run type</th><th>current</th><th>max</th><th>avg</th><th>after 3 in a row</th><th>continued</th></tr></thead><tbody>${an.streaks.map(s => `<tr><td>${s.name}</td><td>${s.cur}</td><td>${s.max}</td><td>${fx(s.avg, 2)}</td><td>${s.after3}</td><td>${s.cont == null ? "—" : pc(s.cont, 0)}</td></tr>`).join("")}</tbody></table>
        <div class="dist-meta"><span>longest same-digit run ${sq.maxRun}</span><span>after a repeat, repeated again ${sq.postRepeat.n ? pc(sq.postRepeat.p, 0) : "—"} (exp 10%)</span></div>`)}
      ${card("SEQUENCE EXPLORER", `<table class="mini"><thead><tr><th>pattern</th><th>observed</th><th>expected</th><th>z</th></tr></thead><tbody>
          <tr><td>repeat (7→7)</td><td>${sq.repeat.o}</td><td>${fx(sq.repeat.e, 1)}</td><td class="${zc(sq.repeat.z)}">${fx(sq.repeat.z, 2)}</td></tr>
          <tr><td>alternate (7→3→7)</td><td>${sq.alternate.o}</td><td>${fx(sq.alternate.e, 1)}</td><td class="${zc(sq.alternate.z)}">${fx(sq.alternate.z, 2)}</td></tr>
          <tr><td>ascending (2→3→4)</td><td>${sq.ascending.o}</td><td>${fx(sq.ascending.e, 1)}</td><td class="${zc(sq.ascending.z)}">${fx(sq.ascending.z, 2)}</td></tr>
          <tr><td>descending (6→5→4)</td><td>${sq.descending.o}</td><td>${fx(sq.descending.e, 1)}</td><td class="${zc(sq.descending.z)}">${fx(sq.descending.z, 2)}</td></tr></tbody></table>
        <div class="grams">${gram(2)}${gram(3)}${gram(4)}</div>
        ${pat ? `<div class="patres"><b>Pattern ${pat.pat.split("").map(dg).join("")}</b> seen ${pat.c}× (expected ${fx(pat.e, 1)}, z ${fx(pat.z, 2)}). Next digit after it (${pat.nextN} cases): ${distBars({ n: pat.nextN, pct: pat.nextP, counts: pat.next, role: pat.nextP.map(() => "NEUTRAL"), status: pat.nextP.map(() => "NEUTRAL"), trend: pat.nextP.map(() => "STEADY"), z: pat.nextP.map(() => 0), dev: pat.nextP.map(p => p - 0.1) }, false)}</div>` : ""}`)}
      ${card("TREND & MARKET REGIME", `<div class="regime"><div class="reg-big ${/UP/.test(rg.label) ? "up" : /DOWN/.test(rg.label) ? "dn" : ""}">${esc(rg.label.replace("_", " "))}</div>
          <div class="kpis k3">${kpi("Trend z (20t)", fx(rg.trend, 2), "slope ÷ σ√n")}${kpi("Momentum z (10t)", fx(rg.mom, 2))}${kpi("Volatility", rg.volLabel, `σ20/σ100 ${fx(rg.volR, 2)}`)}${kpi("Structure", rg.struct.join(" · ") || "—")}${kpi("Velocity", `${fx(rg.vel, 2)}/s`, "ticks per second")}${kpi("Range z (50t)", fx(rg.rangeZ, 2))}</div>
          <div class="tags">${rg.tags.map(t => `<span class="chip">${t.replace("_", " ")}</span>`).join("")}</div><canvas class="rspk" id="digRegSpk"></canvas><div class="axis"><span>trend z · last 80 ticks</span></div></div>`)}
    </div>`;
}
VIEWS.digits = () => {
    const D = APP.dig, live = D.src === "live";
    return `<div class="vh"><div><h2>Digit Lab</h2><p>Distribution, sequences, transitions, gaps, streaks and regime — labelled <b>OBSERVED</b> versus <b>STATISTICALLY SUPPORTED</b>.</p></div>
      <div class="vh-r"><button class="btn ghost" data-act="report">REPORT</button><button class="btn pri" data-cmd="Run ${D.win} ticks on ${APP.focus}">RUN LAB ON THIS WINDOW →</button></div></div>
      ${card("", `<div class="frow">
        ${fld("Market", `<select data-f="dig.market">${symOpts(APP.focus)}</select>`)}
        ${fld("Source", sel("dig.src", opts([["live", MD.src === "DEMO" ? "Live (DEMO feed)" : "Live Deriv stream"], ...E.FIXTURES.map(f => [f, `Fixture · ${f}`])], D.src)))}
        <div class="fld"><span>Window</span><div class="seg">${WINDOWS.map(w => `<button data-act="digWin" data-v="${w}" class="${D.win === w ? "on" : ""}">${w}</button>`).join("")}<input class="segin" data-f="dig.custom" placeholder="custom" value="${WINDOWS.includes(D.win) ? "" : D.win}"></div></div>
        ${fld("Pattern search", `<div class="inl"><input id="digPatIn" value="${esc(D.pat)}" placeholder="e.g. 737" inputmode="numeric"><button class="btn sm" data-act="digPat">FIND</button></div>`)}
        ${tog("dig.follow", D.follow, "Follow live")}
      </div>`)}
      <div class="grid g-dl0">
        ${live ? card(`LIVE STREAM · ${esc(APP.focus)}`, `<div id="digStream">${focusPanel()}</div>`, { cls: "streamcard" }) : card("FIXTURE", `<p>Deterministic <b>${esc(D.src)}</b> test stream — used to prove the engine detects real structure (biased, repeating, alternating) and refuses to see structure in random data.</p>`)}
        <div id="digBody">${digBody()}</div>
      </div>`;
};
AFTER.digits = () => { const an = APP.dig.an; if (an) spark($("digRegSpk"), an.regime.spark || [], CV().acc); };

/* ----- STRATEGY LAB ----- */
function condRow(c, i, F) {
    const fsel = `<select data-c="${i}.f">${opts(Object.keys(E.FEAT).map(k => [k, E.FEAT[k].label]), c.f)}</select>`;
    let rest = "";
    if (["dist", "trans", "seq", "trend", "mom", "vol", "streak", "gap"].includes(c.f)) {
        const ops = c.f === "trend" || c.f === "mom" ? [">=", "<=", "abs>=", "abs<="] : [">=", "<="];
        rest += `<select data-c="${i}.op">${opts(ops.map(o => [o, o.replace("abs", "|x|")]), c.op || ">=")}</select><input type="number" step="any" data-c="${i}.t" value="${c.t ?? 1}">`;
        if (c.f === "dist") rest += `<select data-c="${i}.w">${opts([[25, "25 ticks"], [50, "50 ticks"], [100, "100 ticks"]], c.w || 50)}</select>`;
        if (c.f === "streak") rest += `<select data-c="${i}.side">${opts([["loss", "misses"], ["win", "hits"]], c.side || "loss")}</select>`;
    } else if (c.f === "regime") rest += `<div class="mchk">${E.REG.map((r, k) => `<label><input type="checkbox" data-c="${i}.in.${k}"${c.in?.includes(k) ? " checked" : ""}>${r.replace("_", " ")}</label>`).join("")}</div>`;
    else if (c.f === "digit") rest += `<div class="mchk dgt">${Array.from({ length: 10 }, (_, k) => `<label><input type="checkbox" data-c="${i}.in.${k}"${c.in?.includes(k) ? " checked" : ""}>${k}</label>`).join("")}</div>`;
    return `<div class="cond"><span class="cn">${i ? "AND" : "IF"}</span>${fsel}${rest}<button class="x" data-act="labDel" data-i="${i}" title="remove">✕</button><div class="ct">${esc(E.condText(c, F.contract, F.barrier))}</div></div>`;
}
function simHtml() {
    const X = APP.sim; if (!X) return "";
    const R = X.R, segRow = (k, m) => m ? `<tr><td>${k}</td><td>${m.n}</td><td>${pc(m.wr)}</td><td class="${evCls(m.evUnit)}">${m.n ? sg(m.evUnit) : "—"}</td><td>${fx(m.net, 2)}u</td><td>${units(m.maxDD)}</td><td>${m.maxLS ?? "—"}</td><td>${m.n ? fx(m.pbe, 3) : "—"}</td></tr>` : "";
    const T = R.trades || [];
    return stratCard(R, { sym: X.sym, mart: X.mart ? `${X.mart.steps} step · ${MART_LABEL[X.mart.mode]}` : null, actions: `<div class="row"><button class="btn sm" data-act="labSave">SAVE TO LIBRARY</button><button class="btn sm ghost" data-act="labMart">MARTINGALE LAB</button><button class="btn sm ghost" data-act="labPlan">PLAN WITH THIS</button></div>` })
        + (T.length ? card("EQUITY · trade by trade", `<canvas class="eq" id="labEq"></canvas>`) : "")
        + card("TRAIN / VALIDATION / OUT-OF-SAMPLE", `<table class="mini"><thead><tr><th>segment</th><th>trades</th><th>win rate</th><th>EV/$1</th><th>net</th><th>max DD</th><th>max LS</th><th>p vs break-even</th></tr></thead><tbody>${segRow("TRAIN", R.seg.train)}${segRow("VALIDATION", R.seg.val)}${segRow("OUT-OF-SAMPLE", R.seg.oos)}</tbody></table>
            ${R.wfFolds ? `<div class="folds">${R.wfFolds.map((v, i) => `<div class="fold ${v == null ? "na" : v > 0 ? "up" : "dn"}" title="fold ${i + 1}: ${v == null ? "too few trades" : sg(v)}"><i style="height:${v == null ? 4 : clamp(Math.abs(v) * 300, 6, 60)}px"></i><span>F${i + 1}</span></div>`).join("")}<span class="mut sm">rolling walk-forward folds · EV per $1</span></div>` : ""}`)
        + (T.length ? card(`TRADE-BY-TRADE · ${T.length} simulated trades`, `<div class="tbl tall"><table class="mini"><thead><tr><th>#</th><th>signal tick</th><th>entry digit</th><th>exit digit</th><th>contract</th><th>stake</th><th>result</th><th>P/L</th><th>cum</th><th>Mart step</th><th>segment</th><th>reason</th></tr></thead><tbody>${(() => { let cum = 0; return T.map((t, i) => { cum += t.pnl; return `<tr><td>${i + 1}</td><td>${t.i}</td><td>${dg(t.ed)}</td><td>${dg(t.xd)}</td><td>${esc(cl(R.s.contract, R.s.barrier))}</td><td>${fx(t.st, 2)}</td><td class="${t.win ? "up" : "dn"}">${t.win ? "WIN" : "LOSS"}</td><td class="${evCls(t.pnl)}">${fx(t.pnl, 3)}</td><td>${fx(cum, 2)}</td><td>${t.step}</td><td>${t.seg}</td><td class="sm">${esc(t.why)} · ${esc(E.REG[t.reg] || "")}</td></tr>`; }).reverse().slice(0, 400).join(""); })()}</tbody></table></div>`) : "");
}
function optHtml() {
    const O = APP.opt; if (!O) return "";
    return card("PARAMETER SENSITIVITY", `${O.grid.length ? O.grid.map(g => `<div class="optg"><b>${esc(g.cond)}</b><div class="optr">${g.rows.map(r => `<div class="oc ${r.k === 0 ? "ctr" : ""}" title="threshold ${r.t} · ${r.n} trades · win ${pc(r.wr)} · OOS ${r.oos == null ? "—" : sg(r.oos)}"><small>${r.t}</small><b class="${evCls(r.evUnit)}">${sg(r.evUnit, 0)}</b><span>${r.n}t</span></div>`).join("")}</div></div>`).join("") : `<p class="mut">This strategy has no tunable thresholds.</p>`}
      <p class="${O.stable ? "up" : "warn"}">${O.stable ? "Stable: neighbouring thresholds keep the same sign of EV." : "Fragile: small threshold changes flip the result — a sign of overfitting."} Sensitivity σ ${sg(O.sensitivity)}.</p>`);
}
function libHtml() {
    if (!APP.lib.length) return card("STRATEGY LIBRARY", `<p class="mut">No saved strategies yet. Save from the lab, the arena or a plan — every save is versioned.</p>`);
    return card(`STRATEGY LIBRARY · ${APP.lib.length}`, `<div class="tbl"><table class="mini"><thead><tr><th>strategy</th><th>v</th><th>market</th><th>created</th><th>performance</th><th>status</th><th></th></tr></thead><tbody>${APP.lib.map(L => `<tr><td><b class="mono sm">${esc(L.key)}</b><small>${esc(L.s.name)}</small></td><td>v${L.version}</td><td>${esc(L.market)}</td><td class="sm">${new Date(L.created).toLocaleString()}</td><td class="sm">${L.perf ? `${L.perf.n}t · ${pc(L.perf.wr)} · <span class="${evCls(L.perf.evUnit)}">${sg(L.perf.evUnit)}</span>${L.perf.conf ? " · " + L.perf.conf : ""}` : "untested"}</td>
        <td><select data-lib="${L.uid}">${opts(["DRAFT", "TESTING", "VALIDATED", "PAPER", "ACTIVE", "ARCHIVED"].map(x => [x, x]), L.status)}</select></td><td class="nowrap"><button class="btn xs" data-act="libLoad" data-u="${L.uid}">LOAD</button><button class="btn xs ghost" data-act="libDel" data-u="${L.uid}">✕</button></td></tr>`).join("")}</tbody></table></div>`);
}
VIEWS.lab = () => {
    const F = APP.lab, C = E.CONTRACTS[F.contract], noBar = C.barriers[0] === null, ch = APP.livechk;
    return `<div class="vh"><div><h2>Strategy Lab</h2><p>Build a recipe, simulate it tick-by-tick, see every trade and why it was taken. Nothing here can place a trade.</p></div></div>
    <div class="grid g-lab">
      <div>
        ${card("RECIPE BUILDER", `<div class="frow">
            ${fld("Market", sel("lab.market", symOpts(F.market)))}${fld("Contract", sel("lab.contract", ctOpts(F.contract)))}${fld("Barrier", noBar ? `<select disabled><option>—</option></select>` : sel("lab.barrier", barOpts(F.contract, F.barrier)))}
            ${fld("History (ticks)", inp("lab.window", F.window, 'type="number" min="200" max="20000" step="100"'))}${fld("Cooldown (ticks)", inp("lab.cooldown", F.cooldown, 'type="number" min="0" max="100"'))}${fld("Stake (units)", inp("lab.stake", F.stake, 'type="number" min="0.35" step="0.01"'))}</div>
          <div class="sub">ENTRY CONDITIONS</div>
          <div class="conds-b">${F.conds.map((c, i) => condRow(c, i, F)).join("") || `<p class="mut">No conditions — the strategy enters on every free tick (fixed-contract baseline).</p>`}</div>
          <div class="inl"><select id="labAddF">${opts(Object.keys(E.FEAT).filter(k => k !== "always").map(k => [k, E.FEAT[k].label]), "dist")}</select><button class="btn sm" data-act="labAdd">+ ADD CONDITION</button></div>
          <div class="sub">THEN</div><div class="then">${esc(F.contract)}${noBar ? "" : " " + F.barrier} → wins when the ${esc(C.text(noBar ? null : F.barrier))} · theoretical baseline ${pc(C.p0(noBar ? null : Number(F.barrier)), 0)} · ${PAY.ratio(F.contract, noBar ? null : Number(F.barrier)).src} payout ${fx(PAY.ratio(F.contract, noBar ? null : Number(F.barrier)).r, 3)}×</div>
          <div class="sub">MARTINGALE (optional recovery — tested separately)</div>
          <div class="frow">${fld("Mode", sel("lab.martMode", opts(E.MART_MODES.map(m => [m, MART_LABEL[m]]), F.martMode)))}${fld("Max steps", inp("lab.martSteps", F.martSteps, 'type="number" min="1" max="8"'))}${fld("Multiplier", inp("lab.martMult", F.martMult, 'type="number" min="1.1" step="0.1"'))}${tog("lab.martAuto", F.martAuto, "Auto (payout-exact recovery)")}</div>
          <div class="btns"><button class="btn" data-act="labAnalyze">ANALYZE</button><button class="btn pri" data-act="labSim">SIMULATE</button><button class="btn" data-act="labCompare">COMPARE</button><button class="btn" data-act="labOpt">OPTIMIZE</button><button class="btn" data-act="labBest">BEST SETUP</button><button class="btn ghost" data-act="labSaveDraft">SAVE</button></div>`)}
        ${ch ? card(`LIVE CONDITION CHECK · ${esc(ch.sym)} · ${hms(ch.at)}`, `<div class="checks">${ch.vals.map(v => `<div class="chk ${v.pass ? "ok" : "no"}"><i>${v.pass ? "✓" : "✕"}</i><span>${esc(v.text)}</span><b>${typeof v.val === "number" ? fx(v.val, 2) : esc(v.val)}</b></div>`).join("")}<div class="chk ${ch.pass ? "ok" : "no"} big"><i>${ch.pass ? "●" : "○"}</i><span>${ch.pass ? "ALL CONDITIONS PASS on the current tick" : "WAIT — conditions not met on the current tick"}</span><b>regime ${esc(ch.regLabel)} · digit ${ch.digit}</b></div></div>`) : ""}
        ${optHtml()}
        ${libHtml()}
      </div>
      <div>${APP.sim ? simHtml() : card("RESULT", empty("No simulation yet", "Press SIMULATE to replay this recipe across history. At tick N it only ever sees ticks 0…N."))}</div>
    </div>`;
};
AFTER.lab = () => { const T = APP.sim?.R?.trades; if (T?.length) equityChart($("labEq"), T.map(t => t.pnl)); };

/* ----- STRATEGY ARENA ----- */
function catCard(label, R, key) {
    if (!R) return `<div class="cat none"><span>${label}</span><b>—</b><small>no proven strategy</small></div>`;
    return `<div class="cat" data-act="arenaCat" data-k="${key}"><span>${label}</span><b class="mono">${esc(R.s.id)}</b><small>${esc(cl(R.s.contract, R.s.barrier))} · ${pc(R.m.wr)} · <span class="${evCls(R.m.evUnit)}">${sg(R.m.evUnit)}</span> · ${R.v?.conf}</small></div>`;
}
function arenaRows() {
    const A = APP.arena, k = APP.arenaSort;
    const list = A.results.map((R, i) => ({ R, i }));
    const f = { rank: x => -x.i, score: x => x.R.score, ev: x => x.R.m.evUnit, wr: x => x.R.m.wr, oos: x => x.R.seg.oos.n ? x.R.seg.oos.evUnit : -9, rob: x => x.R.rob ?? -1, dd: x => -x.R.m.maxDD }[k] || (x => -x.i);
    list.sort((a, b) => f(b) - f(a));
    return list.slice(0, 120);
}
VIEWS.arena = () => {
    const F = APP.arenaF, A = APP.arena, th = (k, l) => `<th data-act="arenaSort" data-v="${k}" class="${APP.arenaSort === k ? "on" : ""}">${l}</th>`;
    return `<div class="vh"><div><h2>Strategy Arena</h2><p>Every candidate strategy competes on the same dataset. Ranking is a composite — never win rate alone — with an overfitting penalty and a false-discovery correction.</p></div></div>
    ${card("", `<div class="frow">
        ${fld("Market", sel("arena.market", symOpts(F.market)))}${fld("Contract", sel("arena.contract", ctOpts(F.contract, true)))}
        ${fld("Barrier", F.contract === "ANY" ? `<select disabled><option>all</option></select>` : sel("arena.barrier", barOpts(F.contract, F.barrier, true)))}
        ${fld("Window (ticks)", inp("arena.window", F.window, 'type="number" min="50" max="20000" step="50"'))}
        ${fld("Search depth", sel("arena.depth", opts([["full", "Full factory"], ["scan", "Quick (scan profile)"]], F.depth)))}
        <button class="btn pri big" data-act="arena">RUN ARENA</button></div>
        <p class="mut sm">Windows under 1000 ticks are used for discovery only; CAT validates on ${SET.holdoutTicks} earlier, unseen ticks (holdout). Larger windows split 60 / 20 / 20 into train / validation / out-of-sample.</p>`)}
    ${A ? `${card(`VERDICT · ${esc(A.sym)} · ${A.total} strategies · ${A.ms ? (A.ms / 1000).toFixed(1) + "s" : ""}`, `<p class="brief">${esc(A.brief || "")}</p>
        <div class="chips"><span class="chip ${A.validN ? "up" : ""}">${A.validN} proven</span><span class="chip">${A.candN} unproven candidates</span><span class="chip">${A.luck.eligible} with enough OOS trades</span><span class="chip ${A.luck.beats ? "up" : "warn"}">${esc(A.luck.text)}</span><span class="chip">${A.segs.mode === "HOLDOUT" ? `discovery ${A.segs.train[1] - A.segs.train[0]}t · holdout ${A.segs.oos[1] - A.segs.oos[0]}t` : `split train/val/OOS`}</span></div>`)}
      <div class="cats">${catCard("BEST OVERALL", A.cats.overall, "overall")}${catCard("BEST WIN RATE", A.cats.winrate, "winrate")}${catCard("BEST EXPECTED VALUE", A.cats.ev, "ev")}${catCard("BEST STABILITY", A.cats.stability, "stability")}${catCard("BEST LOW DRAWDOWN", A.cats.lowdd, "lowdd")}${catCard("BEST NO-MARTINGALE", A.cats.nomart, "nomart")}${catCard("BEST MARTINGALE-CONSTRAINED", A.cats.martc, "martc")}</div>
      ${APP.rb ? card(`RANDOM BASELINE · ${esc(APP.rb.sid)}`, `<table class="mini"><thead><tr><th>experiment</th><th>trades</th><th>win rate</th><th>EV/$1</th><th>net</th><th>max DD</th><th>max LS</th></tr></thead><tbody>${APP.rb.rows.map(r => `<tr><td>${esc(r.label)}</td><td>${r.n}</td><td>${pc(r.wr)}</td><td class="${evCls(r.evUnit)}">${sg(r.evUnit)}${r.band ? ` <small class="mut">[${sg(r.band[0], 0)} … ${sg(r.band[1], 0)}]</small>` : ""}</td><td>${fx(r.net, 1)}u</td><td>${units(r.maxDD)}</td><td>${r.maxLS ?? "—"}</td></tr>`).join("")}</tbody></table><p class="brief">${esc(APP.rb.text)}</p>`) : ""}
      ${card("COMPETITION TABLE", `<div class="tbl tall"><table class="arena"><thead><tr>${th("rank", "#")}<th>STRATEGY</th><th>CONTRACT</th><th>TRADES</th>${th("wr", "WIN RATE")}${th("ev", "EV/$1")}<th>PROFIT</th>${th("dd", "DRAWDOWN")}<th>LOSING STREAK</th>${th("oos", "OUT-OF-SAMPLE")}${th("rob", "ROBUST")}<th>WF</th>${th("score", "SCORE")}<th>VERDICT</th></tr></thead><tbody>${arenaRows().map(({ R, i }) => `<tr data-act="arenaRow" data-i="${i}" class="${R.v.tradable ? "ok" : R.v.valid ? "pre" : ""}">
        <td>${i + 1}</td><td><b class="mono sm">${esc(R.s.id)}</b><small>${esc(R.s.name)}</small></td><td>${esc(cl(R.s.contract, R.s.barrier))}</td><td>${R.m.n}</td><td>${pc(R.m.wr)} <small class="mut">/${pc(R.p0, 0)}</small></td>
        <td class="${evCls(R.m.evUnit)}">${sg(R.m.evUnit)}</td><td class="${evCls(R.m.net)}">${fx(R.m.net, 1)}u</td><td>${units(R.m.maxDD)}</td><td>${R.m.maxLS}</td>
        <td class="${evCls(R.seg.oos.evUnit)}">${R.seg.oos.n ? `${sg(R.seg.oos.evUnit)} <small class="mut">${R.seg.oos.n}t</small>` : "—"}</td><td>${R.rob == null ? "—" : pc(R.rob, 0)}</td><td>${pc(R.wf, 0)}</td>
        <td><div class="scbar"><i style="width:${R.score}%"></i><b>${R.score}</b></div></td><td>${confBadge(R.v)}</td></tr>`).join("")}</tbody></table></div>`)}`
        : card("", empty("No arena run yet", "Pick a market and a contract (or ANY) and run the arena. CAT generates controlled feature combinations — distribution, transition, sequence, trend, volatility, streak, gap, regime — and tests them all against the same ticks."))}
    ${disclaimer}`;
};
function arenaR(i) { return APP.arena?.results[i]; }
function openArenaDetail(R) {
    if (!R) return; APP.detail = R; const sym = APP.arena?.sym || APP.focus;
    openModal(`${esc(R.s.id)}`, stratCard(R, { sym }), `<button class="btn sm" data-act="dBaseline">RANDOM BASELINE</button><button class="btn sm" data-act="dMart">MARTINGALE LAB</button><button class="btn sm" data-act="dLab">LOAD IN LAB</button><button class="btn sm" data-act="dSave">SAVE</button><button class="btn sm pri" data-act="dPlan">PLAN WITH THIS</button>`);
}
function planFromR(R, sym) {
    const res = { arena: { cats: { overall: R.v?.tradable ? R : null, candidate: R.v?.valid ? R : null }, results: [R] }, mart: {}, brief: E.explain(R, { sym }).short };
    return makePlan(res, { sym, goal: { type: APP.planF.goalType, value: Number(APP.planF.goalValue) }, rank: "overall", mart: { enabled: false }, stake: Number(APP.planF.stake) || SET.defStake, window: APP.arena?.window || 0 });
}

/* ----- MARTINGALE LAB ----- */
VIEWS.mart = () => {
    const F = APP.martF, M = APP.mart, src = stratSources();
    const best = M ? (M.rows.find(r => r.steps === M.recSteps) || M.rows[0]) : null;
    return `<div class="vh"><div><h2>Martingale Lab</h2><p>Martingale is a recovery mechanism, not a strategy. CAT tests every strategy without it first, then measures what each extra step does to exposure, drawdown and the probability of breaching your limits — using the real payout maths.</p></div></div>
    ${card("", `<div class="frow">
        ${fld("Strategy", src.length ? sel("mart.src", opts(src.map(s => [s.key, s.label]), F.src || src[0].key)) : `<select disabled><option>run the planner, arena or lab first</option></select>`, "w2")}
        ${fld("Market data", sel("mart.market", symOpts(F.market)))}${fld("History (ticks)", inp("mart.window", F.window, 'type="number" min="300" max="20000" step="100"'))}
        ${fld("Base stake $", inp("mart.stake", F.stake, 'type="number" min="0.35" step="0.01"'))}${fld("Multiplier", inp("mart.mult", F.mult, 'type="number" min="1.1" step="0.1"'))}${tog("mart.auto", F.auto, "Auto: exact recovery from payout")}
        ${fld("Recovery timing", sel("mart.timing", opts(E.MART_MODES.filter(m => m !== "OFF").map(m => [m, MART_LABEL[m]]), F.timing)))}${fld("Steps (timing test)", inp("mart.steps", F.steps, 'type="number" min="1" max="8"'))}
        ${fld("Max stake $", inp("mart.maxStake", F.maxStake, 'type="number" min="0.35" step="0.5"'))}${fld("Max cycle loss $", inp("mart.maxCycleLoss", F.maxCycleLoss, 'type="number" min="1" step="1"'))}${fld("Session loss limit $", inp("mart.sessionLoss", F.sessionLoss, 'type="number" min="1" step="1"'))}
        ${fld("Bankroll $", inp("mart.balance", F.balance, 'type="number" min="1" step="10"'))}${fld("Session target $", inp("mart.target", F.target, 'type="number" min="0" step="1"'))}${fld("Risk tolerance %", inp("mart.riskTol", F.riskTol, 'type="number" min="0.5" max="50" step="0.5"'))}${fld("Monte Carlo runs", inp("mart.runs", F.runs, 'type="number" min="200" max="5000" step="100"'))}
        <button class="btn pri big" data-act="mart">RUN LAB</button></div>`)}
    ${M ? `<div class="banner ${M.recSteps ? "ok" : "warn"}"><b>RECOMMENDATION</b> ${esc(M.rec)}</div>${M.notes.map(n => `<div class="banner info">${esc(n)}</div>`).join("")}
      ${card(`OFF vs 1–5 STEPS · ${esc(M.sid)} · ${esc(M.sym)} · payout ${fx(M.r, 3)}× (${M.rSrc}) · ${M.auto ? "auto recovery" : "×" + M.mult} · ${MART_LABEL[M.timingMode]}`, `<div class="tbl"><table class="mini"><thead><tr><th>steps</th><th>trades</th><th>win rate</th><th>net</th><th>ROI / $ staked</th><th>max stake</th><th>cycle exposure</th><th>total staked</th><th>max DD</th><th>max LS</th><th>cycle failure</th><th>P(hit loss limit)</th><th>P(reach target)</th><th>P(bankroll bust)</th><th>budget</th></tr></thead><tbody>${M.rows.map(r => `<tr class="${r.steps === M.recSteps ? "sel" : ""}"><td><b>${r.steps ? r.steps : "OFF"}</b></td><td>${r.m.n}</td><td>${pc(r.m.wr)}</td><td class="${evCls(r.m.net)}">${money(r.m.net)}</td><td class="${evCls(r.m.roi)}">${sg(r.m.roi)}</td><td>${money(r.planMax)}</td><td>${money(r.planCycle)}</td><td>${money(r.m.staked)}</td><td>${money(r.m.maxDD)}</td><td>${r.m.maxLS}</td><td>${r.steps ? pc(r.failRate) : "—"}</td><td class="${r.mc && r.mc.pHit > M.cfg.riskTol ? "dn" : ""}">${r.mc ? pc(r.mc.pHit) : "—"}</td><td>${r.mc?.pTarget != null ? pc(r.mc.pTarget) : "—"}</td><td>${r.mc ? pc(r.mc.pBust) : "—"}</td><td>${r.within ? `<span class="up">✓ within</span>` : `<span class="dn">✕ exceeds</span>`}</td></tr>`).join("")}</tbody></table></div><p class="mut sm">Historical rows replay the real trade order; probabilities come from ${M.rows[0].mc?.runs || "—"} Monte Carlo sessions that resample the strategy's own outcomes in random order — Martingale is never judged on one lucky sequence.</p>`)}
      <div class="grid g-2">
        ${card("RECOVERY TIMING COMPARISON", `<table class="mini"><thead><tr><th>timing</th><th>trades</th><th>win rate</th><th>net</th><th>max stake</th><th>max DD</th><th>failures</th></tr></thead><tbody>${M.timing.map(r => `<tr><td>${MART_LABEL[r.mode]}</td><td>${r.m.n}</td><td>${pc(r.m.wr)}</td><td class="${evCls(r.m.net)}">${money(r.m.net)}</td><td>${money(r.m.maxStake)}</td><td>${money(r.m.maxDD)}</td><td>${r.fails}/${r.cycles}</td></tr>`).join("")}</tbody></table>
          <p class="mut sm">LOSS → NEXT TICK · LOSS → SKIP ONE → RECOVER · LOSS → WAIT → NEXT VALID SIGNAL · LOSS → WAIT FOR REGIME RESET → RECOVER</p>`)}
        ${card("RECOVERY MATHEMATICS", `<table class="mini"><thead><tr><th>step</th><th>×${M.mult} stake</th><th>loss so far</th><th>net if this step wins</th><th>auto stake</th><th>net if wins (auto)</th></tr></thead><tbody>${M.recovery.map(r => `<tr><td>${r.k}</td><td>${money(r.stakeMult)}</td><td>${money(r.cumMult)}</td><td class="${evCls(r.netMult)}">${money(r.netMult)}</td><td>${money(r.stakeAuto)}</td><td class="${evCls(r.netAuto)}">${money(r.netAuto)}</td></tr>`).join("")}</tbody></table>
          <p class="mut sm">At ${fx(M.r, 3)}× payout, full recovery of a loss plus the base profit needs a ×${fx(M.needMult, 2)} multiplier per step.</p>`)}
      </div>
      ${best?.mc ? card(`MONTE CARLO · ${best.steps ? best.steps + " step(s)" : "Martingale OFF"} · ${best.mc.runs} sessions × ${best.mc.N} trades`, `<div class="grid g-2"><canvas class="hist" id="mcHist"></canvas><div class="kpis k3">${kpi("Median session", money(best.mc.final.p50))}${kpi("5th percentile", money(best.mc.final.p5), "", "dn")}${kpi("95th percentile", money(best.mc.final.p95), "", "up")}${kpi("Mean max drawdown", money(best.mc.ddMean))}${kpi("95% max drawdown", money(best.mc.dd95))}${kpi("95% losing streak", best.mc.ls95)}${kpi("Max stake seen", money(best.mc.maxStake))}${kpi("P(loss limit)", pc(best.mc.pHit))}${kpi("P(bust)", pc(best.mc.pBust))}</div></div>`) : ""}`
        : card("", empty("No Martingale analysis yet", "Choose a strategy and run the lab. CAT will never describe Martingale as making a losing strategy safe."))}`;
};
AFTER.mart = () => { const M = APP.mart; if (!M) return; const b = M.rows.find(r => r.steps === M.recSteps) || M.rows[0]; if (b?.mc) histChart($("mcHist"), b.mc.hist); };

/* ----- TRADE PLANNER ----- */
function stepsHtml() {
    if (!APP.steps) return `<p class="mut">The pipeline appears here when you build a plan.</p>`;
    return `<ol class="pipe">${APP.steps.map((x, i) => `<li class="${x.s}"><i>${x.s === "ok" ? "✓" : x.s === "run" ? "" : x.s === "bad" ? "✕" : i + 1}</i><span>${x.t}</span>${x.note ? `<small>${esc(x.note)}</small>` : ""}</li>`).join("")}</ol>`;
}
function planCard(P) {
    if (!P) return card("", empty("No plan yet", "Set your goal and limits, then BUILD PLAN — or type a request in the command bar."));
    const R = P.R || P.sandbox;
    if (!R || (!P.R && P.sandbox)) {
        const c = P.closest;
        return `<div class="nogo"><div class="nogo-h"><span class="nogo-i">WAIT</span><div><h3>NO VALID SETUP</h3><p>CAT found nothing that survives validation on ${esc(P.market)}. Not trading is the correct answer.</p></div></div>
          <div class="reasons bad"><b>WHY CAT IS WAITING</b><ul>${(P.reasons.length ? P.reasons : ["no candidate passed the hard gates"]).map(x => `<li>${esc(x)}</li>`).join("")}</ul></div>
          ${c ? `<div class="closest"><b>Closest candidate:</b> ${esc(c.s.id)} — ${esc(cl(c.s.contract, c.s.barrier))} · ${pc(c.m.wr)} over ${c.m.n} trades · EV ${sg(c.m.evUnit)} · OOS ${c.seg.oos.n ? sg(c.seg.oos.evUnit) : "—"}</div>` : ""}
          <p class="brief">${esc(P.brief || "")}</p>
          <div class="sub">WHAT WOULD CHANGE THIS</div><ul class="sugg"><li>A longer window (more evidence) — try 2500 ticks.</li><li>Another market — <button class="btn xs" data-cmd="Scan all markets">SCAN ALL MARKETS</button></li><li>Real payouts — ${PAY.liveCount() ? "loaded" : "sign in so EV uses live proposals instead of the estimate"}.</li></ul>
          ${P.sandbox ? `<div class="row"><button class="btn warnb" data-act="paper">PAPER SANDBOX (unvalidated)</button></div>` : ""}</div>`;
    }
    const v = R.v || {}, ex = P.explain || E.explain(R, { sym: P.market }), m = P.mart || { mode: "OFF" }, g = P.goal;
    const head = P.tradable ? "BEST CURRENT SETUP" : P.riskBlocked ? "SETUP BLOCKED BY YOUR RISK LIMITS" : "PRELIMINARY HYPOTHESIS — PAPER ONLY";
    const canPaper = P.tradable || (P.prelim && SET.allowPrelimPaper) || SET.paperBypass, canLive = P.tradable && authValid() && MD.src === "DERIV";
    const row = (k, val) => `<div class="pl-r"><span>${k}</span><b>${val}</b></div>`;
    return `<div class="plan ${P.tradable ? "ok" : P.riskBlocked ? "bad" : "pre"}">
      <div class="plan-h"><div><span class="eyebrow">${head}</span><h3>${esc(P.market)} · ${esc(R.s.contract)}${R.s.barrier == null ? "" : " " + R.s.barrier}</h3><p class="mono sm">${esc(R.s.id)}</p></div><div class="plan-c">${confBadge(v)}<small>confidence</small></div></div>
      <div class="pl-g">
        ${row("MARKET", `${esc(P.market)} · ${esc(MD.name(P.market))}`)}${row("CONTRACT", `${esc(R.s.contract)} · ${esc(E.CONTRACTS[R.s.contract].text(R.s.barrier))}`)}${row("BARRIER", R.s.barrier ?? "—")}
        ${row("STRATEGY", esc(R.s.name))}${row("STAKE", money(P.stake))}${row("MARTINGALE", m.mode === "OFF" ? "OFF" : `${m.steps} step(s) · ${MART_LABEL[m.mode]} · ${m.auto ? "auto" : "×" + m.mult}`)}
        ${row("TARGET", g ? `${GOALS[g.type] || g.type} ${g.value}` : "—")}${row("STOP", `session loss ${money(P.sessionLoss)} · max stake ${money(P.maxStake)} · invalidation`)}
        ${row("SIMULATED", `${pc(R.m.wr)} win rate over ${R.m.n} trades · EV ${sg(R.m.evUnit)}/$1 · OOS ${R.seg.oos.n ? sg(R.seg.oos.evUnit) + " (" + R.seg.oos.n + "t)" : "—"}`)}
        ${row("RISK", `max DD ${units(R.m.maxDD)} · max losing streak ${R.m.maxLS} · cycle exposure ${money(P.bank?.cycleExp)}`)}
        ${row("PAYOUT", `${fx(R.r, 3)}× ${R.rSrc === "live" ? "(live proposal)" : "(estimate — re-quoted before any trade)"}`)}
        ${row("EXPECTATION", P.expect ? `${money(P.expect.evTrade)} EV/trade · ~${fx(P.expect.tph, 0)} trades/hour${P.expect.trades ? ` · ~${P.expect.trades} trades to goal${P.expect.minutes ? ` (~${fx(P.expect.minutes, 0)} min)` : ""}` : ""} — an average, not a promise` : "—")}
      </div>
      <div class="sub">ENTRY CONDITIONS</div><ul class="conds">${R.s.conds.map(c => `<li>${esc(E.condText(c, R.s.contract, R.s.barrier))}</li>`).join("")}<li>minimum sample satisfied · positive expected value · no strategy invalidation</li></ul>
      <div class="sub">INVALIDATION</div><ul class="conds inv"><li>${esc(ex.inval)}</li><li>Market enters an incompatible regime · data becomes stale · risk limit reached.</li></ul>
      ${P.reasons?.length ? `<div class="reasons ${P.riskBlocked ? "bad" : "warn"}"><b>${P.riskBlocked ? "BLOCKED" : "WHY PRELIMINARY"}</b><ul>${P.reasons.map(x => `<li>${esc(x)}</li>`).join("")}</ul></div>` : ""}
      ${P.martNote ? `<p class="mut sm">${esc(P.martNote)}</p>` : ""}
      <dl class="five"><dt>What it found</dt><dd>${esc(ex.found)}</dd><dt>Why it matters</dt><dd>${esc(ex.why)}</dd><dt>Risks</dt><dd>${esc(ex.risks)}</dd><dt>Next</dt><dd>${esc(P.tradable ? ex.next : "WAIT for live. Paper-test the hypothesis to gather evidence.")}</dd></dl>
      <div class="row"><button class="btn pri" data-act="paper"${canPaper ? "" : " disabled"}>START PAPER</button><button class="btn danger" data-act="live"${canLive ? "" : ` disabled title="${P.tradable ? "sign in with Deriv for live" : "LIVE needs a proven setup"}"`}>START LIVE…</button><button class="btn ghost" data-act="report">REPORT</button><button class="btn ghost" data-act="planSave">SAVE STRATEGY</button><button class="btn ghost" data-act="planMart">MARTINGALE LAB</button></div>
      ${disclaimer}</div>`;
}
VIEWS.plan = () => {
    const F = APP.planF, B = APP.best;
    return `<div class="vh"><div><h2>Trade Planner</h2><p>Describe the goal and your limits. CAT runs the full pipeline and returns a plan — or tells you to wait.</p></div></div>
    <div class="grid g-plan">
      <div>${card("GOAL & LIMITS", `<div class="frow">
          ${fld("Market", sel("plan.market", symOpts(F.market, [["ALL", "ALL MARKETS (scan first)"]])))}${fld("Contract", sel("plan.contract", ctOpts(F.contract, true)))}${fld("Barrier", F.contract === "ANY" ? `<select disabled><option>auto</option></select>` : sel("plan.barrier", barOpts(F.contract, F.barrier, true)))}
          ${fld("Analysis window", sel("plan.window", opts(WINDOWS.map(w => [w, `${w} ticks`]), F.window)))}${fld("Goal", sel("plan.goalType", opts(Object.entries(GOALS), F.goalType)))}${fld("Goal value", inp("plan.goalValue", F.goalValue, 'type="number" min="0" step="any"'))}
          ${fld("Stake $", inp("plan.stake", F.stake, 'type="number" min="0.35" step="0.01"'))}${fld("Rank by", sel("plan.rank", opts([["overall", "Best overall"], ["ev", "Highest EV"], ["winrate", "Highest win rate"], ["stability", "Most stable"], ["safety", "Safest (low drawdown)"]], F.rank)))}
          ${tog("plan.martOn", F.martOn, "Allow Martingale (only if within budget)")}${fld("Max recovery steps", inp("plan.martSteps", F.martSteps, 'type="number" min="1" max="6"'))}${fld("Recovery timing", sel("plan.martTiming", opts(E.MART_MODES.filter(m => m !== "OFF").map(m => [m, MART_LABEL[m]]), F.martTiming)))}${fld("Multiplier", inp("plan.martMult", F.martMult, 'type="number" min="1.1" step="0.1"'))}
        </div><p class="mut sm">Risk limits from Settings: session loss ${money(SET.sessionLoss)} · max stake ${money(SET.maxStake)} · max cycle loss ${money(SET.maxCycleLoss)}. A goal like “5 wins” means up to 5 <i>valid</i> wins — never 5 forced trades.</p>
        <button class="btn pri big full" data-act="plan"${APP.planBusy ? " disabled" : ""}>${APP.planBusy ? "RUNNING PIPELINE…" : "BUILD PLAN"}</button>`)}
        ${card("PIPELINE", `<div id="planSteps">${stepsHtml()}</div>`)}</div>
      <div>${planCard(APP.plan)}
        ${B ? card(`ANALYSIS SNAPSHOT · ${esc(B.sym)} · ${B.analysis.n} ticks`, `${distBars(B.analysis.digits, false)}<div class="dist-meta"><span>regime ${esc(B.analysis.regime.label)}</span><span>volatility ${B.analysis.regime.volLabel}</span><span>entropy ${fx(B.analysis.digits.ent, 3)}</span><span>χ² p ${fx(B.analysis.digits.chiP, 3)}</span><span>repeat ${pc(B.analysis.trans.diag)}</span>${B.analysis.preliminary ? `<span class="chip warn">PRELIMINARY</span>` : ""}</div>`) : ""}
        ${APP.arena?.cats ? `<div class="cats">${catCard("BEST OVERALL", APP.arena.cats.overall, "overall")}${catCard("BEST WIN RATE", APP.arena.cats.winrate, "winrate")}${catCard("BEST EV", APP.arena.cats.ev, "ev")}${catCard("BEST STABILITY", APP.arena.cats.stability, "stability")}${catCard("BEST LOW DD", APP.arena.cats.lowdd, "lowdd")}${catCard("BEST NO-MARTINGALE", APP.arena.cats.nomart, "nomart")}${catCard("BEST MART-CONSTRAINED", APP.arena.cats.martc, "martc")}</div>` : ""}
      </div></div>`;
};

/* ----- PAPER / LIVE EXECUTION ----- */
function execBody() {
    const S = EXEC.S;
    if (!S) {
        const P = APP.plan;
        return card("", `${empty("No active session", "Sessions start from a plan. PAPER uses live ticks and real proposals but never spends money. LIVE needs a proven plan, a signed-in Deriv account and an explicit confirmation.")}
          <div class="row center">${P ? `<button class="btn pri" data-act="paper">START PAPER · ${esc(P.R?.s.id || "plan")}</button><button class="btn danger" data-act="live"${P.tradable ? "" : " disabled"}>START LIVE…</button>` : `<button class="btn pri" data-act="go" data-v="plan">BUILD A PLAN</button>`}</div>`);
    }
    const run = S.state === "RUNNING", g = S.goal, gv = Number(g?.value) || 0;
    const prog = !g ? 0 : g.type === "PROFIT_TARGET" ? S.pl / gv : g.type === "WIN_COUNT" ? S.wins / gv : g.type === "TRADE_COUNT" ? S.n / gv : g.type === "TIME_LIMIT" ? (Date.now() - S.t0) / (gv * 60000) : g.type === "LOSS_LIMIT" ? -S.pl / gv : 0;
    const nextStake = S.pend && S.mart.mode !== "OFF" ? E.martStake(S.mart, S.stake, S.ratio, S.k, S.cyc) : S.stake;
    const sigCls = { VALID: "up", WEAKENING: "warn", INVALID: "dn", WAIT: "" }[S.sig] || "";
    return `<div class="ses-h ${S.mode === "LIVE" ? "live" : "paper"}">
        <div class="ses-mode">${S.mode}</div>
        <div class="ses-t"><b>${esc(S.sym)} · ${esc(cl(S.s.contract, S.s.barrier))}</b><span class="mono sm">${esc(S.s.id)}${S.bypass ? " · SANDBOX" : !S.tradable ? " · PRELIMINARY" : ""}</span><span>started ${hms(S.t0)} · ${dur((S.t1 || Date.now()) - S.t0)}${S.acct ? ` · ${S.acct.type.toUpperCase()} ${esc(S.acct.id)}` : ""}</span></div>
        <div class="ses-st st-${S.state.toLowerCase()}">${S.state}${S.why ? `<small>${esc(S.why)}</small>` : ""}</div>
        <div class="ses-b">${run ? `<button class="btn" data-act="sesPause">PAUSE</button>` : S.state === "PAUSED" ? `<button class="btn pri" data-act="sesResume">RESUME</button>` : ""}${S.state !== "STOPPED" ? `<button class="btn danger" data-act="sesStop">STOP</button>` : `<button class="btn" data-act="sesClear">CLEAR</button>`}</div></div>
      <div class="kpis">${kpi(S.mode === "PAPER" ? "Paper balance" : "Account balance", money(S.mode === "PAPER" ? S.bal : ACC.bal), `start ${money(S.bal0)}`)}${kpi("Session P/L", money(S.pl), "", evCls(S.pl))}${kpi("Wins / losses", `${S.wins} / ${S.losses}`, S.n ? `${pc(S.wins / S.n)} · ${S.n} trades` : "no trades")}${kpi("Drawdown", money(S.dd), `max ${money(S.maxDD)}`)}
        ${kpi("Opportunities", S.opp, "ticks where conditions passed")}${kpi("Rejected signals", S.rej, "failed the decision pipeline")}${kpi("Martingale", S.mart.mode === "OFF" ? "OFF" : `step ${S.k}/${S.mart.steps}`, S.mart.mode === "OFF" ? "" : `next stake ${money(nextStake)} · cycle ${money(S.cyc)}`)}${kpi("Payout", `${fx(S.ratio, 3)}×`, S.rSrc)}</div>
      <div class="grid g-2">
        ${card("SIGNAL", `<div class="sig ${sigCls}"><b>${S.sig}</b><span>${S.sigNote || (S.sig === "WAIT" ? "conditions not met — waiting is the correct action" : S.sig === "VALID" ? "conditions pass" : S.reval.note)}</span></div>
          <div class="checks">${(S.sigVals || []).map(v => `<div class="chk ${v.pass ? "ok" : "no"}"><i>${v.pass ? "✓" : "✕"}</i><span>${esc(v.text)}</span><b>${typeof v.val === "number" ? fx(v.val, 2) : esc(v.val)}</b></div>`).join("")}</div>
          <div class="dist-meta"><span>regime ${esc(S.reg)}</span><span>re-validation ${S.reval.state} · ${esc(S.reval.note)}</span></div>
          <div class="goal"><span>${g ? `${GOALS[g.type] || g.type} ${g.value}` : "no goal"}</span><div class="prog"><i style="width:${clamp(prog * 100, 0, 100)}%"></i></div><span>stop: session loss ${money(S.stops.sessionLoss)}</span></div>
          ${S.open ? `<div class="open"><b>OPEN ${S.open.kind === "live" ? "CONTRACT " + S.open.id : "PAPER TRADE"}</b> · stake ${money(S.open.stake)} · payout ${money(S.open.stake * S.open.r)} · signal digit ${dg(S.open.ed)} · ${S.open.kind === "paper" ? `tick ${S.open.seen}/${S.settle} ${S.open.path.map(dg).join("")}` : "awaiting settlement"}</div>` : ""}`)}
        ${card("EXECUTION DECISION PIPELINE", S.checks?.length ? `<ol class="pipe dp">${S.checks.map(c => `<li class="${c.ok ? "ok" : "bad"}"><i>${c.ok ? "✓" : "✕"}</i><span>${c.k}</span><small>${esc(c.note)}</small></li>`).join("")}</ol><p class="mut sm">last evaluated ${S.lastEval ? hms(S.lastEval) : "—"}</p>` : `<p class="mut">Runs on every valid signal: market → data → strategy → entry → payout → EV → risk → Martingale → stake → authorization → execute.</p>`)}
      </div>
      ${card("EQUITY", `<canvas class="eq" id="sesEq"></canvas>`)}
      <div class="grid g-2">
        ${card(`TRADES · ${S.trades.length}`, S.trades.length ? `<div class="tbl tall"><table class="mini"><thead><tr><th>time</th><th>entry</th><th>exit</th><th>stake</th><th>payout</th><th>result</th><th>P/L</th><th>step</th><th>reason</th></tr></thead><tbody>${S.trades.slice().reverse().map(t => `<tr><td>${hms(t.t)}</td><td>${dg(t.ed)}</td><td>${t.xd == null ? "?" : dg(t.xd)}</td><td>${money(t.stake)}</td><td>${fx(t.r, 3)}×</td><td class="${t.win ? "up" : "dn"}">${t.win ? "WIN" : "LOSS"}</td><td class="${evCls(t.pnl)}">${money(t.pnl)}</td><td>${t.step}</td><td class="sm">${esc(t.why)}</td></tr>`).join("")}</tbody></table></div>` : `<p class="mut">No trades yet.</p>`)}
        ${card("SESSION EVENTS", `<div class="events">${S.events.slice(0, 60).map(e => `<div class="lg ${e.cls}"><span class="t">${hms(e.t)}</span><span>${esc(e.text)}</span></div>`).join("")}</div>`)}
      </div>`;
}
VIEWS.exec = () => `<div class="vh"><div><h2>Paper / Live Engine</h2><p>Execution is separate from research. Every entry passes the same ten-step decision pipeline; LIVE additionally requires your explicit authorization.</p></div><div class="vh-r"><div class="modebig m-${curMode().toLowerCase()}">${curMode()}</div></div></div><div id="execBody">${execBody()}</div>`;
AFTER.exec = () => { const S = EXEC.S; if (S) equityChart($("sesEq"), S.trades.map(t => t.pnl), { unit: "$" }); };

/* ----- HISTORY ----- */
VIEWS.hist = () => `<div class="vh"><div><h2>History</h2><p>Analysis runs, strategy tests, discoveries, plans, scans and sessions. Reopen anything.</p></div><div class="vh-r"><button class="btn ghost" data-act="histExport">EXPORT JSON</button><button class="btn ghost" data-act="histClear">CLEAR</button></div></div>
  ${APP.hist.length ? card("", `<div class="tbl"><table class="mini hist"><thead><tr><th>time</th><th>type</th><th>title</th><th>summary</th><th></th></tr></thead><tbody>${APP.hist.map(h => `<tr><td class="nowrap">${new Date(h.t).toLocaleString()}</td><td><span class="chip">${h.kind.toUpperCase()}</span></td><td>${esc(h.title)}</td><td class="sm">${esc(h.summary)}</td><td class="nowrap"><button class="btn xs" data-act="histOpen" data-id="${h.id}">OPEN</button><button class="btn xs ghost" data-act="histDel" data-id="${h.id}">✕</button></td></tr>`).join("")}</tbody></table></div>`) : card("", empty("Nothing yet", "Every completed analysis lands here automatically."))}`;

/* ----- SETTINGS ----- */
VIEWS.set = () => {
    const n = (k, l, a = 'step="any"') => fld(l, `<input type="number" data-f="set.${k}" value="${esc(SET[k])}" ${a}>`);
    const st = APP.selftest;
    return `<div class="vh"><div><h2>Settings</h2><p>Defaults, risk limits, thresholds and connection. Saved in this browser.</p></div></div>
    <div class="grid g-2">
      ${card("CONNECTION · same route as Psychic Winner Manual Pro", `<div class="kv"><span>Auth</span><b>Deriv OAuth 2.0 · Authorization Code + PKCE</b><span>Token exchange</span><b class="mono sm">${esc(tokenUrl() === CFG.TOKEN_URL ? CFG.TOKEN_URL + " (direct)" : "proxy · " + tokenUrl())}</b><span>REST</span><b class="mono sm">${esc(CFG.REST)}/trading/v1/options/accounts → /otp</b><span>WebSocket</span><b>single-use OTP URL · re-issued on every reconnect</b><span>Redirect URL</span><b class="mono sm">${esc(redirectUri())}</b><span>Data source</span><b>${MD.src === "DEMO" ? "DEMO feed (signed out)" : "Deriv"}</b><span>Live payouts</span><b>${PAY.liveCount()} contracts quoted</b></div>
        <div class="frow">${fld("Deriv App ID", `<input id="setApp" value="${esc(ls.get("cat-appid", "") || "")}" placeholder="${CFG.APP_ID ? "set in CFG" : "your app id"}"${CFG.APP_ID ? " disabled" : ""}>`)}${fld("Token proxy URL (your proxy.js)", `<input id="setProxy" value="${esc(ls.get("cat-proxy", "") || "")}" placeholder="https://…/token">`)}<button class="btn" data-act="saveConn">SAVE</button></div>
        <div class="row">${authValid() ? `<button class="btn" data-act="signOut">SIGN OUT</button><button class="btn ghost" data-act="calibrate">RELOAD LIVE PAYOUTS</button>` : `<button class="btn pri" data-act="signIn">SIGN IN WITH DERIV</button>`}</div>`)}
      ${card("ANALYSIS & VALIDATION", `<div class="frow">${n("defWindow", "Default window (ticks)")}${fld("Default market", sel("set.defMarket", symOpts(SET.defMarket)))}${n("holdoutTicks", "Holdout ticks for small windows")}${n("minTicks", "Minimum sample (ticks)")}${n("minTrades", "Minimum simulated trades")}${n("minOos", "Minimum out-of-sample trades")}${n("minRob", "Minimum robustness (0–1)")}${n("fdr", "False-discovery rate")}${n("minPayout", "Minimum payout ×")}${n("margin", "Assumed margin (no live quote)")}${n("duration", "Contract duration (ticks)", 'min="1" max="10" step="1"')}${n("settle", "Settlement tick offset", 'min="1" max="11" step="1"')}${n("cooldown", "Cooldown after trade (ticks)", 'min="0" step="1"')}</div>
        <p class="mut sm">Settlement offset: a signal on tick N settles on tick N + offset (entry spot = next tick, exit after the duration). Default 2 = 1-tick contract.</p>`)}
      ${card("RISK & BANKROLL", `<div class="frow">${n("balance", "Paper starting balance $")}${n("defStake", "Default stake $")}${n("sessionLoss", "Max session loss $")}${n("maxStake", "Max stake $")}${n("maxCycleLoss", "Max Martingale cycle loss $")}${n("target", "Default target profit $")}${n("riskTol", "Risk tolerance (P of breach)")}${n("martSteps", "Default max Martingale steps")}${n("martMult", "Default multiplier")}${fld("Default recovery timing", sel("set.martTiming", opts(E.MART_MODES.filter(m => m !== "OFF").map(m => [m, MART_LABEL[m]]), SET.martTiming)))}${tog("set.martAuto", SET.martAuto, "Auto (payout-exact) recovery by default")}</div>`)}
      ${card("SCANNER & EXECUTION", `<div class="frow">${n("scanTicks", "Scanner ticks per market")}${n("staleSec", "Stale data after (s)")}${n("graceSec", "Reconnect grace period (s)")}${tog("set.pulse", SET.pulse, "Stream all markets (live pulse)")}${tog("set.allowPrelimPaper", SET.allowPrelimPaper, "Allow PRELIMINARY setups in PAPER")}${tog("set.paperBypass", SET.paperBypass, "Paper sandbox: allow unvalidated strategies (engine testing)")}${tog("set.autoResume", SET.autoResume, "Auto-resume paper sessions after reload / reconnect")}${tog("set.experimental", SET.experimental, "Experimental contracts: DIGITODD / DIGITEVEN")}</div>
        <p class="mut sm">LIVE never bypasses validation, never starts from a command alone and always shows the full risk summary first.</p>`)}
      ${card("APPEARANCE", `<div class="frow">${fld("Theme", sel("set.theme", opts([["midnight", "Midnight"], ["graphite", "Graphite"], ["contrast", "High contrast"]], SET.theme)))}${fld("Accent", sel("set.accent", opts([["amber", "CAT amber"], ["cyan", "Signal cyan"], ["violet", "Lab violet"]], SET.accent)))}${fld("Density", sel("set.density", opts([["comfortable", "Comfortable"], ["compact", "Compact"]], SET.density)))}${tog("set.sound", SET.sound, "Sound on signals & results")}</div>`)}
      ${card("ENGINE SELF-TESTS", `<p class="mut sm">Deterministic fixtures prove the engine: precise digit extraction, no look-ahead, detection of real structure, and no false discoveries on random data.</p><button class="btn" data-act="selftest">RUN SELF-TESTS</button>${st ? `<div class="tests">${st.map(t => `<div class="${t.ok ? "up" : "dn"}">${t.ok ? "✓" : "✕"} ${esc(t.name)}${t.info ? ` <small class="mut">${esc(t.info)}</small>` : ""}</div>`).join("")}<b>${st.filter(t => t.ok).length}/${st.length} passed</b></div>` : ""}`)}
      ${card("DATA", `<div class="row"><button class="btn ghost" data-act="resetSet">RESET SETTINGS</button><button class="btn ghost" data-act="wipe">CLEAR ALL LOCAL DATA</button></div><p class="mut sm">Tokens are kept only in this browser's storage, never logged, never sent anywhere except Deriv, and never placed in a URL.</p>`)}
    </div>`;
};

/* ================================================================
   MODALS · REPORTS · SELF-TESTS
================================================================ */
function openModal(title, body, foot = "") { $("mdTitle").innerHTML = title; $("mdBody").innerHTML = body; $("mdFoot").innerHTML = foot; $("modal").hidden = false; }
function closeModal() { $("modal").hidden = true; APP.detail = null; }
function openProfile(sym) {
    const r = APP.scan.rows[sym], T = MD.stores.get(sym)?.ticks || [], x = T[T.length - 1];
    let an = null; if (T.length >= 60) an = E.analyze(MD.ds(sym, T.slice(-Math.min(T.length, 1000))), { minTicks: SET.minTicks });
    const best = k => { const B = r?.byC?.[k]; return B ? `${esc(cl(B.s.contract, B.s.barrier))} <small class="${evCls(B.m.evUnit)}">${sg(B.m.evUnit)}</small> ${confBadge(B.v)}` : "—"; };
    const d = an?.digits;
    const body = `<div class="prof"><div class="prof-h"><div><h3>${esc(sym)}</h3><p>${esc(MD.name(sym))} · ${MD.dec(sym)} decimals</p>${x ? `<div class="fp-px">${priceHtml(x.q, MD.dec(sym))}</div>` : ""}</div>${x ? `<div class="bigdigit d${x.d}">${x.d}</div>` : ""}</div>
      <div class="pl-g">${[["CURRENT DIGIT", x ? dg(x.d) : "—"], ["REGIME", an ? esc(an.regime.label.replace("_", " ")) : r?.regime || "—"], ["VOLATILITY", an ? an.regime.volLabel : r?.volLabel || "—"], ["DIGIT ENTROPY", d ? fx(d.ent, 3) : "—"], ["χ² vs UNIFORM", d ? `p ${fx(d.chiP, 3)}` : "—"], ["DOMINANT DIGITS", d?.dominant.length ? d.dominant.map(dg).join("") : "none"], ["LOW DIGITS", d?.rare.length ? d.rare.map(dg).join("") : "none"], ["BEST OVER", best("OVER")], ["BEST UNDER", best("UNDER")], ["BEST DIFF", best("DIFF")], ["BEST MATCH", best("MATCH")], ["BEST STRATEGY", r?.best ? `${esc(r.best.s.id)} ${confBadge(r.best.v)}` : "scan to evaluate"], ["STATUS", r?.status ? statusChip(r.status) : "—"]].map(([k, v]) => `<div class="pl-r"><span>${k}</span><b>${v}</b></div>`).join("")}</div>
      ${d ? `<div class="sub">DISTRIBUTION · ${d.n} TICKS</div>${distBars(d, false)}` : ""}</div>`;
    openModal(`Market profile · ${esc(sym)}`, body, `<button class="btn sm" data-act="pDig" data-sym="${sym}">DIGIT LAB</button><button class="btn sm" data-act="pArena" data-sym="${sym}">RUN ARENA</button><button class="btn sm pri" data-act="pPlan" data-sym="${sym}">BUILD PLAN</button><button class="btn sm ghost" data-act="fav" data-sym="${sym}">${APP.favs.has(sym) ? "★ UNFAVORITE" : "☆ FAVORITE"}</button>`);
}
function buildReport() {
    const B = APP.best, A = APP.arena, P = APP.plan, an = B?.analysis || APP.dig.an;
    if (!an && !A) return null;
    const L = [], sym = B?.sym || A?.sym || APP.focus;
    L.push(`# CAT Research Report — ${sym}`, `Generated ${new Date().toLocaleString()} · CAT Digit Intelligence Lab v${VERSION} · data source: ${MD.src === "DEMO" ? "DEMO feed (synthetic)" : "Deriv"} · payouts: ${PAY.liveCount() ? "live proposals" : `estimated (${pc(SET.margin)} margin)`}`, "");
    if (an) {
        const d = an.digits;
        L.push(`## Market & window`, `- Market: ${sym} (${MD.name(sym)}), ${an.dec} decimals`, `- Analysis window: ${an.n} ticks${an.preliminary ? " — **PRELIMINARY** (below the " + SET.minTicks + "-tick minimum)" : ""}`, `- Regime: ${an.regime.label} · trend z ${fx(an.regime.trend)} · volatility ${an.regime.volLabel} (σ ratio ${fx(an.regime.volR)})`, "");
        L.push(`## Digit distribution`, `| digit | count | share | deviation | z | label |`, `|---|---|---|---|---|---|`, ...d.counts.map((c, k) => `| ${k} | ${c} | ${pc(d.pct[k])} | ${sg(d.dev[k])} | ${fx(d.z[k])} | ${d.status[k]} |`), "", `χ² vs uniform p = ${fx(d.chiP, 4)} · entropy ${fx(d.ent, 4)} · SUPPORTED requires |z| ≥ ${d.zc} (Bonferroni).`, "");
        L.push(`## Sequences`, `- Repeats ${an.seq.repeat.o} vs ${fx(an.seq.repeat.e, 1)} expected (z ${fx(an.seq.repeat.z)})`, `- Alternations ${an.seq.alternate.o} vs ${fx(an.seq.alternate.e, 1)} (z ${fx(an.seq.alternate.z)})`, `- Ascending runs ${an.seq.ascending.o} vs ${fx(an.seq.ascending.e, 1)} · descending ${an.seq.descending.o} vs ${fx(an.seq.descending.e, 1)}`, "");
        L.push(`## Transitions`, `- Independence χ² p = ${fx(an.trans.p, 4)} · repeat rate ${pc(an.trans.diag)}`, ...an.trans.top.slice(0, 5).map(c => `- ${c.a}→${c.b}: ${pc(c.p)} (z ${fx(c.z)})`), "");
    }
    if (A) {
        L.push(`## Candidate strategies & simulation`, A.brief || "", "", `${A.total} strategies tested · ${A.validN} proven · ${A.candN} survived hard gates · ${A.luck.text}`, "", `| # | strategy | contract | trades | win rate | EV/$1 | OOS EV | robust | score | verdict |`, `|---|---|---|---|---|---|---|---|---|---|`,
            ...A.results.slice(0, 12).map((R, i) => `| ${i + 1} | ${R.s.id} | ${cl(R.s.contract, R.s.barrier)} | ${R.m.n} | ${pc(R.m.wr)} | ${sg(R.m.evUnit)} | ${R.seg.oos.n ? sg(R.seg.oos.evUnit) : "—"} | ${R.rob == null ? "—" : pc(R.rob, 0)} | ${R.score} | ${R.v.conf} |`), "");
        L.push(`## Validation`, A.segs.mode === "HOLDOUT" ? `Discovery on the last ${A.window} ticks; validation on ${A.segs.oos[1] - A.segs.oos[0]} earlier unseen ticks.` : `Chronological split: train ${A.segs.train[1] - A.segs.train[0]} / validation ${A.segs.val ? A.segs.val[1] - A.segs.val[0] : 0} / out-of-sample ${A.segs.oos[1] - A.segs.oos[0]} ticks; 5-fold walk-forward consistency; Benjamini–Hochberg FDR ${pc(SET.fdr, 0)} on out-of-sample p-values vs break-even.`, "");
    }
    const ml = P?.ml || APP.mart;
    if (ml) L.push(`## Risk & Martingale`, ml.rec, "", `| steps | net | max stake | cycle exposure | P(hit loss limit) | within budget |`, `|---|---|---|---|---|---|`, ...ml.rows.map(r => `| ${r.steps || "OFF"} | ${money(r.m.net)} | ${money(r.planMax)} | ${money(r.planCycle)} | ${r.mc ? pc(r.mc.pHit) : "—"} | ${r.within ? "yes" : "no"} |`), "", ...ml.notes.map(n => `> ${n}`), "");
    L.push(`## Recommendation`);
    if (P?.R && P.tradable) L.push(`**${P.market} · ${cl(P.R.s.contract, P.R.s.barrier)} · ${P.R.s.id}** — confidence ${P.R.v.conf}.`, ...P.R.s.conds.map(c => `- ${E.condText(c, P.R.s.contract, P.R.s.barrier)}`), "", P.explain?.why || "", P.explain?.inval || "");
    else if (P?.prelim) L.push(`**No proven setup — WAIT for live.** Best unproven hypothesis: ${P.R.s.id} (PRELIMINARY): ${P.reasons.join("; ")}.`);
    else L.push(`**NO VALID SETUP — WAIT.** ${P?.reasons?.join("; ") || ""}`);
    L.push("", `## Limitations`, `- Simulated results over a finite sample; historical performance is not a guarantee of future results.`, `- Deriv synthetic indices are generated to be random; persistent digit edges should not be expected, and the house margin must be overcome.`, `- Small samples (< ${SET.minTicks} ticks) are PRELIMINARY by definition.`, `- ${PAY.liveCount() ? "Payouts from live proposals; they can change." : "Payouts are ESTIMATES until live proposals are loaded."}`, `- Settlement assumed ${SET.settle} ticks after the signal tick.`, `- Many strategies were tested; significance is corrected for multiple testing, but residual false discoveries remain possible.`);
    return L.join("\n");
}
function mdToHtml(md) {
    return md.split("\n").map(l => {
        if (/^# /.test(l)) return `<h2>${esc(l.slice(2))}</h2>`; if (/^## /.test(l)) return `<h3>${esc(l.slice(3))}</h3>`;
        if (/^\|/.test(l)) { if (/^\|[-| ]+\|$/.test(l)) return ""; return `<div class="mdrow">${l.split("|").slice(1, -1).map(c => `<span>${esc(c.trim()).replace(/\*\*(.+?)\*\*/g, "<b>$1</b>")}</span>`).join("")}</div>`; }
        if (/^- /.test(l)) return `<li>${esc(l.slice(2)).replace(/\*\*(.+?)\*\*/g, "<b>$1</b>")}</li>`; if (/^> /.test(l)) return `<blockquote>${esc(l.slice(2))}</blockquote>`;
        return l.trim() ? `<p>${esc(l).replace(/\*\*(.+?)\*\*/g, "<b>$1</b>")}</p>` : "";
    }).join("");
}
function download(name, text, type = "text/plain") { const a = document.createElement("a"); a.href = URL.createObjectURL(new Blob([text], { type })); a.download = name; a.click(); setTimeout(() => URL.revokeObjectURL(a.href), 2000); }
function openReport() {
    const md = buildReport(); if (!md) return void toast("Run an analysis first (planner, arena or Digit Lab).", 3000, "bad");
    APP.reportMd = md;
    openModal("Research report", `<div class="report">${mdToHtml(md)}</div>`, `<button class="btn sm" data-act="dlMd">DOWNLOAD .MD</button><button class="btn sm" data-act="dlJson">DOWNLOAD .JSON</button><button class="btn sm ghost" data-act="printRep">PRINT</button>`);
}
function runSelfTests() {
    const out = [], ok = (name, c, info = "") => out.push({ name, ok: Boolean(c), info: c ? "" : String(info) });
    try {
        ok("digit 123.4 @2dp → 0 (JSON drops trailing zero)", E.digitOf(123.4, 2) === 0);
        ok("digit 1234.5678 @4dp → 8", E.digitOf(1234.5678, 4) === 8);
        ok("digit 0.1+0.2 @2dp → 0", E.digitOf(0.1 + 0.2, 2) === 0);
        const U = E.fixture("uniform", 3000, 11), B = E.fixture("biased", 3000, 12), Rp = E.fixture("repeating", 3000, 13);
        ok("uniform fixture: consistent with uniform", E.digitStats(U.d).chiP > 0.001);
        const db = E.digitStats(B.d); ok("biased fixture: digit 7 STATISTICALLY SUPPORTED", db.status[7] === "SUPPORTED", pc(db.pct[7]));
        ok("repeating fixture: repeat excess detected", E.seqStats(Rp.d).repeat.z > 5);
        ok("alternating fixture: alternation detected", E.seqStats(E.fixture("alternating", 3000, 14).d).alternate.z > 5);
        ok("trend fixture: UP regime", /UP|BREAKOUT/.test(E.regimeNow(E.fixture("trend", 600, 3)).label));
        ok("volatility fixtures ordered", E.regimeNow(E.fixture("highvol", 600, 5)).sigma > E.regimeNow(E.fixture("lowvol", 600, 5)).sigma * 5);
        const ds = E.fixture("uniform", 1200, 21), full = E.buildCF(ds, "DIGITOVER", 3), cut = E.buildCF(E.sliceDS(ds, 0, 601), "DIGITOVER", 3);
        ok("no look-ahead: features identical when the future is removed", Math.abs(full.dist[50][600] - cut.dist[50][600]) < 1e-6 && (Number.isNaN(full.trans[600]) ? Number.isNaN(cut.trans[600]) : Math.abs(full.trans[600] - cut.trans[600]) < 1e-6));
        const sim = E.simulate(ds, E.mkStrat("DIGITOVER", 3, [{ f: "always" }]), { r: 1.37, settle: 2 });
        ok("trades settle strictly after the signal and never overlap", sim.trades.every((t, k) => t.j === t.i + 2 && (k === 0 || t.i >= sim.trades[k - 1].j)));
        ok("EV formula: wr·payout − 1", Math.abs(E.metrics([{ win: true, st: 1, pnl: 0.2 }, { win: false, st: 1, pnl: -1 }], 1.2, 0.8).evUnit - (-0.4)) < 1e-9);
        ok("×2 Martingale does not recover at 1.2× payout", E.martStake({ mult: 2 }, 1, 1.2, 1, 1) * 0.2 - 1 < 0);
        const A1 = E.arena(E.fixture("biased", 3000, 41), { contract: "DIGITMATCH", margin: 0.04 });
        ok("real edge proven: MATCH 7 on biased data", A1.cats.overall && A1.cats.overall.s.barrier === 7, A1.cats.overall?.s.id);
        let fp = 0; [101, 202, 303].forEach(sd => { fp += E.arena(E.fixture("uniform", 3000, sd), { margin: 0.04, depth: "scan" }).validN; });
        ok("no false discoveries on random data (3 seeds × all contracts)", fp === 0, `${fp} proven`);
        ok("natural language → structured command", (() => { const c = E.parse("Run 100 ticks on R_50 and test every reasonable OVER 1 strategy without Martingale"); return c.market === "R_50" && c.contractType === "DIGITOVER" && c.barrier === 1 && c.analysisTicks === 100 && c.martingale.enabled === false; })());
        ok("“Start live” is only a request", E.parse("Start live").execution === "live_request");
    } catch (e) { ok("self-test crashed", false, errText(e)); }
    APP.selftest = out; log(`Self-tests: ${out.filter(t => t.ok).length}/${out.length} passed.`, out.every(t => t.ok) ? "win" : "error"); render();
}
/* ================================================================
   RENDERING · LIVE UPDATES
================================================================ */
function curMode() { if (EXEC.active()) return EXEC.S.mode; if (APP.jobs.length || APP.scan.running || APP.planBusy) return "SIMULATION"; return "ANALYSIS"; }
function go(v) {
    if (!VIEWS[v]) v = "overview";
    if (APP.view !== v) { APP.view = v; ls.set("cat-view", v); $("main").scrollTop = 0; }
    document.body.classList.remove("navopen");
    render();
}
function render() {
    const v = APP.view, el = $("main"); if (!el) return;
    document.querySelectorAll("#nav [data-view]").forEach(b => b.classList.toggle("on", b.dataset.view === v));
    const sc = el.scrollTop;
    try { el.innerHTML = `<div class="view v-${v}">${VIEWS[v]()}</div>`; } catch (e) { console.error(e); el.innerHTML = card("", empty("This panel failed to render", esc(errText(e)))); log(`Render ${v} → ${errText(e)}`, "error"); }
    el.scrollTop = sc;
    try { AFTER[v]?.(); } catch (e) { console.error(e); }
    topUI(); jobUI();
}
let liveRaf = 0, lastHeavy = 0, lastDig = 0;
function scheduleLive() { if (!liveRaf) liveRaf = requestAnimationFrame(() => { liveRaf = 0; liveUpdate(); }); }
function liveUpdate() {
    topUI(); jobUI();
    const v = APP.view, now = Date.now(), heavy = now - lastHeavy > 400;
    try {
        if (v === "overview") {
            const f = $("ovFocus"); if (f) f.innerHTML = focusPanel();
            if (heavy) {
                lastHeavy = now;
                const k = $("ovKpis"); if (k) k.innerHTML = ovKpis();
                const p = $("ovPulse"); if (p) { p.innerHTML = pulseHtml(); drawPulse(); }
                const d = $("ovDist"); if (d) d.innerHTML = miniDist(APP.focus);
            }
        } else if (v === "scanner") { if (heavy) { lastHeavy = now; const t = $("scanTable"); if (t) t.innerHTML = scanTable(); const pr = document.querySelector(".vh .prog"); if (pr && APP.scan.running) { pr.querySelector("i").style.width = `${APP.scan.done / Math.max(1, APP.scan.total) * 100}%`; pr.querySelector("span").textContent = `${APP.scan.done}/${APP.scan.total}`; } if (!APP.scan.running && document.querySelector('[data-act="scan"][disabled]')) render(); } }
        else if (v === "digits") {
            const s = $("digStream"); if (s) s.innerHTML = focusPanel();
            if (APP.dig.follow && APP.dig.src === "live" && now - lastDig > 900) { lastDig = now; const b = $("digBody"); if (b) { b.innerHTML = digBody(); AFTER.digits(); } }
        } else if (v === "exec") { if (heavy) { lastHeavy = now; const b = $("execBody"); if (b) { b.innerHTML = execBody(); AFTER.exec(); } const mb = document.querySelector(".modebig"); if (mb) { mb.className = `modebig m-${curMode().toLowerCase()}`; mb.textContent = curMode(); } } }
        else if (v === "plan") { const s = $("planSteps"); if (s) s.innerHTML = stepsHtml(); }
    } catch (e) { console.error(e); }
}
function topUI() {
    const m = curMode(), mb = $("modeBadge");
    if (mb) { mb.className = `mode m-${m.toLowerCase()}`; mb.querySelector("b").textContent = m; mb.title = m === "LIVE" ? "LIVE — real money" : m === "PAPER" ? "Paper trading — no real money" : m === "SIMULATION" ? "Running simulations" : "Research only — nothing can trade"; }
    document.body.dataset.mode = m.toLowerCase();
    const d = $("connDot"), t = $("connText");
    if (d && t) {
        let st, txt;
        if (MD.src === "DEMO") { st = "demo"; txt = "DEMO FEED"; }
        else if (TRADE.on) { st = "on"; txt = "DERIV LIVE"; }
        else if (TRADE.state === "wait") { st = "mid"; txt = `RECONNECT ${Math.max(0, Math.ceil((TRADE.nextAt - Date.now()) / 1000))}s`; }
        else if (TRADE.state === "mid") { st = "mid"; txt = "CONNECTING"; }
        else if (PUB?.on) { st = "on"; txt = "PUBLIC DATA"; }
        else { st = "off"; txt = "OFFLINE"; }
        d.className = `dot ${st}`; t.textContent = txt;
    }
    const bal = $("acctBal"); if (bal) bal.textContent = TRADE.on && ACC.list.length ? `${money(ACC.bal)} ${ACC.cur}` : "";
    const acct = document.querySelector(".acct"); if (acct) acct.classList.toggle("real", ACC.type === "real" && TRADE.on);
    $("loginBtn").hidden = authValid(); $("logoutBtn").hidden = !authValid();
    const sb = $("sbStreams"); if (sb) sb.textContent = `${[...MD.stores.values()].filter(s => s.subId).length} streams · ${MD.tickCount} ticks`;
    const ss = $("sbSrc"); if (ss) ss.textContent = MD.src === "DEMO" ? "DEMO data" : "Deriv data";
    const sw = $("sbWorker"); if (sw) sw.textContent = JOBS.ok ? "worker ✓" : "main-thread";
    const ex = document.querySelector('#nav [data-view="exec"]'); if (ex) ex.classList.toggle("live", EXEC.active());
}
function jobUI() {
    const el = $("sbJob"); if (!el) return;
    const j = APP.jobs[APP.jobs.length - 1];
    if (!j && !APP.scan.running) { el.hidden = true; return; }
    el.hidden = false;
    const p = j ? j.p : APP.scan.done / Math.max(1, APP.scan.total);
    el.querySelector("i").style.width = `${clamp(p * 100, 2, 100)}%`;
    el.querySelector("span").textContent = j ? `${j.label}${j.msg ? " · " + j.msg : ""}` : `Scanning ${APP.scan.done}/${APP.scan.total}`;
}

/* ---------- market focus + live pulse subscriptions ---------- */
let focusUnsub = null; const pulseUnsub = new Map();
const onLiveTick = () => scheduleLive();
function setFocus(sym) {
    if (!sym) return;
    focusUnsub?.(); APP.focus = sym; ls.set("cat-focus", sym);
    focusUnsub = MD.subscribe(sym, onLiveTick);
    if (APP.dig.src === "live" && MD.store(sym).ticks.length < APP.dig.win) MD.load(sym, APP.dig.win).then(scheduleLive).catch(() => { });
    render();
}
function syncPulse() {
    const want = SET.pulse ? new Set(MD.syms) : new Set();
    for (const [s, un] of pulseUnsub) if (!want.has(s)) { un(); pulseUnsub.delete(s); }
    for (const s of want) if (!pulseUnsub.has(s)) pulseUnsub.set(s, MD.subscribe(s, onLiveTick));
}
function setDigWin(w) {
    w = clamp(Math.round(num(w, 500)), 20, 20000); APP.dig.win = w;
    if (APP.dig.src === "live") MD.load(APP.focus, Math.max(w, 300)).then(() => { const b = $("digBody"); if (b) { b.innerHTML = digBody(); AFTER.digits(); } }).catch(e => toast(errText(e), 3000, "bad"));
    render();
}

/* ================================================================
   EVENTS
================================================================ */
const ACT = {
    go: el => go(el.dataset.v),
    focus: el => setFocus(el.dataset.sym),
    profile: el => openProfile(el.dataset.sym),
    fav: el => { const s = el.dataset.sym; APP.favs.has(s) ? APP.favs.delete(s) : APP.favs.add(s); ls.set("cat-favs", [...APP.favs]); if (!$("modal").hidden) openProfile(s); render(); },
    scan: () => scanMarkets(),
    scanStatus: el => { APP.scan.status = el.dataset.v; render(); },
    scanFav: () => { APP.scan.fav = !APP.scan.fav; render(); },
    scanSort: el => { const S = APP.scan, k = el.dataset.v; S.dir = S.sort === k ? -S.dir : -1; S.sort = k; render(); },
    digWin: el => setDigWin(el.dataset.v),
    digPat: () => { APP.dig.pat = ($("digPatIn")?.value || "").replace(/[^0-9]/g, "").slice(0, 6); const b = $("digBody"); if (b) { b.innerHTML = digBody(); AFTER.digits(); } },
    report: () => openReport(),
    dlMd: () => download(`CAT-report-${Date.now()}.md`, APP.reportMd || ""),
    dlJson: () => download(`CAT-research-${Date.now()}.json`, JSON.stringify({ plan: APP.plan ? { ...APP.plan, R: E.slim(APP.plan.R), closest: E.slim(APP.plan.closest), cats: undefined } : null, arena: compactArena(APP.arena), analysis: APP.best?.analysis || null, mart: APP.mart || null }, null, 2), "application/json"),
    printRep: () => { const w = window.open("", "_blank"); if (!w) return; w.document.write(`<html><head><title>CAT report</title><style>body{font:14px/1.5 system-ui;margin:32px;max-width:900px}.mdrow{display:grid;grid-auto-flow:column;grid-auto-columns:1fr;gap:6px;border-bottom:1px solid #ddd;padding:3px 0}</style></head><body>${mdToHtml(APP.reportMd || "")}</body></html>`); w.document.close(); w.print(); },
    arena: () => runArena(),
    arenaSort: el => { APP.arenaSort = el.dataset.v; render(); },
    arenaRow: el => openArenaDetail(arenaR(Number(el.dataset.i))),
    arenaCat: el => openArenaDetail(APP.arena?.cats?.[el.dataset.k]),
    dBaseline: () => { const R = APP.detail; closeModal(); if (R) { go("arena"); runBaseline(R, APP.arena?.sym || APP.focus); } },
    dMart: () => { const R = APP.detail; closeModal(); if (R) runMart({ key: "detail", label: R.s.id, s: R.s, sym: APP.arena?.sym || APP.focus }); },
    dLab: () => { const R = APP.detail; closeModal(); if (R) loadIntoLab(R.s, APP.arena?.sym || APP.focus); },
    dSave: () => { const R = APP.detail; if (R) saveStrategy(R, APP.arena?.sym || APP.focus); },
    dPlan: () => { const R = APP.detail; closeModal(); if (R) { APP.plan = planFromR(R, APP.arena?.sym || APP.focus); go("plan"); } },
    pDig: el => { closeModal(); setFocus(el.dataset.sym); go("digits"); },
    pArena: el => { closeModal(); runArena({ market: el.dataset.sym }); },
    pPlan: el => { closeModal(); APP.planF.market = el.dataset.sym; saveForms(); runPlan({ market: el.dataset.sym }); },
    mart: () => runMart(),
    plan: () => runPlan(),
    paper: () => startPaper(),
    live: () => openLiveConfirm(),
    planSave: () => { if (APP.plan?.R) saveStrategy(APP.plan.R, APP.plan.market); },
    planMart: () => { const P = APP.plan; if (P?.R) runMart({ key: "plan", label: P.R.s.id, s: P.R.s, sym: P.market }); },
    labAdd: () => { const f = $("labAddF")?.value || "dist"; APP.lab.conds.push(JSON.parse(JSON.stringify(DEFCOND[f]))); saveForms(); render(); },
    labDel: el => { APP.lab.conds.splice(Number(el.dataset.i), 1); saveForms(); render(); },
    labAnalyze: () => labAnalyze(),
    labSim: () => labSimulate(),
    labCompare: () => { const F = APP.lab; runArena({ market: F.market, contract: F.contract, barrier: E.CONTRACTS[F.contract].barriers[0] === null ? "" : F.barrier, window: F.window, depth: "full" }); },
    labOpt: () => labOptimize(),
    labBest: () => { const F = APP.lab; runPlan({ market: F.market, contractType: F.contract, barrier: E.CONTRACTS[F.contract].barriers[0] === null ? null : Number(F.barrier), analysisTicks: Number(F.window) }); },
    labSaveDraft: () => { const s = labStrat(); const R = APP.sim?.R && APP.sim.R.s.id === s.id && JSON.stringify(APP.sim.R.s.conds) === JSON.stringify(s.conds) ? APP.sim.R : { s }; saveStrategy(R, APP.lab.market, R.m ? undefined : "DRAFT"); render(); },
    labSave: () => { if (APP.sim?.R) { saveStrategy(APP.sim.R, APP.sim.sym); render(); } },
    labMart: () => { if (APP.sim?.R) runMart({ key: "lab", label: APP.sim.R.s.id, s: APP.sim.R.s, sym: APP.sim.sym }); },
    labPlan: () => { if (APP.sim?.R) { APP.plan = planFromR(APP.sim.R, APP.sim.sym); go("plan"); } },
    libLoad: el => { const L = APP.lib.find(x => x.uid === el.dataset.u); if (L) loadIntoLab(L.s, L.market); },
    libDel: el => { APP.lib = APP.lib.filter(x => x.uid !== el.dataset.u); ls.set("cat-lib", APP.lib); render(); },
    sesPause: () => EXEC.pause("paused by user"),
    sesResume: () => EXEC.resume(),
    sesStop: () => { if (EXEC.S?.mode === "LIVE" || confirm("Stop this session?")) EXEC.stop("stopped by user"); },
    sesClear: () => { EXEC.S = null; ls.del("cat-session"); render(); },
    histOpen: el => openHist(APP.hist.find(h => h.id === el.dataset.id)),
    histDel: el => { APP.hist = APP.hist.filter(h => h.id !== el.dataset.id); saveHist(); render(); },
    histExport: () => download(`CAT-history-${Date.now()}.json`, JSON.stringify(APP.hist, null, 2), "application/json"),
    histClear: () => { if (confirm("Delete the whole history?")) { APP.hist = []; saveHist(); render(); } },
    selftest: () => { toast("Running self-tests…", 1500); setTimeout(runSelfTests, 30); },
    signIn: () => showLogin(),
    signOut: () => logout(),
    calibrate: () => PAY.calibrate(APP.focus),
    saveConn: () => { const a = $("setApp")?.value.trim(), p = $("setProxy")?.value.trim(); if (!CFG.APP_ID) { a ? ls.set("cat-appid", a) : ls.del("cat-appid"); } p ? ls.set("cat-proxy", p) : ls.del("cat-proxy"); toast("Connection settings saved.", 1800, "ok"); render(); },
    resetSet: () => { if (!confirm("Reset all settings to defaults?")) return; Object.assign(SET, SETD); saveSet(); applyTheme(); render(); },
    wipe: () => { if (!confirm("Delete ALL local CAT data (settings, history, library, session, sign-in)?")) return; Object.keys(localStorage).filter(k => k.startsWith("cat-")).forEach(k => localStorage.removeItem(k)); location.reload(); }
};
function loadIntoLab(s, sym) {
    Object.assign(APP.lab, { market: sym || APP.lab.market, contract: s.contract, barrier: s.barrier ?? APP.lab.barrier, conds: JSON.parse(JSON.stringify(s.conds.filter(c => c.f !== "always"))) });
    saveForms(); APP.sim = null; APP.opt = null; go("lab"); toast(`Loaded ${s.id} into the Strategy Lab`, 2000, "ok");
}
function openHist(h) {
    if (!h) return; const d = h.data;
    if (h.kind === "plan") { APP.plan = d.plan; APP.arena = d.arena; APP.best = { analysis: d.analysis, brief: d.brief, sym: d.sym, window: d.window, arena: d.arena, mart: {} }; return go("plan"); }
    if (h.kind === "arena") { APP.arena = d; return go("arena"); }
    if (h.kind === "scan") { APP.scan.rows = d.rows; APP.scan.at = d.at; APP.scan.contract = d.contract; return go("scanner"); }
    if (h.kind === "mart") { APP.mart = d; return go("mart"); }
    if (h.kind === "test") { APP.sim = { R: d.R, sym: d.sym }; return go("lab"); }
    if (h.kind === "session") {
        return openModal(esc(h.title), `<p>${esc(h.summary)}</p><div class="kpis">${kpi("Trades", d.n)}${kpi("Wins / losses", `${d.wins} / ${d.losses}`)}${kpi("P/L", money(d.pl), "", evCls(d.pl))}${kpi("Max drawdown", money(d.maxDD))}${kpi("Opportunities", d.opp)}${kpi("Rejected", d.rej)}</div>
          <div class="tbl tall"><table class="mini"><thead><tr><th>time</th><th>entry</th><th>exit</th><th>stake</th><th>result</th><th>P/L</th><th>reason</th></tr></thead><tbody>${(d.trades || []).slice().reverse().map(t => `<tr><td>${hms(t.t)}</td><td>${dg(t.ed)}</td><td>${t.xd == null ? "?" : dg(t.xd)}</td><td>${money(t.stake)}</td><td class="${t.win ? "up" : "dn"}">${t.win ? "WIN" : "LOSS"}</td><td>${money(t.pnl)}</td><td class="sm">${esc(t.why)}</td></tr>`).join("")}</tbody></table></div>`);
    }
}
function onField(el) {
    const [form, key] = el.dataset.f.split(".");
    let v = el.type === "checkbox" ? el.checked : el.value;
    if (el.type === "number") { v = num(v, NaN); if (!Number.isFinite(v)) return; if (el.min !== "") v = Math.max(Number(el.min), v); if (el.max !== "") v = Math.min(Number(el.max), v); }
    if (form === "set") {
        if (typeof SETD[key] === "number" && typeof v !== "number") v = num(v, SETD[key]);
        SET[key] = v; saveSet();
        if (["theme", "accent", "density"].includes(key)) applyTheme();
        if (key === "pulse") syncPulse();
        if (key === "refreshMin") scheduleScan();
        if (["margin", "duration", "experimental"].includes(key)) render();
        return;
    }
    if (form === "dig") {
        if (key === "market") return setFocus(v);
        if (key === "custom") return setDigWin(v);
        APP.dig[key] = v; return render();
    }
    if (form === "scan") { APP.scan[key] = key === "ticks" ? Number(v) : v; if (key === "filter") { const t = $("scanTable"); if (t) t.innerHTML = scanTable(); return; } return render(); }
    const F = { lab: APP.lab, arena: APP.arenaF, mart: APP.martF, plan: APP.planF }[form]; if (!F) return;
    F[key] = v;
    if (key === "contract") { const C = E.CONTRACTS[v]; if (C && C.barriers[0] !== null && !C.barriers.includes(Number(F.barrier))) F.barrier = form === "lab" ? C.barriers[Math.min(1, C.barriers.length - 1)] : ""; if (C && C.barriers[0] === null) F.barrier = ""; }
    if (key === "barrier" && v !== "") F.barrier = Number(v);
    saveForms();
    if (["contract", "barrier", "market", "martMode"].includes(key) || el.tagName === "SELECT" || el.type === "checkbox") render();
}
function onCond(el) {
    const [i, key, sub] = el.dataset.c.split("."), c = APP.lab.conds[Number(i)]; if (!c) return;
    if (key === "f") APP.lab.conds[Number(i)] = JSON.parse(JSON.stringify(DEFCOND[el.value]));
    else if (key === "in") { const k = Number(sub); c.in = c.in || []; if (el.checked) { if (!c.in.includes(k)) c.in.push(k); } else c.in = c.in.filter(x => x !== k); c.in.sort((a, b) => a - b); }
    else if (key === "t") c.t = num(el.value, c.t);
    else if (key === "w") c.w = Number(el.value);
    else c[key] = el.value;
    saveForms(); render();
}
function applyTheme() { const h = document.documentElement; h.dataset.theme = SET.theme; h.dataset.accent = SET.accent; h.dataset.density = SET.density; }
function wire() {
    const on = (id, fn, ev = "click") => $(id)?.addEventListener(ev, fn);
    $("nav").innerHTML = NAV.map(([v, i, l]) => `<button data-view="${v}" title="${l}"><i>${i}</i><span>${l}</span></button>`).join("");
    $("nav").addEventListener("click", ev => { const b = ev.target.closest("[data-view]"); if (b) go(b.dataset.view); });
    on("navToggle", () => document.body.classList.toggle("navopen"));
    on("cmdForm", ev => { ev.preventDefault(); const v = $("cmdIn").value; runCommand(v); }, "submit");
    let pt = 0; on("cmdIn", () => { clearTimeout(pt); pt = setTimeout(() => { const v = $("cmdIn").value.trim(); cmdPreview(v ? E.parse(v) : null); }, 120); }, "input");
    const delegate = root => {
        root.addEventListener("click", ev => {
            const c = ev.target.closest("[data-cmd]"); if (c) { $("cmdIn").value = c.dataset.cmd; cmdPreview(E.parse(c.dataset.cmd)); closeModal(); runCommand(c.dataset.cmd); return; }
            const a = ev.target.closest("[data-act]"); if (!a) return;
            if (a.dataset.act === "fav") ev.stopPropagation();
            const f = ACT[a.dataset.act]; if (f) { if (a.closest("tr[data-act]") && a !== a.closest("tr[data-act]")) ev.stopPropagation(); f(a, ev); }
        });
        root.addEventListener("dblclick", ev => { const p = ev.target.closest(".pt[data-sym]"); if (p) openProfile(p.dataset.sym); });
        root.addEventListener("change", ev => {
            const e = ev.target;
            if (e.dataset.f) onField(e);
            else if (e.dataset.c) onCond(e);
            else if (e.dataset.lib) { const L = APP.lib.find(x => x.uid === e.dataset.lib); if (L) { L.status = e.value; ls.set("cat-lib", APP.lib); log(`${L.key} v${L.version} → ${L.status}`); } }
        });
        root.addEventListener("input", ev => { const e = ev.target; if (e.dataset.f === "scan.filter") onField(e); });
        root.addEventListener("keydown", ev => { if (ev.key === "Enter" && ev.target.id === "digPatIn") ACT.digPat(); if (ev.key === "Enter" && ev.target.dataset.f === "dig.custom") onField(ev.target); });
    };
    delegate($("main")); delegate($("modal"));
    // login card (same ids as Manual Pro)
    on("liGo", oauthLogin); on("liDemo", () => { hideLogin(); toast("Exploring with the DEMO feed — sign in any time for real data.", 3000); });
    on("liClose", hideLogin);
    on("liCopy", () => { try { navigator.clipboard.writeText(redirectUri()); loginMsg("Redirect URL copied.", true); } catch { loginMsg("Copy failed — select the URL manually."); } });
    on("loginBtn", () => showLogin()); on("logoutBtn", logout);
    on("acctSel", () => switchAccount($("acctSel").value), "change");
    on("lmCancel", () => { $("liveModal").hidden = true; log("LIVE start cancelled by user."); });
    on("mdClose", closeModal);
    $("modal").addEventListener("click", ev => { if (ev.target.id === "modal") closeModal(); });
    on("logToggle", () => { const d = $("logDrawer"); d.hidden = !d.hidden; $("logDot").className = "logdot"; if (!d.hidden) $("logBox").scrollTop = 1e9; });
    on("logClose", () => { $("logDrawer").hidden = true; });
    on("logClear", () => { $("logBox").innerHTML = ""; });
    on("logExport", () => download(`CAT-log-${Date.now()}.txt`, $("logBox").innerText));
    on("brand", () => go("overview"));
    document.addEventListener("keydown", ev => {
        if (ev.key === "Escape") { if (!$("modal").hidden) closeModal(); else if (!$("liveModal").hidden) { $("liveModal").hidden = true; } else if (!$("logDrawer").hidden) $("logDrawer").hidden = true; else document.body.classList.remove("navopen"); return; }
        if (/^(INPUT|SELECT|TEXTAREA)$/.test(ev.target.tagName) || ev.ctrlKey || ev.metaKey || ev.altKey) return;
        if (ev.key === "/") { ev.preventDefault(); $("cmdIn").focus(); }
    });
    document.addEventListener("pointerdown", () => { try { AC = AC || new (window.AudioContext || window.webkitAudioContext)(); AC.resume?.(); } catch { } }, { once: true });
    window.addEventListener("resize", () => { clearTimeout(window.__rz); window.__rz = setTimeout(() => AFTER[APP.view]?.(), 120); });
    window.addEventListener("offline", () => log("Network offline.", "warn"));
    window.addEventListener("online", () => { log("Network back online."); if (authValid() && !TRADE.on && !TRADE.opening) { clearTimeout(TRADE.rt); TRADE.rt = 0; TRADE.attempt = 0; TRADE.open(); } });
    window.addEventListener("unhandledrejection", e => { const m = e.reason?.message || String(e.reason); if (!/closed|timed out|Disconnected|unavailable/i.test(m)) log(`Unhandled error → ${m}`, "error"); });
    document.addEventListener("visibilitychange", () => { if (!document.hidden) { DEMO.pump(); scheduleLive(); } });
}

/* ================================================================
   BOOT
================================================================ */
async function boot() {
    applyTheme(); wire(); JOBS.init();
    $("ver").textContent = `v${VERSION}`;
    if (!VIEWS[APP.view]) APP.view = "overview";
    setInterval(() => DEMO.pump(), 250);
    setInterval(() => MD.health(), 2000);
    setInterval(() => { EXEC.timer(); if (TRADE.state === "wait") topUI(); }, 1000);
    log("CAT Digit Intelligence Lab ready. ANALYSIS mode — nothing can trade until you build a plan and choose PAPER or LIVE.");
    log("Tip: press / to focus the command bar.");
    await oauthCallback();
    setSource();
    EXEC.restore();
    setFocus(APP.focus);
    syncPulse(); scheduleScan();
    render();
    if (!authValid() && !ls.get("cat-seen-login", false)) { ls.set("cat-seen-login", true); showLogin("Sign in to analyse real Deriv data — or continue with the DEMO feed."); }
}
boot();
