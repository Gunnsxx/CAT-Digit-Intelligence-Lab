# CAT Digit Intelligence Lab — v1.0

Three files: `index.html`, `styles.css`, `app.js`. No build step and no dependencies.

## Setup
1. Put the three files in one folder and serve it over http(s). OAuth cannot run from `file://`.
   - Locally you can use `npx serve .` or `python3 -m http.server 8080`.
2. Register that exact URL as the redirect URL of your Deriv app.
3. Edit the `CFG` block at the top of the app layer in `app.js`. It is the same block as Manual Pro:
   ```js
   APP_ID: "",        // your Deriv App ID (or type it on the login card)
   REDIRECT_URI: "",  // "" = this page's URL
   TOKEN_PROXY: "",   // your proxy.js URL (or set it under Advanced on the login card)
   PUBLIC_WS: ""      // optional unauthenticated market-data socket; leave "" to use the authenticated socket
   ```
4. Open the page. When you are signed out, the lab runs on a **DEMO feed** of synthetic ticks at each instrument's real precision. Sign in to analyse real Deriv ticks, load live payouts and unlock LIVE.

## Connection route (identical to Psychic Winner Manual Pro)
1. OAuth 2.0 Authorization Code + PKCE at `auth.deriv.com/oauth2/auth`.
2. The code exchange is a form-encoded POST: `grant_type`, `client_id`, `code`, `redirect_uri`, `code_verifier`. It goes to `TOKEN_PROXY`, or the proxy saved on the login card, or `TOKEN_URL` directly.
3. `GET {REST}/trading/v1/options/accounts` with `Authorization: Bearer <token>`.
4. `POST {REST}/trading/v1/options/accounts/{id}/otp`, which returns `data.url`.
5. A WebSocket opens on `data.url`. The OTP is single-use, so a fresh one is fetched on every reconnect.

The message types match Manual Pro: `ping`, `balance`, `ticks_history`, `ticks`, `forget`, `proposal` (with `underlying_symbol`), `buy`, `proposal_open_contract` and `active_symbols`.

Storage keys use the `cat-` prefix, so CAT's sign-in, settings and history are kept apart from Manual Pro's `pw3-` keys, even on the same domain.

## Reconnects and session continuation
- **Reconnect:** heartbeat every 8 s; a socket that stays silent for 20 s is dropped. Reconnects use exponential backoff with jitter, capped at 30 s, and always fetch a new OTP.
- **Data repair:** after a reconnect, every market stream is resubscribed and the tick gap is backfilled from history. Duplicate or out-of-order ticks are ignored.
- **Paused sessions:** a dropped connection or stale data pauses the running session. It resumes on its own if fresh data returns within the grace period (60 s by default); otherwise it stops.
- **Open live contracts:** these are re-monitored with `proposal_open_contract` so they settle correctly.
- **Page reload:** sessions are saved. A paper session can auto-resume. A live session always waits for you to confirm again.
- **Unconfirmed buy:** if a buy times out without confirmation, the session pauses so it can never double-trade.

## Architecture (`app.js`)
**Engine layer: `CatEngine()`.** Pure functions with no DOM. Heavy jobs run in a Web Worker built from the same function. It contains:
- Contract registry. DIGITODD and DIGITEVEN are already registered behind a setting.
- Digit extraction based on the instrument's real precision.
- Distribution, sequence, transition, gap and streak statistics, and the regime classifier.
- Strategy factory, event-driven simulator, metrics, walk-forward folds, robustness tests and the composite score.
- False-discovery control, the arena, the Martingale lab with Monte Carlo, the random baseline, the bankroll engine, the natural-language parser, plain-language explanations and test fixtures.

**App layer:**
- `Link` (the persistent socket)
- `MD` (one shared stream per market for any number of consumers)
- `DEMO` feed
- `LIM` (rate limiter)
- `PAY` (payouts)
- `JOBS` (the worker)
- `EXEC` (paper/live engine with the 10-step decision pipeline)
- views and command routing

**Data flow:** market data → tick store → features (at tick N only ticks 0…N are used) → strategy factory → simulation → out-of-sample validation → robustness and multiple-testing control → risk and Martingale → ranking → plan → paper/live execution.

## What "proven" means
A strategy is only called tradable (MODERATE or STRONG) when all of these hold:
- positive EV in training **and** out-of-sample
- an out-of-sample win rate significantly above **break-even**, after a Benjamini–Hochberg correction for every strategy tested and every market scanned together
- at least 10 expected out-of-sample wins and 10 expected losses
- a positive validation segment
- robustness to nearby thresholds
- positive results in at least half of the walk-forward folds

Anything weaker is shown as PRELIMINARY (paper only) or REJECTED.

On random data, the engine produced 0 proven strategies in 600 single-market runs. It still finds planted edges, such as a biased digit or repeating sequences.

## Testing
- **In the browser:** Settings → **Run self-tests**. These cover precise digit extraction, no look-ahead, detection of planted structure, no false discoveries on random data, Martingale maths and the language parser.
- **Fixtures:** the Digit Lab's Source menu includes deterministic test streams: uniform, biased, repeating, alternating, trend, consolidation, high and low volatility, and random.

## Assumptions to check
- **Settlement:** a signal on tick N settles on tick N + 2 (entry spot = the next tick, exit after a 1-tick duration). You can change this offset in Settings.
- **Payouts:** until live proposals load, payouts are **estimates** with a 4% margin, and they are labelled as estimates everywhere. A real proposal is always fetched before any paper or live entry.
- **LIVE safeguards:** LIVE never starts from a command alone. It needs a proven plan, a signed-in account, a full risk summary and an explicit confirmation. On a real account you must also type `LIVE`.
