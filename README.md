# Turnstile ⊢ solvent

**A Solana perps program written in Lean 4, compiled by [lean-svm](https://github.com/aeyakovenko/lean-svm). The bytes on devnet are this repo's certified build.**

[![verify](https://github.com/Synxneuos/turnstile-perps/actions/workflows/verify.yml/badge.svg)](https://github.com/Synxneuos/turnstile-perps/actions/workflows/verify.yml)
[![license](https://img.shields.io/badge/license-Apache--2.0-blue)](LICENSE)
[![devnet](https://img.shields.io/badge/devnet-live-14F195)](https://explorer.solana.com/address/9DqvNmvP2wTqmagrk9ZmY83HX9QsLqQuXjejo6WcMDGz?cluster=devnet)
![theorems](https://img.shields.io/badge/theorems-26-9945FF) ![sorry](https://img.shields.io/badge/sorry-0-0F7B5F)

**Live app:** https://synxneuos.github.io/turnstile-perps/ · **Break it:** [open a Break-It report](https://github.com/Synxneuos/turnstile-perps/issues/new?template=break-it.yml)

![proof card](proof/proof-card.png)

## Check it yourself (3 commands)

```bash
lake build && lake env lean Check.lean          # checks all 26 theorems; prints the axioms of the main ones
(cd .lake/packages/lean-svm && lake build lean-svm) && \
  lake env .lake/packages/lean-svm/.lake/build/bin/lean-svm build Kernel.Program Kernel.Program.entrypoint -o me.so --certify
sha256sum me.so && solana -u devnet program dump 9DqvNmvP2wTqmagrk9ZmY83HX9QsLqQuXjejo6WcMDGz chain.so && sha256sum chain.so
```

Needs elan and the Solana CLI (with any keypair configured). Both hashes print `de3f34da6aea023d56383867a3f33a12239f9d380d9c30802646cc10ffa091cc`. CI re-checks all of this on every push.

**Status: experimental, unaudited, Solana devnet only. Do not use with real funds.**

`⊢`, the turnstile, is logic's sign for "this is proven". Turnstile is a Solana perpetuals program written in **Lean 4** and compiled to sBPF by Anatoly Yakovenko's
[`lean-svm`](https://github.com/aeyakovenko/lean-svm). No Rust, no LLVM, zero heap.
Every state change goes through a small accounting kernel whose safety is proven in Lean —
and those proofs are about **the same definitions the deployed program runs**.

| | |
|---|---|
| Program (devnet) | `9DqvNmvP2wTqmagrk9ZmY83HX9QsLqQuXjejo6WcMDGz` |
| SOL/USD market | `8Sh1z8jfXnukBuzsnF4om74iPWy56Qph9R83rgpXkEvq` (Pyth `7UVimffxr9ow1uXYxsr4LHAcV58mLzhmwaeKvJ1pjLiE`) |
| XAU/USD market | `BDY6usyanbPdEPHH2dzPU5Qm1esWFCpw7TrpJb1ycGaQ` (Pyth `2uPQGpm8X4ZkxMHxrAW1QuhXcse1AHEgPih6Xp9NuEWW`) |
| Admin / upgrade authority | `BorJTwovyyaiUcnEuaYuHD3PoxtBPDLcuUukeC6yogZJ` (devnet funder wallet) |
| Binary | 21,768 B, `lean-svm --certify` (lowering, optimizer, refinement CERTIFIED) |
| sha256 (on-chain = local) | `de3f34da6aea023d56383867a3f33a12239f9d380d9c30802646cc10ffa091cc` |
| Compute | open 811 CU · close 708 · deposit 1,564 · liquidate 1,967 |

## Layout

```
Kernel/Model.lean     the accounting kernel: pure Nat functions, the exact code the program calls
Kernel/Proofs.lean    26 theorems, 0 sorry, axioms = [propext, Classical.choice, Quot.sound]
Kernel/Program.lean   the Solana program: account checks, Pyth reader, lamport moves → kernel
Check.lean            #print axioms for every main theorem
build/                perps_kernel.cert.so (deployed) and perps_kernel.so (default optimizer)
litesvm-test/         end-to-end test of the compiled .so (scenarios + random fuzz)
client/               JS client, devnet setup / smoke test / liquidation keeper
web/                  the site: index.template.html + build.mjs → web/dist/index.html (published from docs/)
proof/                proof-card.png, devnet-trade-infoview.png
scripts/verify.sh     rebuild and re-check everything
```

## The model

- **Isolated markets** (SOL/USD 10x, XAU/USD 20x), native SOL collateral, Pyth price read and
  validated on every risk transaction (owner, Full verification, feed id, exponent, positive, age).
- **House pool `H`** is the counterparty: losses flow into it, gains are paid from it, never more
  than it holds. Each side's open interest is capped at `cap` bps of `H`.
- **Quanto-linear contracts**: notional `q` lamports opened at `entry` changes by `q·Δp/entry`.
  Gains round down, losses round up.
- **Margin**: initial margin to open or withdraw; below maintenance anyone may liquidate.
  The liquidator is paid half the penalty, the pool keeps the rest.

## What is proven (Lean 4, `Kernel/Proofs.lean`)

| Theorem | Meaning |
|---|---|
| `reachable_safe` | Every state reachable by any sequence of accepted operations, with **any** prices, gains, losses, sizes and amounts: the vault holds exactly `Csum + H + F`, `Csum` equals the sum of all position accounts, each side's open interest equals the sum of that side's positions, and the vault equals total paid in minus total paid out. |
| `reachable_position_backed` | No position ever holds more collateral than the vault. |
| `step_good` | Each accepted operation preserves all of the above and moves exactly its token flow. |
| `*_safe` (deposit, withdraw, openPos, closePos, liquidate, houseDeposit, houseWithdraw, takeFees) | Per-operation conservation and bookkeeping, for any arguments. |
| `withdraw_keeps_margin` | What stays after a withdrawal covers the position's losses plus initial margin. |
| `openPos_margin` | An open posts initial margin and stays within the open-interest cap. |
| `settle_payout_le_pool` | A winner is never paid more than the house pool holds. |
| `liquidate_only_unhealthy` | Only a position below maintenance can be liquidated; the liquidator gets at most half the penalty. |
| `pnl_rounds_against_trader` | Gains are never above the exact value, losses never below. |

`lean-svm` lowers `Nat` to 64-bit registers and **traps on overflow**, so a successful on-chain
run computes exactly what the `Nat` definitions say; an overflow aborts the transaction.

## What is tested, not proven

- `litesvm-test`: a scenario run with 18 must-reject cases and full invariant checks at 10 points (gain, loss, liquidation, wrong signer, stale / wrong-feed /
  partial / non-Pyth / changed-exponent / negative oracle, margin, OI cap, admin) and
  **200,000 random transactions** with the invariants checked on the real account bytes after
  every one — on the certified binary.
- `client/scripts/smoke-devnet.mjs`: a real devnet cycle with live Pyth prices.
- The website re-checks the proven invariants against the live chain every 4 seconds.

## What is trusted (read before going further)

- **Glue code** in `Kernel/Program.lean` (account checks, field loads/stores, Pyth layout, lamport
  moves) is not proven. **The compiler**: lean-svm's own proofs and `--certify` cover lowering, its
  optimizer and the shipped ELF; the rest is its trusted base. The Solana runtime.
- **Oracle**: a wrong or stale Pyth price can liquidate people unfairly; it cannot break solvency
  (the kernel is proven for any gain/loss). Devnet feeds update slowly, so max oracle age is
  300 s (SOL) and 3,600 s (XAU) on devnet.
- **No audit.**

## Run it

```bash
# Lean (elan, toolchain pinned in lean-toolchain), Rust 1.97.1, Node 22
./scripts/verify.sh

# devnet (refuses any other cluster)
cd client && npm install
KEYPAIR=../../keys/devnet-funder-BorJTwovyyaiUcnEuaYuHD3PoxtBPDLcuUukeC6yogZJ.json npm run smoke
KEYPAIR=... npm run keeper                     # liquidation keeper

# site
node web/build.mjs client/deployed.json        # → web/dist/index.html (static, one file)
```

## Instructions

| tag | ix | accounts | data |
|---|---|---|---|
| 0 | INIT_MARKET | market(w), admin(s), oracle | im mm fee liq cap maxAge : u32 |
| 1 | INIT_POSITION | pos(w), owner(s), market | – |
| 2 | DEPOSIT | pos(w), owner(s,w), market(w), system | amt u64 |
| 3 | WITHDRAW | pos(w), owner(s,w), market(w), oracle | amt u64 |
| 4 | OPEN | pos(w), owner(s), market(w), oracle | side u8, q u64 |
| 5 | CLOSE | pos(w), owner(s), market(w), oracle | – |
| 6 | LIQUIDATE | pos(w), liquidator(s,w), market(w), oracle | – |
| 7 | HOUSE_DEPOSIT | market(w), admin(s,w), system | amt u64 |
| 8 | HOUSE_WITHDRAW | market(w), admin(s,w) | amt u64 |
| 9 | TAKE_FEES | market(w), admin(s,w) | amt u64 |
| 10 | CRANK | market(w), oracle | – |

Position accounts are created with `createAccountWithSeed(owner, "p" + market[0..30])`, so each
wallet has one deterministic position per market.

## Contributing

Issues labelled **good first issue** are a good start; see [CONTRIBUTING.md](CONTRIBUTING.md). Found a way to break an invariant? Use the [Break-It template](https://github.com/Synxneuos/turnstile-perps/issues/new?template=break-it.yml).

## Relation to other work

A clean-room build on Anatoly Yakovenko's public lean-svm toolchain; not affiliated with
Percolator or Solana Labs. Shares the idea of a small trusted risk kernel with untrusted callers;
deliberately much simpler (isolated markets, one house pool, no order book, no ADL).

License: Apache-2.0. Developer: [@Synxneuos](https://x.com/Synxneuos).
