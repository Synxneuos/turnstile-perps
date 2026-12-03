# Contributing to Turnstile

Thanks for looking. Turnstile is small on purpose: a proven accounting kernel, a thin Solana program around it, and tests on the compiled binary. Contributions that keep that shape are very welcome.

## Setup

- Lean via [elan](https://github.com/leanprover/elan). The toolchain is pinned in `lean-toolchain`; `lake build` fetches the pinned lean-svm.
- Rust (the version in `litesvm-test/rust-toolchain`) for the LiteSVM tests.
- Node 22 for `client/` and `web/`.

```bash
./scripts/verify.sh        # proofs, axiom audit, certified build, LiteSVM
```

## Where things live

| Change | File | Rule |
|---|---|---|
| Accounting logic | `Kernel/Model.lean` | Every change needs its theorem updated in `Kernel/Proofs.lean`. No `sorry`, no new axioms. |
| Proofs | `Kernel/Proofs.lean` | Add new main theorems to `Check.lean` so CI prints their axioms. |
| Solana glue (accounts, Pyth, lamports) | `Kernel/Program.lean` | Not proven: add a scenario to `litesvm-test/src/main.rs` for every new check or path. |
| Client / site | `client/`, `web/` | Rebuild the site with `node web/build.mjs client/deployed.json` and copy `web/dist/index.html` to `docs/index.html`. |

Changing `Kernel/` changes the binary, so its sha256 will no longer match the devnet deployment. That is fine in a PR: say so, and the maintainer redeploys and updates `client/deployed.json`.

## Pull requests

- One topic per PR. Say what is proven, what is tested, and what is trusted.
- CI must be green: proofs, axiom audit, certified build, LiteSVM.

## Found a bug or broke an invariant?

Use the [Break-It report](https://github.com/Synxneuos/turnstile-perps/issues/new?template=break-it.yml). Devnet only; include the transaction signatures and a reproduction.
