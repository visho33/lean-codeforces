# Lean

Practice Lean by proving mathematical properties of Codeforces problems.

## Check all proofs

With Lean installed through `elan` and Git available, run from this folder:

```bash
lake exe cache get
lake build
```

The first setup needs internet to download dependencies and precompiled Mathlib.
After setup, `lake build` checks all five proofs imported by `main.lean`.
