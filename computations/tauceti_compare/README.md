# Comparison with Tau Ceti

`Compare.lean` is compiled **inside a clone of Tau Ceti**, not in our library: the two projects use different Lean and Mathlib versions (ours: Lean 4.37.1, Mathlib v4.37.1; Tau Ceti: Lean 4.38.0-rc2 and a later Mathlib commit), so neither can import the other. It is not run in CI, because building Tau Ceti and its Mathlib from source takes more than an hour on four cores.

```
git clone https://github.com/TauCetiProject/TauCeti && cd TauCeti && git checkout 5b28ce2a5
lake exe cache get      # if the Mathlib cache is reachable; otherwise Mathlib is built from source
lake build TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DeterminantK1 \
  TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal.Determinant \
  TauCeti.NumberTheory.NumberField.MennickeSymbol.Exponent TauCeti.RingTheory.RegularLocalRing.Basic
lake env lean PATH/TO/computations/tauceti_compare/Compare.lean
```

The outcome and what it means for this repository are in `reports/tauceti-comparison-2026-12-28.md`.
