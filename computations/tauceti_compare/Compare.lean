/-
Comparison with Tau Ceti (https://github.com/TauCetiProject/TauCeti, commit 5b28ce2a5).

This file is not part of our library: it is compiled inside a clone of Tau Ceti, whose Lean and
Mathlib versions differ from ours (see README.md in this folder). It derives THM-031 and THM-035
from theorems of Tau Ceti, and lists the statements that correspond to THM-036 and to
"a regular local ring is a domain".
-/
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DeterminantK1
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal.Determinant
import TauCeti.NumberTheory.NumberField.MennickeSymbol.Exponent
import TauCeti.RingTheory.RegularLocalRing.Basic

open TauCeti

namespace Compare

variable {R S : Type*} [CommRing R] [CommRing S]

/-- THM-031, middle and left part: for a surjection `f` with kernel in the Jacobson radical, the
classes of `K₁(R)` that die in `K₁(S)` are those of the units `u` with `u - 1 ∈ ker f`. -/
theorem map_eq_one_iff {f : R →+* S} (hf : Function.Surjective f)
    (hI : (TwoSidedIdeal.ker f).asIdeal ≤ Ring.jacobson R) (x : AlgebraicK1 R) :
    AlgebraicK1.map f x = 1 ↔
      ∃ u ∈ (TwoSidedIdeal.ker f).asIdeal.principalUnitGroup, AlgebraicK1.ofUnits R u = x := by
  rw [idealAlgebraicK1.mulExact_toAlgebraicK1_map hf x]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨u, rfl⟩ := idealAlgebraicK1.ofUnits_surjective_of_le_jacobson hI y
    exact ⟨u, u.2, (idealAlgebraicK1.toAlgebraicK1_ofUnits u).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨idealAlgebraicK1.ofUnits _ ⟨u, hu⟩, idealAlgebraicK1.toAlgebraicK1_ofUnits ⟨u, hu⟩⟩

/-- THM-035, injectivity: `SK₁(R) → SK₁(S)` is injective for such an `f`. -/
theorem eq_one_of_mem_specialAlgebraicK1 {f : R →+* S} (hf : Function.Surjective f)
    (hI : (TwoSidedIdeal.ker f).asIdeal ≤ Ring.jacobson R) {x : AlgebraicK1 R}
    (hx : x ∈ specialAlgebraicK1 R) (h : AlgebraicK1.map f x = 1) : x = 1 := by
  obtain ⟨u, -, rfl⟩ := (map_eq_one_iff hf hI x).1 h
  rw [mem_specialAlgebraicK1_iff, AlgebraicK1.det_ofUnits] at hx
  rw [hx, map_one]

/-- THM-036, first part. -/
example (A : Type*) [EuclideanDomain A] : specialAlgebraicK1 A = ⊥ :=
  specialAlgebraicK1_eq_bot_of_euclideanDomain A

/-- Used in `KTheoryLab/Regular.lean`: a regular local ring is a domain. -/
example [IsRegularLocalRing R] : IsDomain R := inferInstance

end Compare

#print axioms Compare.map_eq_one_iff
#print axioms Compare.eq_one_of_mem_specialAlgebraicK1
#print axioms TauCeti.specialAlgebraicK1_eq_bot_of_euclideanDomain
#print axioms TauCeti.specialIdealAlgebraicK1_eq_bot_of_le_jacobson
#print axioms NumberField.specialIdealAlgebraicK1_pow_torsionOrder_eq_one
#print axioms TauCeti.IsRegularLocalRing.isDomain
#check @NumberField.specialIdealAlgebraicK1_pow_torsionOrder_eq_one
