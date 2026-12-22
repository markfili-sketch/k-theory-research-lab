/-
K-Theory Research Lab — THM-008 (commutative local rings) and THM-009 (PIDs) in Lean.

Generic step: if `R` is commutative and nontrivial and every f.g. projective module is
free, then `V(R) ≃+ ℕ` by rank (commutative rings have the strong rank condition), hence
`K₀(R) ≃+ ℤ`, `[R] ↦ 1` (`K0.equivIntOfFree`).

* THM-008: over a commutative local ring, f.g. projective ⇒ free
  (Mathlib: `Module.free_of_flat_of_isLocalRing`, projective ⇒ flat).
* THM-009: over a PID, f.g. projective ⇒ flat ⇒ torsion-free ⇒ free
  (Mathlib: `Module.free_of_finite_type_torsion_free'`).

The noncommutative case of THM-008 (proved on paper) is not formalized.
-/
import KTheoryLab.K0
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.FreeModule.PID

universe u

namespace KTheoryLab

open Module (finrank)

section Generic

variable (R : Type u) [CommRing R] [Nontrivial R] [∀ P : FGProj R, Module.Free R P.carrier]

/-- The rank map `V(R) → ℕ` when every f.g. projective is free. -/
noncomputable def V.rankOfFree : V R →+ ℕ where
  toFun := Quotient.lift (fun P : FGProj R => finrank R P.carrier) (fun _ _ ⟨e⟩ => e.finrank_eq)
  map_zero' := Module.finrank_zero_of_subsingleton
  map_add' := by
    rintro ⟨P⟩ ⟨Q⟩
    exact Module.finrank_prod

theorem V.rankOfFree_bijective : Function.Bijective (V.rankOfFree R) := by
  constructor
  · rintro ⟨P⟩ ⟨Q⟩ h
    exact Quotient.sound (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq h)
  · intro n
    refine ⟨V.mk ⟨Fin n → R, inferInstance, inferInstance, inferInstance, inferInstance⟩, ?_⟩
    show finrank R (Fin n → R) = n
    exact Module.finrank_fin_fun R

/-- `K₀(R) ≃+ ℤ` by rank, when every f.g. projective is free. -/
noncomputable def K0.equivIntOfFree : K0 R ≃+ ℤ :=
  grothendieckEquivIntOfEquivNat
    (AddEquiv.ofBijective (V.rankOfFree R) (V.rankOfFree_bijective R))

theorem K0.equivIntOfFree_cls (P : FGProj R) :
    K0.equivIntOfFree R (K0.cls P) = (finrank R P.carrier : ℤ) :=
  grothendieckEquivIntOfEquivNat_of _ _

theorem K0.equivIntOfFree_regular : K0.equivIntOfFree R (K0.cls (FGProj.regular R)) = 1 := by
  rw [K0.equivIntOfFree_cls]
  exact_mod_cast Module.finrank_self R

end Generic

section Local

variable (R : Type u) [CommRing R] [IsLocalRing R]

instance FGProj.free_of_local (P : FGProj R) : Module.Free R P.carrier :=
  Module.free_of_flat_of_isLocalRing

/-- **THM-008 (commutative local rings).** `K₀(R) ≃+ ℤ` by rank. -/
noncomputable def K0.equivIntLocal : K0 R ≃+ ℤ := K0.equivIntOfFree R

theorem K0.equivIntLocal_cls (P : FGProj R) :
    K0.equivIntLocal R (K0.cls P) = (finrank R P.carrier : ℤ) :=
  K0.equivIntOfFree_cls R P

theorem K0.equivIntLocal_regular : K0.equivIntLocal R (K0.cls (FGProj.regular R)) = 1 :=
  K0.equivIntOfFree_regular R

end Local

section PID

variable (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

instance FGProj.free_of_pid (P : FGProj R) : Module.Free R P.carrier :=
  Module.free_of_finite_type_torsion_free'

/-- **THM-009 (PIDs).** `K₀(R) ≃+ ℤ` by rank; e.g. `R = ℤ` (THM-002). -/
noncomputable def K0.equivIntPID : K0 R ≃+ ℤ := K0.equivIntOfFree R

theorem K0.equivIntPID_cls (P : FGProj R) :
    K0.equivIntPID R (K0.cls P) = (finrank R P.carrier : ℤ) :=
  K0.equivIntOfFree_cls R P

theorem K0.equivIntPID_regular : K0.equivIntPID R (K0.cls (FGProj.regular R)) = 1 :=
  K0.equivIntOfFree_regular R

/-- **THM-002.** `K₀(ℤ) ≃+ ℤ`, `[ℤ] ↦ 1`. -/
theorem K0.equivInt_Z_regular : K0.equivIntPID ℤ (K0.cls (FGProj.regular ℤ)) = 1 :=
  K0.equivIntPID_regular ℤ

end PID

end KTheoryLab
