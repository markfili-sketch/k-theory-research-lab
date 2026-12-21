/-
K-Theory Research Lab — formal component of THM-001.

Abstract core of THM-001 (`K₀(F) ≅ ℤ`): if a commutative monoid `M` is isomorphic
to `(ℕ, +)`, then its Grothendieck group is isomorphic to `ℤ`, and the isomorphism
sends `of m` to `e m`. For `M = V(F)` and `e = dim` this is Steps 3–6 of the paper
proof. The module-level step `V(F) ≃+ ℕ` is NOT formalized here.
-/
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Cast.Basic

namespace KTheoryLab

open Algebra

variable {M : Type*} [AddCommMonoid M]

/-- The lift of `f` agrees with `f` on the image of `of`. -/
theorem lift_of {G : Type*} [AddCommGroup G] (f : M →+ G) (m : M) :
    GrothendieckAddGroup.lift f (GrothendieckAddGroup.of m) = f m := by
  exact DFunLike.congr_fun (GrothendieckAddGroup.lift.symm_apply_apply f) m

/-- Two homomorphisms out of a Grothendieck group agree if they agree on `of`. -/
theorem hom_ext {G : Type*} [AddCommGroup G] {f g : GrothendieckAddGroup M →+ G}
    (h : ∀ m, f (GrothendieckAddGroup.of m) = g (GrothendieckAddGroup.of m)) : f = g := by
  apply GrothendieckAddGroup.lift.symm.injective
  ext m
  exact h m

/-- The "dimension" map `d : G(M) → ℤ` induced by `e : M ≃+ ℕ`. -/
noncomputable def dimHom (e : M ≃+ ℕ) : GrothendieckAddGroup M →+ ℤ :=
  GrothendieckAddGroup.lift ((Nat.castAddMonoidHom ℤ).comp e.toAddMonoidHom)

/-- The inverse candidate `n ↦ n • [e⁻¹ 1]` (for `V(F)`: `n ↦ n [F]`). -/
def genHom (e : M ≃+ ℕ) : ℤ →+ GrothendieckAddGroup M :=
  zmultiplesHom _ (GrothendieckAddGroup.of (e.symm 1))

theorem dimHom_of (e : M ≃+ ℕ) (m : M) :
    dimHom e (GrothendieckAddGroup.of m) = (e m : ℤ) := by
  rw [dimHom, lift_of]
  rfl

/-- `d ∘ e = id` (Step 5). -/
theorem dimHom_comp_genHom (e : M ≃+ ℕ) : (dimHom e).comp (genHom e) = AddMonoidHom.id ℤ := by
  apply AddMonoidHom.ext_int
  show dimHom e ((1 : ℤ) • GrothendieckAddGroup.of (e.symm 1)) = 1
  rw [one_zsmul, dimHom_of]
  simp

/-- `e ∘ d = id` (Step 6). -/
theorem genHom_comp_dimHom (e : M ≃+ ℕ) :
    (genHom e).comp (dimHom e) = AddMonoidHom.id (GrothendieckAddGroup M) := by
  apply hom_ext
  intro m
  have hm : (e m) • e.symm 1 = m := by
    apply e.injective
    simp
  show genHom e (dimHom e (GrothendieckAddGroup.of m)) = GrothendieckAddGroup.of m
  rw [dimHom_of]
  show ((e m : ℕ) : ℤ) • GrothendieckAddGroup.of (e.symm 1) = GrothendieckAddGroup.of m
  rw [natCast_zsmul, ← map_nsmul, hm]

/-- Abstract THM-001: `M ≃+ ℕ` implies `G(M) ≃+ ℤ`. -/
noncomputable def grothendieckEquivIntOfEquivNat (e : M ≃+ ℕ) : GrothendieckAddGroup M ≃+ ℤ :=
  AddMonoidHom.toAddEquiv (dimHom e) (genHom e) (genHom_comp_dimHom e) (dimHom_comp_genHom e)

@[simp] theorem grothendieckEquivIntOfEquivNat_of (e : M ≃+ ℕ) (m : M) :
    grothendieckEquivIntOfEquivNat e (GrothendieckAddGroup.of m) = (e m : ℤ) :=
  dimHom_of e m

/-- The generator: the class of the element of "dimension one" maps to `1`
(for `V(F)`: `d [F] = 1`). -/
theorem grothendieckEquivIntOfEquivNat_gen (e : M ≃+ ℕ) :
    grothendieckEquivIntOfEquivNat e (GrothendieckAddGroup.of (e.symm 1)) = 1 := by
  show dimHom e (GrothendieckAddGroup.of (e.symm 1)) = 1
  rw [dimHom_of]
  simp

/-- `G(ℕ) ≃+ ℤ`. -/
noncomputable def grothendieckNatEquivInt : GrothendieckAddGroup ℕ ≃+ ℤ :=
  grothendieckEquivIntOfEquivNat (AddEquiv.refl ℕ)

end KTheoryLab
