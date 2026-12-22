/-
K-Theory Research Lab — L6: base change (THM-005, commutative base) and the
Morita/base-change regression formula.

For a commutative ring `R` and an `R`-algebra `A` (not necessarily commutative):
* `K0.baseChange R A : K₀(R) →+ K₀(A)`, `[P] ↦ [A ⊗_R P]`, with `[R] ↦ [A]`;
* for `A = Mₙ(R)` and the scalar inclusion `s : R → Mₙ(R)`:
  `K0.matrixEquiv (s_* x) = n • x` for **every** `x ∈ K₀(R)` (not only `x = [R]`),
  via `Mₙ(R) ⊗_R P ≅ (Pⁿ)ⁿ` as `Mₙ(R)`-modules and extensionality on generators.

Mathlib's tensor product needs a commutative base, so THM-005 for a noncommutative
base ring is not covered here.
-/
import KTheoryLab.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Data.Matrix.Basis

universe u

namespace KTheoryLab

open Algebra (GrothendieckAddGroup)
open TensorProduct

section BaseChange

variable (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A]

/-- `A ⊗_R P` as a bundled f.g. projective `A`-module. -/
noncomputable def FGProj.baseChange (P : FGProj R) : FGProj A :=
  ⟨A ⊗[R] P.carrier, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- `V(R) → V(A)`, `⟨P⟩ ↦ ⟨A ⊗_R P⟩`. -/
noncomputable def V.baseChange : V R →+ V A where
  toFun := Quotient.lift (fun P => V.mk (FGProj.baseChange R A P))
    (fun _ _ ⟨e⟩ => Quotient.sound ⟨AlgebraTensorModule.congr (LinearEquiv.refl A A) e⟩)
  map_zero' := by
    haveI : Subsingleton (FGProj.baseChange R A (FGProj.zero R)).carrier :=
      inferInstanceAs (Subsingleton (A ⊗[R] PUnit.{u + 1}))
    exact Quotient.sound ⟨LinearEquiv.ofSubsingleton _ _⟩
  map_add' := by
    rintro ⟨P⟩ ⟨Q⟩
    exact Quotient.sound ⟨TensorProduct.prodRight R A A P.carrier Q.carrier⟩

/-- **L6 / THM-005 (commutative base).** `K₀(R) → K₀(A)`, `[P] ↦ [A ⊗_R P]`. -/
noncomputable def K0.baseChange : K0 R →+ K0 A := grMap (V.baseChange R A)

theorem K0.baseChange_cls (P : FGProj R) :
    K0.baseChange R A (K0.cls P) = K0.cls (FGProj.baseChange R A P) :=
  grMap_of _ _

/-- `[R] ↦ [A]`. -/
theorem K0.baseChange_regular :
    K0.baseChange R A (K0.cls (FGProj.regular R)) = K0.cls (FGProj.regular A) := by
  rw [K0.baseChange_cls]
  exact K0.cls_congr (AlgebraTensorModule.rid R A A)

end BaseChange

section Powers

variable {R : Type u} [Ring R]

/-- `Pᵏ` as a bundled module. -/
def FGProj.pow (P : FGProj R) (k : ℕ) : FGProj R :=
  ⟨Fin k → P.carrier, inferInstance, inferInstance, inferInstance, inferInstance⟩

theorem K0.cls_sum (P Q : FGProj R) : K0.cls (FGProj.sum R P Q) = K0.cls P + K0.cls Q :=
  map_add GrothendieckAddGroup.of (V.mk P) (V.mk Q)

/-- `[Pᵏ] = k • [P]`. -/
theorem K0.cls_pow (P : FGProj R) (k : ℕ) : K0.cls (P.pow k) = k • K0.cls P := by
  induction k with
  | zero =>
    haveI : Subsingleton (P.pow 0).carrier := inferInstanceAs (Subsingleton (Fin 0 → P.carrier))
    rw [zero_smul, ← K0.cls_zero (R := R)]
    exact K0.cls_congr (LinearEquiv.ofSubsingleton _ _)
  | succ k ih =>
    rw [K0.cls_congr (Q := FGProj.sum R P (P.pow k))
      (Fin.consLinearEquiv R (fun _ : Fin (k + 1) => P.carrier)).symm, K0.cls_sum, ih,
      succ_nsmul, add_comm]

end Powers

section MatrixRegression

variable (R : Type u) [CommRing R] (n : ℕ) [NeZero n]

open Matrix.Module

local notation "Mat" => Matrix (Fin n) (Fin n) R

variable {R n}
variable (P : Type u) [AddCommGroup P] [Module R P]

/-- `Mₙ(R) ⊗_R P → (Pⁿ)ⁿ`, `A ⊗ p ↦ (A i j • p)`, as an `R`-linear map. -/
noncomputable def matTensorHomR : Mat ⊗[R] P →ₗ[R] (Fin n → (Fin n → P)) :=
  TensorProduct.lift (LinearMap.mk₂ R (fun (A : Mat) (p : P) => fun i j => A i j • p)
    (fun A A' p => by funext i j; simp [add_smul])
    (fun r A p => by funext i j; simp [mul_smul])
    (fun A p p' => by funext i j; simp [smul_add])
    (fun r A p => by funext i j; simp [smul_comm (A i j) r p]))

@[simp] theorem matTensorHomR_tmul (A : Mat) (p : P) :
    matTensorHomR P (A ⊗ₜ p) = fun i j => A i j • p := rfl

/-- The same map is `Mₙ(R)`-linear. -/
noncomputable def matTensorHom : Mat ⊗[R] P →ₗ[Mat] (Fin n → (Fin n → P)) where
  toFun := matTensorHomR P
  map_add' := map_add _
  map_smul' B x := by
    induction x using TensorProduct.induction_on with
    | zero =>
      rw [smul_zero, map_zero, RingHom.id_apply]
      funext i j
      simp
    | tmul A p =>
      rw [TensorProduct.smul_tmul', matTensorHomR_tmul, matTensorHomR_tmul]
      funext i j
      simp [Matrix.mul_apply, Finset.sum_smul, Finset.sum_apply, mul_smul]
    | add x y hx hy =>
      rw [smul_add, map_add, hx, hy, map_add, RingHom.id_apply]
      funext i j
      simp [smul_add, Finset.sum_add_distrib]

/-- Its inverse, `v ↦ ∑ Eᵢⱼ ⊗ vᵢⱼ`. -/
noncomputable def matTensorInv (v : Fin n → (Fin n → P)) : Mat ⊗[R] P :=
  ∑ i, ∑ j, Matrix.single i j (1 : R) ⊗ₜ v i j

theorem matTensorInv_add (v w : Fin n → (Fin n → P)) :
    (matTensorInv P (v + w) : Mat ⊗[R] P) = matTensorInv P v + matTensorInv P w := by
  simp [matTensorInv, TensorProduct.tmul_add, Finset.sum_add_distrib]

/-- `Mₙ(R) ⊗_R P ≅ (Pⁿ)ⁿ` as `Mₙ(R)`-modules. -/
noncomputable def matTensorEquiv : Mat ⊗[R] P ≃ₗ[Mat] (Fin n → (Fin n → P)) :=
  { matTensorHom P with
    invFun := matTensorInv P
    left_inv := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp [matTensorHom, matTensorInv]
      | tmul A p =>
        show matTensorInv P (matTensorHomR P (A ⊗ₜ p)) = A ⊗ₜ p
        rw [matTensorHomR_tmul, matTensorInv]
        simp_rw [← TensorProduct.smul_tmul, Matrix.smul_single, smul_eq_mul, mul_one,
          ← TensorProduct.sum_tmul]
        rw [← Matrix.matrix_eq_sum_single]
      | add x y hx hy =>
        show matTensorInv P (matTensorHomR P (x + y)) = x + y
        rw [map_add, matTensorInv_add]
        exact congrArg₂ (· + ·) hx hy
    right_inv := fun v => by
      show matTensorHomR P (matTensorInv P v) = v
      funext a b
      simp only [matTensorInv, map_sum, matTensorHomR_tmul, Finset.sum_apply, Matrix.single_apply,
        ite_smul, one_smul, zero_smul]
      rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
      rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
      simp }

variable (R n)

/-- **Regression formula (consolidation plan).** For the scalar inclusion
`s : R → Mₙ(R)`, `μ(s_* x) = n • x` for every `x ∈ K₀(R)`, where `μ = K0.matrixEquiv`. -/
theorem K0.matrixEquiv_baseChange (x : K0 R) :
    K0.matrixEquiv R n (K0.baseChange R Mat x) = n • x := by
  have h : ((K0.matrixEquiv R n).toAddMonoidHom.comp (K0.baseChange R Mat)) =
      n • AddMonoidHom.id (K0 R) := by
    apply hom_ext
    rintro ⟨P⟩
    show K0.matrixEquiv R n (K0.baseChange R Mat (K0.cls P)) = n • K0.cls P
    rw [K0.baseChange_cls,
      K0.cls_congr (Q := FGProj.col R n (P.pow n)) (matTensorEquiv P.carrier),
      K0.matrixEquiv_col, K0.cls_pow]
  exact DFunLike.congr_fun h x

end MatrixRegression

end KTheoryLab
