/-
K-Theory Research Lab — L4: Morita invariance `K₀(Mₙ(R)) ≅ K₀(R)` (THM-007).

We use Mathlib's Morita equivalence `ModuleCat.matrixEquivalence` between `R`-modules and
`Mₙ(R)`-modules (`Q ↦ Qⁿ`, inverse `M ↦ E₀₀ M`), restricted to f.g. projective modules:

* `V.matrixEquiv : V(R) ≃+ V(Mₙ(R))`, `⟨Q⟩ ↦ ⟨Qⁿ⟩` (columns of length `n`);
* `K0.matrixEquiv : K₀(Mₙ(R)) ≃+ K₀(R)` (the inverse, i.e. `[M] ↦ [E₀₀ M]`), with
  `[Mₙ(R)] ↦ [Rⁿ] = n [R]` and `[Rⁿ_col] ↦ [R]` for the column (simple, when `R` is a
  division ring) module.

Projectivity is transported through the categorical equivalence (`map_projective_iff`).
-/
import KTheoryLab.K0
import KTheoryLab.Completion
import Mathlib.RingTheory.Morita.Matrix
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

universe u

namespace KTheoryLab

open Algebra (GrothendieckAddGroup)
open CategoryTheory Matrix.Module

variable (R : Type u) [Ring R] (n : ℕ) [NeZero n]

local notation "Mat" => Matrix (Fin n) (Fin n) R

section Columns

variable {R n}
variable {Q Q' : Type u} [AddCommGroup Q] [Module R Q] [AddCommGroup Q'] [Module R Q']

/-- An `R`-linear equivalence `Q ≅ Q'` gives an `Mₙ(R)`-linear equivalence `Qⁿ ≅ Q'ⁿ`. -/
def colCongr (e : Q ≃ₗ[R] Q') : (Fin n → Q) ≃ₗ[Mat] (Fin n → Q') where
  toFun v := fun k => e (v k)
  invFun w := fun k => e.symm (w k)
  map_add' v w := funext fun k => e.map_add _ _
  map_smul' A v := funext fun k => by simp [map_sum]
  left_inv v := funext fun k => e.symm_apply_apply _
  right_inv w := funext fun k => e.apply_symm_apply _

variable (n) in
/-- `(Q × Q')ⁿ ≅ Qⁿ × Q'ⁿ` as `Mₙ(R)`-modules. -/
def colProd : (Fin n → Q × Q') ≃ₗ[Mat] (Fin n → Q) × (Fin n → Q') where
  toFun v := (fun k => (v k).1, fun k => (v k).2)
  invFun w := fun k => (w.1 k, w.2 k)
  map_add' _ _ := rfl
  map_smul' A v := by
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> simp [Prod.fst_sum, Prod.snd_sum]
  left_inv _ := rfl
  right_inv _ := rfl

variable (n) in
/-- The identity of `Qⁿ`, semilinear along `r ↦ r • 1 : R → Mₙ(R)`. -/
def colScalar :
    (Fin n → Q) →ₛₗ[(Matrix.scalar (Fin n) : R →+* Matrix (Fin n) (Fin n) R)] (Fin n → Q) where
  toFun v := v
  map_add' _ _ := rfl
  map_smul' r v := (scalar_smul r v).symm

instance colFinite [Module.Finite R Q] : Module.Finite Mat (Fin n → Q) :=
  Module.Finite.of_surjective (colScalar n) fun v => ⟨v, rfl⟩

instance colProjective [Module.Projective R Q] : Module.Projective Mat (Fin n → Q) := by
  have h : Projective (ModuleCat.of R Q) := (IsProjective.iff_projective Q).mp inferInstance
  have h' := ((ModuleCat.matrixEquivalence R (0 : Fin n)).map_projective_iff
    (ModuleCat.of R Q)).mpr h
  exact (IsProjective.iff_projective (R := Mat) (Fin n → Q)).mpr h'

end Columns

/-- `Qⁿ` as a bundled f.g. projective `Mₙ(R)`-module. -/
def FGProj.col (Q : FGProj R) : FGProj Mat :=
  ⟨Fin n → Q.carrier, inferInstance, inferInstance, inferInstance, inferInstance⟩

section Corner

variable {R n}

/-- `E₀₀ P` with its `R`-module structure (through scalar matrices). -/
abbrev corner (P : FGProj Mat) : ModuleCat R := (MatrixModCat.toModuleCat R (0 : Fin n)).obj (ModuleCat.of Mat P.carrier)

instance cornerProjective (P : FGProj Mat) : Module.Projective R (corner P) := by
  have h : Projective (ModuleCat.of Mat P.carrier) :=
    (IsProjective.iff_projective (R := Mat) P.carrier).mp inferInstance
  have h' := ((ModuleCat.matrixEquivalence R (0 : Fin n)).symm.map_projective_iff
    (ModuleCat.of Mat P.carrier)).mpr h
  haveI : Projective (corner P) := h'
  exact ModuleCat.projective_of_module_projective _

instance cornerFinite (P : FGProj Mat) : Module.Finite R (corner P) := by
  letI : Module R P.carrier := Module.compHom P.carrier (Matrix.scalar (α := R) (Fin n))
  haveI : IsScalarTower R Mat P.carrier :=
    MatrixModCat.isScalarTower_toModuleCat R (ModuleCat.of Mat P.carrier)
  haveI : Module.Finite R P.carrier := Module.Finite.trans Mat P.carrier
  exact Module.Finite.range _

/-- `E₀₀ P` as a bundled f.g. projective `R`-module. -/
def FGProj.corner (P : FGProj Mat) : FGProj R :=
  ⟨(KTheoryLab.corner P).carrier, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- `P ≅ (E₀₀ P)ⁿ` (Mathlib's counit). -/
def cornerColEquiv (P : FGProj Mat) : P.carrier ≃ₗ[Mat] (Fin n → corner P) :=
  ((MatrixModCat.counitIso R (0 : Fin n)).app (ModuleCat.of Mat P.carrier)).symm.toLinearEquiv

/-- `E₀₀ (Qⁿ) ≅ Q` (Mathlib's unit). -/
def colCornerEquiv (Q : FGProj R) : corner (FGProj.col R n Q) ≃ₗ[R] Q.carrier :=
  ((MatrixModCat.unitIso R (0 : Fin n)).app (ModuleCat.of R Q.carrier)).toLinearEquiv

/-- An `Mₙ(R)`-linear equivalence induces an `R`-linear equivalence of corners. -/
def cornerCongr {P P' : FGProj Mat} (e : P.carrier ≃ₗ[Mat] P'.carrier) :
    corner P ≃ₗ[R] corner P' :=
  ((MatrixModCat.toModuleCat R (0 : Fin n)).mapIso
    (LinearEquiv.toModuleIso (X₁ := ModuleCat.of Mat P.carrier)
      (X₂ := ModuleCat.of Mat P'.carrier) e)).toLinearEquiv

end Corner

/-- `V(R) → V(Mₙ(R))`, `⟨Q⟩ ↦ ⟨Qⁿ⟩`. -/
def V.colHom : V R →+ V Mat where
  toFun := Quotient.lift (fun Q => V.mk (FGProj.col R n Q))
    (fun _ _ ⟨e⟩ => Quotient.sound ⟨colCongr e⟩)
  map_zero' := by
    haveI : Subsingleton (FGProj.col R n (FGProj.zero R)).carrier :=
      inferInstanceAs (Subsingleton (Fin n → PUnit.{u + 1}))
    exact Quotient.sound ⟨LinearEquiv.ofSubsingleton _ _⟩
  map_add' := by
    rintro ⟨Q⟩ ⟨Q'⟩
    exact Quotient.sound ⟨colProd n⟩

theorem V.colHom_bijective : Function.Bijective (V.colHom R n) := by
  constructor
  · rintro ⟨Q⟩ ⟨Q'⟩ h
    obtain ⟨e⟩ := Quotient.exact h
    exact Quotient.sound
      ⟨(colCornerEquiv Q).symm.trans ((cornerCongr e).trans (colCornerEquiv Q'))⟩
  · rintro ⟨P⟩
    exact ⟨V.mk (FGProj.corner P), Quotient.sound ⟨(cornerColEquiv P).symm⟩⟩

/-- **L4 (monoid level).** `V(R) ≃+ V(Mₙ(R))`. -/
noncomputable def V.matrixEquiv : V R ≃+ V Mat :=
  AddEquiv.ofBijective (V.colHom R n) (V.colHom_bijective R n)

/-- **L4 / THM-007.** `K₀(Mₙ(R)) ≃+ K₀(R)`, inverse to `[Q] ↦ [Qⁿ]`. -/
noncomputable def K0.matrixEquiv : K0 Mat ≃+ K0 R :=
  (grCongr (V.matrixEquiv R n)).symm

theorem K0.matrixEquiv_col (Q : FGProj R) :
    K0.matrixEquiv R n (K0.cls (FGProj.col R n Q)) = K0.cls Q := by
  rw [K0.matrixEquiv, AddEquiv.symm_apply_eq]
  unfold K0.cls
  rw [grCongr_of]
  rfl

/-- The regular `Mₙ(R)`-module is `(Rⁿ)ⁿ`: a matrix is the column of its `n` rows. -/
def regularEquivCol : Mat ≃ₗ[Mat] (Fin n → (Fin n → R)) where
  toFun A := fun k j => A k j
  invFun v := Matrix.of fun k j => v k j
  map_add' _ _ := rfl
  map_smul' A B := by
    funext k j
    simp [Matrix.mul_apply, Finset.sum_apply]
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Rⁿ` (row of length `n`) as a bundled module over `R`. -/
def FGProj.free : FGProj R :=
  ⟨Fin n → R, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- `[Mₙ(R)] ↦ [Rⁿ]`. -/
theorem K0.matrixEquiv_regular :
    K0.matrixEquiv R n (K0.cls (FGProj.regular Mat)) = K0.cls (FGProj.free R n) := by
  rw [← K0.matrixEquiv_col R n (FGProj.free R n)]
  exact congrArg _ (congrArg GrothendieckAddGroup.of (Quotient.sound ⟨regularEquivCol R n⟩))

/-- `[Rⁿ_col] ↦ [R]`: the column module corresponds to `R`. -/
theorem K0.matrixEquiv_column :
    K0.matrixEquiv R n (K0.cls (FGProj.col R n (FGProj.regular R))) = K0.cls (FGProj.regular R) :=
  K0.matrixEquiv_col R n _

end KTheoryLab
