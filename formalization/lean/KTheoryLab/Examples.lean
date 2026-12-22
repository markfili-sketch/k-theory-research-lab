/-
K-Theory Research Lab — L5: worked examples.

* `K₀(Mₙ(D)) ≃+ ℤ` for a division ring `D`: `[Mₙ(D)] ↦ n`, `[Dⁿ_col] ↦ 1`
  (THM-007 composed with THM-001; regular module versus simple module).
* The consolidation-plan example `A = F × M₂(F)` (F a field):
  `θ : K₀(A) ≃+ ℤ × ℤ`, using `dim_F` on the first factor and `dim_F (E₀₀ M)` on the
  second, with `θ[F × 0] = (1,0)`, `θ[0 × F²_col] = (0,1)`, `θ[A] = (1,2)`.
  The positive cone: `θ` maps the image of `V(A)` in `K₀(A)` onto `ℕ²` (`thetaFM2_cone`).
-/
import KTheoryLab.Product
import KTheoryLab.Matrix

universe u

namespace KTheoryLab

open Algebra (GrothendieckAddGroup)

section MatrixDivisionRing

variable (D : Type u) [DivisionRing D] (n : ℕ) [NeZero n]

/-- `K₀(Mₙ(D)) ≃+ ℤ`, `[M] ↦ dim_D (E₀₀ M)`. -/
noncomputable def K0.matrixEquivInt : K0 (Matrix (Fin n) (Fin n) D) ≃+ ℤ :=
  (K0.matrixEquiv D n).trans (K0.equivInt D)

/-- The regular module of `Mₙ(D)` has class `n`. -/
theorem K0.matrixEquivInt_regular :
    K0.matrixEquivInt D n (K0.cls (FGProj.regular (Matrix (Fin n) (Fin n) D))) = n := by
  rw [K0.matrixEquivInt, AddEquiv.trans_apply, K0.matrixEquiv_regular, K0.equivInt_cls]
  exact_mod_cast Module.finrank_fin_fun D

/-- The simple (column) module `Dⁿ` of `Mₙ(D)` has class `1`. -/
theorem K0.matrixEquivInt_column :
    K0.matrixEquivInt D n (K0.cls (FGProj.col D n (FGProj.regular D))) = 1 := by
  rw [K0.matrixEquivInt, AddEquiv.trans_apply, K0.matrixEquiv_column, K0.equivInt_regular]

end MatrixDivisionRing

section FM2

variable (F : Type u) [Field F]

/-- `θ : K₀(F × M₂(F)) ≃+ ℤ × ℤ`. -/
noncomputable def thetaFM2 : K0 (F × Matrix (Fin 2) (Fin 2) F) ≃+ ℤ × ℤ :=
  (K0.prodEquiv F _).trans (AddEquiv.prodCongr (K0.equivInt F) (K0.matrixEquivInt F 2))

/-- `θ[F × 0] = (1, 0)`. -/
theorem thetaFM2_fstSummand :
    thetaFM2 F (K0.cls (FGProj.pmod (FGProj.regular F) (FGProj.zero _))) = (1, 0) := by
  rw [thetaFM2, AddEquiv.trans_apply, K0.prodEquiv_fstSummand]
  exact Prod.ext (K0.equivInt_regular F) (map_zero (K0.matrixEquivInt F 2))

/-- `θ[0 × F²_col] = (0, 1)` (the simple module of the second factor). -/
theorem thetaFM2_column :
    thetaFM2 F (K0.cls (FGProj.pmod (FGProj.zero F) (FGProj.col F 2 (FGProj.regular F)))) =
      (0, 1) := by
  rw [thetaFM2, AddEquiv.trans_apply, K0.prodEquiv_pmod, K0.cls_zero]
  exact Prod.ext (map_zero (K0.equivInt F)) (K0.matrixEquivInt_column F 2)

/-- `θ[A] = (1, 2)` for the regular module `A = F × M₂(F)`. -/
theorem thetaFM2_regular :
    thetaFM2 F (K0.cls (FGProj.regular (F × Matrix (Fin 2) (Fin 2) F))) = (1, 2) := by
  rw [thetaFM2, AddEquiv.trans_apply, K0.prodEquiv_regular]
  exact Prod.ext (K0.equivInt_regular F) (K0.matrixEquivInt_regular F 2)

/-- `[A] = [F × 0] + 2 [0 × F²_col]` in `K₀(A)`: the regular module is not a multiple of a
single simple class, and the decomposition is read off from `θ`. -/
theorem regular_eq_FM2 :
    K0.cls (FGProj.regular (F × Matrix (Fin 2) (Fin 2) F)) =
      K0.cls (FGProj.pmod (FGProj.regular F) (FGProj.zero _)) +
        2 • K0.cls (FGProj.pmod (FGProj.zero F) (FGProj.col F 2 (FGProj.regular F))) := by
  apply (thetaFM2 F).injective
  rw [map_add, map_nsmul, thetaFM2_regular, thetaFM2_fstSummand, thetaFM2_column]
  rfl

/-- `(grCongr e).symm (of m) = of (e.symm m)`. -/
theorem grCongr_symm_of {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] (e : M ≃+ N) (m : N) :
    (grCongr e).symm (GrothendieckAddGroup.of m) = GrothendieckAddGroup.of (e.symm m) := by
  rw [AddEquiv.symm_apply_eq, grCongr_of, AddEquiv.apply_symm_apply]

/-- **Positive cone of `F × M₂(F)`.** The classes of modules map exactly onto `ℕ²`:
`θ(K₀(A)⁺) = {(a, b) | a ≥ 0, b ≥ 0}`. -/
theorem thetaFM2_cone :
    Set.range (fun v : V (F × Matrix (Fin 2) (Fin 2) F) =>
      thetaFM2 F (GrothendieckAddGroup.of v)) = {x : ℤ × ℤ | 0 ≤ x.1 ∧ 0 ≤ x.2} := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    simp only [thetaFM2, K0.matrixEquivInt, K0.prodEquiv, K0.matrixEquiv, K0.equivInt,
      AddEquiv.trans_apply, grCongr_of, grProdEquiv_of]
    refine ⟨?_, ?_⟩
    · show 0 ≤ grothendieckEquivIntOfEquivNat (V.dimEquiv F) (GrothendieckAddGroup.of _)
      rw [grothendieckEquivIntOfEquivNat_of]
      exact Int.natCast_nonneg _
    · show 0 ≤ grothendieckEquivIntOfEquivNat (V.dimEquiv F)
        ((grCongr (V.matrixEquiv F 2)).symm (GrothendieckAddGroup.of _))
      rw [grCongr_symm_of, grothendieckEquivIntOfEquivNat_of]
      exact Int.natCast_nonneg _
  · obtain ⟨a, b⟩ := x
    rintro ⟨ha, hb⟩
    refine ⟨a.toNat • V.mk (FGProj.pmod (FGProj.regular F) (FGProj.zero _)) +
      b.toNat • V.mk (FGProj.pmod (FGProj.zero F) (FGProj.col F 2 (FGProj.regular F))), ?_⟩
    show thetaFM2 F (GrothendieckAddGroup.of _) = (a, b)
    rw [map_add, map_nsmul, map_nsmul, map_add, map_nsmul, map_nsmul]
    change a.toNat • thetaFM2 F (K0.cls _) + b.toNat • thetaFM2 F (K0.cls _) = (a, b)
    rw [thetaFM2_fstSummand, thetaFM2_column]
    ext <;> simp [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]

end FM2

end KTheoryLab
