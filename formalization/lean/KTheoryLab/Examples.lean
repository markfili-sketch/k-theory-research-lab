/-
K-Theory Research Lab — L5: worked examples.

* `K₀(Mₙ(D)) ≃+ ℤ` for a division ring `D`: `[Mₙ(D)] ↦ n`, `[Dⁿ_col] ↦ 1`
  (THM-007 composed with THM-001; regular module versus simple module).
* The consolidation-plan example `A = F × M₂(F)` (F a field):
  `θ : K₀(A) ≃+ ℤ × ℤ`, using `dim_F` on the first factor and `dim_F (E₀₀ M)` on the
  second, with `θ[F × 0] = (1,0)`, `θ[0 × F²_col] = (0,1)`, `θ[A] = (1,2)`.
  The positive cone (`θ` maps `K₀⁺` onto `ℕ²`) is not formalized here.
-/
import KTheoryLab.Product
import KTheoryLab.Matrix

universe u

namespace KTheoryLab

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

end FM2

end KTheoryLab
