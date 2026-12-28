/-
K-Theory Research Lab — THM-035, THM-036: `SK₁` and finite generation of `K₁`.

`R` is a commutative ring and `SK₁(R)` the kernel of `det : K₁(R) → Rˣ`.

* THM-035: `SK₁(R) ≃ SK₁(R/I)` for `I` in the Jacobson radical (`SK1.equivOfLeJacobson`). So, for
  `R` finitely generated over `ℤ`, `K₁(R)` is finitely generated iff `SK₁` of the reduced ring and
  the additive group of the nilradical are (`K1.fg_iff_SK1_reduced`).
* THM-036: `SK₁(S) = 1` if `S` is a Euclidean domain or a localization of one
  (`SK1.eq_bot_of_euclideanDomain`, `SK1.eq_bot_of_isLocalization`). This is a known result; the
  Euclidean case is in Tau Ceti. So if the reduced ring of `R` is of this kind, `K₁(R)` is finitely
  generated iff the additive group of the nilradical is (`K1.fg_iff_of_reduced_euclidean`).
-/
import KTheoryLab.Units
import KTheoryLab.FiniteGeneration

universe u

namespace KTheoryLab

open Matrix Polynomial

noncomputable section

section Radical

/-- `SK₁(R)`: the kernel of the determinant on `K₁(R)`. -/
def SK1 (R : Type u) [CommRing R] : Subgroup (K1 R) := (K1.det R).ker

variable {R : Type u} [CommRing R]

theorem SK1.map_mem {S : Type u} [CommRing S] (f : R →+* S) {x : K1 R} (hx : x ∈ SK1 R) :
    K1.map f x ∈ SK1 S := by
  rw [SK1, MonoidHom.mem_ker] at hx ⊢
  rw [K1.det_map, hx, map_one]

/-- **THM-035.** `SK₁(R) ≃ SK₁(R/I)` for `I` in the Jacobson radical. -/
def SK1.equivOfLeJacobson {I : Ideal R} (hI : I ≤ Ring.jacobson R) : SK1 R ≃* SK1 (R ⧸ I) :=
  MulEquiv.ofBijective
    (((K1.map (Ideal.Quotient.mk I)).comp (SK1 R).subtype).codRestrict _ fun x =>
      SK1.map_mem _ x.2)
    ⟨by
      rw [injective_iff_map_eq_one]
      rintro ⟨x, hx⟩ h
      obtain ⟨u, -, rfl⟩ := K1.exists_principalUnit hI x (congrArg Subtype.val h)
      have h1 : K1.det R (K1.ofUnits R u) = 1 := hx
      rw [K1.det_ofUnits] at h1
      exact Subtype.ext ((congrArg (K1.ofUnits R) h1).trans (map_one _)),
    fun ⟨y, hy⟩ => by
      obtain ⟨x, rfl⟩ := K1.map_mk_surjective hI y
      have h1 : Units.map (Ideal.Quotient.mk I).toMonoidHom (K1.det R x) = 1 :=
        (K1.det_map _ _).symm.trans hy
      refine ⟨⟨x * (K1.ofUnits R (K1.det R x))⁻¹, ?_⟩, Subtype.ext ?_⟩
      · rw [SK1, MonoidHom.mem_ker, map_mul, map_inv, K1.det_ofUnits, mul_inv_cancel]
      · change K1.map _ (x * (K1.ofUnits R (K1.det R x))⁻¹) = K1.map _ x
        rw [map_mul, map_inv, K1.map_ofUnits, h1, map_one, inv_one, mul_one]⟩

theorem SK1.equivOfLeJacobson_apply {I : Ideal R} (hI : I ≤ Ring.jacobson R) (x : SK1 R) :
    (SK1.equivOfLeJacobson hI x : K1 (R ⧸ I)) = K1.map (Ideal.Quotient.mk I) x := rfl

/-- **THM-035, finite generation.** For `R` commutative and finitely generated over `ℤ`, `K₁(R)` is
finitely generated iff `SK₁` of the reduced ring and the additive group of the nilradical are. -/
theorem K1.fg_iff_SK1_reduced (R : Type u) [CommRing R] [Algebra.FiniteType ℤ R] :
    Group.FG (K1 R) ↔ Group.FG (SK1 (R ⧸ nilradical R)) ∧ AddGroup.FG (nilradical R) := by
  let e := SK1.equivOfLeJacobson (nilradical_le_jacobson R)
  rw [K1.fg_iff_SK1_nilradical]
  exact and_congr_left fun _ =>
    ⟨fun h => group_fg_of_injective e.symm.toMonoidHom e.symm.injective h,
      fun h => group_fg_of_injective e.toMonoidHom e.injective h⟩

end Radical

section Euclidean

variable {R : Type u} [CommRing R]

/-- Every column can be reduced to a multiple of the last basis vector by a matrix that is trivial
in `K₁`. -/
def ColumnReducible (R : Type u) [CommRing R] : Prop :=
  ∀ (n : ℕ) (w : Fin (n + 1) → R), ∃ g : GLn R (n + 1), K1.cls (n + 1) g = 1 ∧
    ∀ i : Fin n, (g.val *ᵥ w) i.castSucc = 0

theorem elem_mulVec {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : R) (w : Fin n → R) (k : Fin n) :
    ((elem i j hij c).val *ᵥ w) k = w k + if k = i then c * w j else 0 := by
  change ((1 + Matrix.single i j c) *ᵥ w) k = _
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single j (fun b _ hb => by simp [Matrix.single_apply, hb.symm]) (by simp)]
  by_cases h : k = i
  · subst h
    simp
  · simp [Matrix.single_apply, h, Ne.symm h]

/-- The Euclidean algorithm. -/
theorem columnReducible_of_euclideanDomain (R : Type u) [EuclideanDomain R] :
    ColumnReducible R := by
  intro n w
  by_cases hw : w = 0
  · exact ⟨1, map_one _, fun i => by rw [hw, Matrix.mulVec_zero]; rfl⟩
  -- nonzero entries of the vectors reachable from `w`
  let P : R → Prop := fun a => a ≠ 0 ∧ ∃ (g : GLn R (n + 1)) (i : Fin (n + 1)),
    K1.cls (n + 1) g = 1 ∧ (g.val *ᵥ w) i = a
  have hP : ∃ a, P a := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    exact ⟨w i, hi, 1, i, map_one _, congrFun (Matrix.one_mulVec w) i⟩
  obtain ⟨a, ⟨ha0, g, i, hg, hga⟩, hmin⟩ :=
    EuclideanDomain.r_wellFounded.has_min {a | P a} hP
  have step : ∀ (g : GLn R (n + 1)) (i j : Fin (n + 1)) (hij : i ≠ j) (c : R),
      K1.cls (n + 1) g = 1 → K1.cls (n + 1) (elem i j hij c * g) = 1 ∧
        ∀ k, ((elem i j hij c * g).val *ᵥ w) k =
          (g.val *ᵥ w) k + if k = i then c * (g.val *ᵥ w) j else 0 :=
    fun g i j hij c hg => ⟨by rw [map_mul, K1.cls_elem, hg, one_mul], fun k => by
      rw [Units.val_mul, ← Matrix.mulVec_mulVec, elem_mulVec]⟩
  -- the minimal entry divides the other entries of its vector
  have hdvd : ∀ (g : GLn R (n + 1)) (i : Fin (n + 1)), K1.cls (n + 1) g = 1 →
      (g.val *ᵥ w) i = a → ∀ j, j ≠ i → a ∣ (g.val *ᵥ w) j := by
    intro g i hg hga j hj
    by_contra h
    obtain ⟨h1, h2⟩ := step g j i hj (-((g.val *ᵥ w) j / a)) hg
    have h3 := h2 j
    rw [ite_eq_left rfl, hga] at h3
    have h4 : (g.val *ᵥ w) j + -((g.val *ᵥ w) j / a) * a = (g.val *ᵥ w) j % a := by
      rw [EuclideanDomain.mod_eq_sub_mul_div]
      ring
    rw [h4] at h3
    exact hmin _ ⟨fun h0 => h (EuclideanDomain.mod_eq_zero.1 h0), _, j, h1, h3⟩
      (EuclideanDomain.mod_lt _ ha0)
  -- move it to the last place
  obtain ⟨g₁, hg₁, hga₁⟩ : ∃ g₁ : GLn R (n + 1), K1.cls (n + 1) g₁ = 1 ∧
      (g₁.val *ᵥ w) (Fin.last n) = a := by
    by_cases hi : i = Fin.last n
    · exact ⟨g, hg, hi ▸ hga⟩
    · obtain ⟨q, hq⟩ := hdvd g i hg hga (Fin.last n) (Ne.symm hi)
      obtain ⟨h1, h2⟩ := step g (Fin.last n) i (Ne.symm hi) (1 - q) hg
      refine ⟨_, h1, ?_⟩
      rw [h2, ite_eq_left rfl, hga, hq]
      ring
  -- and clear the others
  choose q hq using fun j : Fin n => hdvd g₁ (Fin.last n) hg₁ hga₁ j.castSucc
    (Fin.castSucc_lt_last j).ne
  obtain ⟨h, hh, hh1⟩ := K1.cls_colN (fun j => -q j)
  refine ⟨h * g₁, by rw [map_mul, hh1, hg₁, one_mul], fun j => ?_⟩
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, hh, Matrix.add_mulVec, Matrix.one_mulVec,
    Pi.add_apply, hq, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp only [colN_apply, Fin.lastCases_castSucc, ite_eq_right (Fin.castSucc_lt_last _).ne, mul_zero,
    zero_mul, Finset.sum_const_zero, zero_add, ite_true, mul_one, hga₁]
  ring

/-- Column reduction passes to localizations: a column is a unit times a column from below. -/
theorem ColumnReducible.of_isLocalization {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (hR : ColumnReducible R) : ColumnReducible S := by
  intro n w
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite M w
  choose v hv using hb
  obtain ⟨g, hg, hgv⟩ := hR n v
  refine ⟨GLn.map (algebraMap R S) _ g, by rw [← K1.map_cls, hg, map_one], fun i => ?_⟩
  have hu : IsUnit (algebraMap R S b) := IsLocalization.map_units S b
  have h1 : ((GLn.map (algebraMap R S) _ g).val *ᵥ
      fun j => algebraMap R S (v j)) i.castSucc = 0 := by
    have := congrArg (algebraMap R S) (hgv i)
    rw [map_zero, Matrix.mulVec, dotProduct, map_sum] at this
    rw [Matrix.mulVec, dotProduct, ← this]
    exact Finset.sum_congr rfl fun j _ => (map_mul (algebraMap R S) (g.val i.castSucc j) (v j)).symm
  have h2 : (fun j => algebraMap R S (v j)) = algebraMap R S b • w := by
    funext j
    rw [hv j, Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def]
  rw [h2, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h1
  exact (hu.mul_right_eq_zero).1 h1

/-- If columns can be reduced, every class of `K₁` is the class of a unit. -/
theorem ColumnReducible.exists_unit (hR : ColumnReducible R) (n : ℕ) :
    ∀ A : GLn R n, ∃ u : Rˣ, K1.cls n A = K1.ofUnits R u := by
  induction n with
  | zero =>
    intro A
    refine ⟨1, ?_⟩
    rw [show A = 1 from Units.ext (by ext i; exact i.elim0), map_one, map_one]
  | succ n ih =>
    intro A
    set l := Fin.last n
    obtain ⟨g, hg, hgA⟩ := hR n fun i => A.val i l
    obtain ⟨B, hB⟩ : ∃ B : GLn R (n + 1), B = g * A := ⟨_, rfl⟩
    have hB0 : ∀ i : Fin n, B.val i.castSucc l = 0 := hB ▸ hgA
    -- the last entry of the last column is a unit
    have hu : IsUnit (B.val l l) := by
      have h1 : (B⁻¹.val * B.val) l l = 1 := by rw [B.inv_mul, Matrix.one_apply_eq]
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at h1
      simp only [hB0, mul_zero, Finset.sum_const_zero, zero_add] at h1
      exact IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans h1)
    obtain ⟨u, hu⟩ := hu
    -- the upper left block is invertible
    let D : GLn R n :=
      { val := Matrix.of fun i j => B.val i.castSucc j.castSucc
        inv := Matrix.of fun i j => B⁻¹.val i.castSucc j.castSucc
        val_inv := by
          ext i j
          have h1 : (B.val * B⁻¹.val) i.castSucc j.castSucc =
              (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc j.castSucc := by
            rw [B.mul_inv]
          rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hB0, zero_mul, add_zero] at h1
          rw [Matrix.mul_apply]
          refine h1.trans ?_
          simp [Matrix.one_apply]
        inv_val := by
          have h0 : ∀ i : Fin n, B⁻¹.val i.castSucc l = 0 := fun i => by
            have h1 : (B⁻¹.val * B.val) i.castSucc l = 0 := by
              rw [B.inv_mul, Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne]
            rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at h1
            simp only [hB0, mul_zero, Finset.sum_const_zero, zero_add] at h1
            rw [show B.val (Fin.last n) l = u from hu.symm] at h1
            exact (u.isUnit.mul_left_eq_zero).1 h1
          ext i j
          have h1 : (B⁻¹.val * B.val) i.castSucc j.castSucc =
              (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc j.castSucc := by
            rw [B.inv_mul]
          rw [Matrix.mul_apply, Fin.sum_univ_castSucc, h0, zero_mul, add_zero] at h1
          rw [Matrix.mul_apply]
          refine h1.trans ?_
          simp [Matrix.one_apply] }
    obtain ⟨v, hv⟩ := ih D
    obtain ⟨g', hg', hg1'⟩ := K1.cls_rowN fun j : Fin n => (u⁻¹ : Rˣ) * B.val l j.castSucc
    have hle : n ≤ n + 1 := Nat.le_succ n
    let W : GLn R (n + 1) := stab hle D * diagU (n + 1) (Pi.mulSingle l u)
    have hW : ∀ i j, W.val i j =
        stabMat hle D.val i j * ((Pi.mulSingle l u : Fin (n + 1) → Rˣ) j : R) := fun i j => by
      show (stabMat hle D.val * Matrix.diagonal
        fun k => ((Pi.mulSingle l u : Fin (n + 1) → Rˣ) k : R)) i j = _
      rw [Matrix.mul_diagonal]
    have hcc : ∀ i j : Fin n, W.val i.castSucc j.castSucc = B.val i.castSucc j.castSucc :=
      fun i j => by
        rw [hW, show stabMat hle D.val i.castSucc j.castSucc = D.val i j from
          stabMat_castLE hle _ i j, Pi.mulSingle_eq_of_ne (Fin.castSucc_lt_last j).ne,
          Units.val_one, mul_one]
        rfl
    have hcl : ∀ i : Fin n, W.val i.castSucc l = 0 := fun i => by
      rw [hW, stabMat_of_col hle _ _ _ le_rfl, Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne,
        zero_mul]
    have hlc : ∀ j : Fin n, W.val l j.castSucc = 0 := fun j => by
      rw [hW, stabMat_of_row hle _ _ _ le_rfl, Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne',
        zero_mul]
    have hll : W.val l l = u := by
      rw [hW, stabMat_of_row hle _ _ _ le_rfl, Matrix.one_apply_eq, one_mul, Pi.mulSingle_eq_same]
    have key : B = W * g' := by
      apply Units.ext
      rw [Units.val_mul, hg']
      have e2 : ∀ i j, (W.val * (1 + rowN n fun j : Fin n => (u⁻¹ : Rˣ) * B.val l j.castSucc)) i j =
          W.val i j + W.val i l *
            Fin.lastCases 0 (fun j : Fin n => (u⁻¹ : Rˣ) * B.val l j.castSucc) j := fun i j => by
        rw [mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
        simp [rowN_apply, l]
      ext i j
      rw [e2]
      refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [Fin.lastCases_last, mul_zero, add_zero]
        exact (hll.trans hu).symm
      · rw [Fin.lastCases_castSucc, hlc, hll, zero_add]
        exact (u.mul_inv_cancel_left _).symm
      · rw [Fin.lastCases_last, mul_zero, add_zero]
        exact (hB0 i).trans (hcl i).symm
      · rw [hcl, zero_mul, add_zero, hcc]
    refine ⟨v * u, ?_⟩
    have h1 : K1.cls (n + 1) A = K1.cls (n + 1) B := by rw [hB, map_mul, hg, one_mul]
    rw [h1, key, map_mul, hg1', mul_one, map_mul, K1.cls_stab, hv, K1.cls_diagU,
      Fintype.prod_pi_mulSingle', map_mul]

theorem ColumnReducible.SK1_eq_bot (hR : ColumnReducible R) : SK1 R = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun x hx => ?_
  obtain ⟨n, A, rfl⟩ := K1.exists_cls x
  obtain ⟨u, hu⟩ := hR.exists_unit n A
  rw [SK1, MonoidHom.mem_ker, hu, K1.det_ofUnits] at hx
  rw [hu, hx, map_one]

/-- **THM-036.** `SK₁ = 1` for a Euclidean domain. -/
theorem SK1.eq_bot_of_euclideanDomain (R : Type u) [EuclideanDomain R] : SK1 R = ⊥ :=
  (columnReducible_of_euclideanDomain R).SK1_eq_bot

/-- **THM-036.** `SK₁ = 1` for a localization of a Euclidean domain. -/
theorem SK1.eq_bot_of_isLocalization {R : Type u} [EuclideanDomain R] (M : Submonoid R) (S : Type u)
    [CommRing S] [Algebra R S] [IsLocalization M S] : SK1 S = ⊥ :=
  ((columnReducible_of_euclideanDomain R).of_isLocalization M).SK1_eq_bot

/-- `K₁(R) ≃ Rˣ` by the determinant if `SK₁(R) = 1`. -/
def K1.detEquiv (h : SK1 R = ⊥) : K1 R ≃* Rˣ :=
  MulEquiv.ofBijective (K1.det R) ⟨(MonoidHom.ker_eq_bot_iff _).1 h,
    fun u => ⟨K1.ofUnits R u, K1.det_ofUnits u⟩⟩

/-- **THM-036, finite generation.** Let `R` be commutative and finitely generated over `ℤ`, with
reduced ring isomorphic to a localization of a Euclidean domain. Then `K₁(R)` is finitely generated
iff the additive group of the nilradical is. -/
theorem K1.fg_iff_of_reduced_euclidean (R : Type u) [CommRing R] [Algebra.FiniteType ℤ R]
    {E : Type u} [EuclideanDomain E] (M : Submonoid E) [Algebra E (R ⧸ nilradical R)]
    [IsLocalization M (R ⧸ nilradical R)] :
    Group.FG (K1 R) ↔ AddGroup.FG (nilradical R) := by
  rw [K1.fg_iff_SK1_reduced, SK1.eq_bot_of_isLocalization M (R ⧸ nilradical R)]
  exact and_iff_right inferInstance

/-- `K₁` of a reduced ring with `SK₁ = 1`, finitely generated over `ℤ`, is finitely generated. -/
theorem K1.fg_of_SK1_eq_bot (R : Type u) [CommRing R] [IsReduced R] [Algebra.FiniteType ℤ R]
    (h : SK1 R = ⊥) : Group.FG (K1 R) :=
  group_fg_of_injective (K1.detEquiv h).toMonoidHom (K1.detEquiv h).injective
    (units_fg_of_isReduced R)

/-- For `S` reduced, finitely generated over `ℤ`, with `SK₁(S) = 1`: `K₁(S[ε])` is finitely
generated iff the additive group of `S` is. -/
theorem K1.dual_fg_iff (S : Type u) [CommRing S] [IsReduced S] [Algebra.FiniteType ℤ S]
    (h : SK1 S = ⊥) : Group.FG (K1 (DualNumber S)) ↔ AddGroup.FG S := by
  refine ⟨addGroup_fg_of_K1_dual S, fun hS => ?_⟩
  have h1 : Group.FG (Multiplicative S) := AddGroup.fg_iff_mul_fg.1 hS
  exact group_fg_of_ker ((MonoidHom.fst _ _).comp (K1.dualEquiv S).toMonoidHom)
    ((MonoidHom.snd _ _).comp (K1.dualEquiv S).toMonoidHom) (K1.fg_of_SK1_eq_bot S h) h1
    fun x h2 h3 => (K1.dualEquiv S).injective ((Prod.ext h2 h3).trans (map_one _).symm)

/-- `K₁(𝔽_p[X])` is finitely generated, so in THM-030 (b) only the nilradical is at fault. -/
theorem K1.fg_polynomial_zmod (p : ℕ) [Fact p.Prime] : Group.FG (K1 (ZMod p)[X]) := by
  have : Algebra.FiniteType ℤ (ZMod p) :=
    Algebra.FiniteType.of_surjective (Algebra.ofId ℤ (ZMod p)) (ZMod.ringHom_surjective _)
  exact @K1.fg_of_SK1_eq_bot (ZMod p)[X] _ _ (polynomial_finiteType (ZMod p))
    (SK1.eq_bot_of_euclideanDomain (ZMod p)[X])

/-- `K₁(ℤ[1/2])` is finitely generated, so in THM-030 (c) only the nilradical is at fault. -/
theorem K1.fg_zHalf : Group.FG (K1 ZHalf) := by
  have : IsDomain ZHalf := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne_zero)
  have h : @Algebra.FiniteType ℤ ZHalf _ _ (Ring.toIntAlgebra _) := by
    convert IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (2 : ℤ)) ZHalf
    exact Subsingleton.elim _ _
  exact K1.fg_of_SK1_eq_bot _ (SK1.eq_bot_of_isLocalization (Submonoid.powers (2 : ℤ)) ZHalf)

/-- A non-reduced ring with `K₁` finitely generated: `ℤ[ε]`. -/
theorem K1.fg_dual_int : Group.FG (K1 (DualNumber ℤ)) :=
  (K1.dual_fg_iff ℤ (SK1.eq_bot_of_euclideanDomain ℤ)).2 inferInstance

end Euclidean

end

end KTheoryLab
