/-
K-Theory Research Lab — THM-031, THM-032: `K₁` modulo a radical ideal, and finite generation of
`K₁` modulo a nilpotent ideal.

`R` is a commutative ring and `I` an ideal.

* THM-031: if `I` is contained in the Jacobson radical, `K₁(R) → K₁(R/I)` is surjective and its
  kernel is the group `1 + I` of units congruent to `1` (`K1.map_mk_surjective`, `K1.kerEquiv`).
  This is a known result; a relative form is in Tau Ceti (see `literature/search-log.md`).
* THM-032: if `I` is nilpotent, `1 + I` is finitely generated iff the additive group of `I` is, so
  `K₁(R)` is finitely generated iff `K₁(R/I)` and the additive group of `I` are
  (`principalUnits_fg_iff`, `K1.fg_iff_of_isNilpotent`). For `R` noetherian this applies to the
  nilradical (`K1.fg_iff_nilradical`).
-/
import KTheoryLab.DualNumbers
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.LinearAlgebra.FreeModule.PID

universe u

namespace KTheoryLab

open Matrix

noncomputable section

section Units

variable {R : Type u} [CommRing R]

/-- The units of `R` congruent to `1` modulo `I`: the group `1 + I` if `I` is in the radical. -/
def principalUnits (I : Ideal R) : Subgroup Rˣ :=
  (Units.map (Ideal.Quotient.mk I).toMonoidHom).ker

theorem mem_principalUnits {I : Ideal R} {u : Rˣ} : u ∈ principalUnits I ↔ (u : R) - 1 ∈ I := by
  rw [principalUnits, MonoidHom.mem_ker, Units.ext_iff]
  exact Ideal.Quotient.eq

/-- An element that is a unit modulo an ideal of the radical is a unit. -/
theorem isUnit_of_mk {I : Ideal R} (hI : I ≤ Ring.jacobson R) {a : R}
    (h : IsUnit (Ideal.Quotient.mk I a)) : IsUnit a := by
  obtain ⟨b', hb⟩ := h.exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
  have h1 : a * b - 1 ∈ I := by
    rw [← Ideal.Quotient.eq, map_mul, hb, map_one]
  exact isUnit_of_mul_isUnit_left (Ideal.isUnit_of_sub_one_mem_jacobson _ (hI h1))

theorem isUnit_of_sub_one_mem {I : Ideal R} (hI : I ≤ Ring.jacobson R) {a : R}
    (h : a - 1 ∈ I) : IsUnit a := Ideal.isUnit_of_sub_one_mem_jacobson _ (hI h)

end Units

section Elimination

variable {R : Type u} [CommRing R]

/-- A square-zero family of matrices built from elementary ones is trivial in `K₁`. -/
theorem K1.cls_one_add {n m : ℕ} (N : (Fin n → R) →+ Matrix (Fin m) (Fin m) R)
    (h0 : ∀ c d, N c * N d = 0) (p q : Fin n → Fin m) (hpq : ∀ k, p k ≠ q k)
    (hN : ∀ k x, N (Pi.single k x) = Matrix.single (p k) (q k) x) (c : Fin n → R) :
    ∃ g : GLn R m, g.val = 1 + N c ∧ K1.cls m g = 1 := by
  have hm : ∀ c d, (1 + N c) * (1 + N d) = 1 + N (c + d) := fun c d => by
    rw [add_mul, mul_add, mul_add, h0, map_add, one_mul, mul_one, one_mul, add_zero]
    abel
  let U : Multiplicative (Fin n → R) →* GLn R m :=
    { toFun := fun c =>
        { val := 1 + N c.toAdd
          inv := 1 + N (-c.toAdd)
          val_inv := by rw [hm, add_neg_cancel, map_zero, add_zero]
          inv_val := by rw [hm, neg_add_cancel, map_zero, add_zero] }
      map_one' := Units.ext (by
        show 1 + N 0 = 1
        rw [map_zero, add_zero])
      map_mul' := fun c d => Units.ext (hm _ _).symm }
  refine ⟨U (Multiplicative.ofAdd c), rfl, ?_⟩
  let φ : (Fin n → R) →+ Additive (K1 R) := MonoidHom.toAdditiveRight ((K1.cls m).comp U)
  suffices h : φ = 0 from congrArg Additive.toMul (DFunLike.congr_fun h c)
  refine AddMonoidHom.functions_ext _ _ _ fun k x => ?_
  apply Additive.toMul.injective
  show K1.cls m (U (Multiplicative.ofAdd (Pi.single k x))) = 1
  have h : U (Multiplicative.ofAdd (Pi.single k x)) = elem (p k) (q k) (hpq k) x := by
    apply Units.ext
    show 1 + N (Pi.single k x) = 1 + Matrix.single (p k) (q k) x
    rw [hN]
  rw [h, K1.cls_elem]

/-- The matrix with last column `(c, 0)`. -/
def colN (n : ℕ) : (Fin n → R) →+ Matrix (Fin (n + 1)) (Fin (n + 1)) R where
  toFun c := Matrix.of fun i j => Fin.lastCases 0 c i * if j = Fin.last n then 1 else 0
  map_zero' := by
    ext i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  map_add' c d := by
    ext i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> by_cases h : j = Fin.last n <;> simp [h]

/-- The matrix with last row `(c, 0)`. -/
def rowN (n : ℕ) : (Fin n → R) →+ Matrix (Fin (n + 1)) (Fin (n + 1)) R where
  toFun c := Matrix.of fun i j => (if i = Fin.last n then 1 else 0) * Fin.lastCases 0 c j
  map_zero' := by
    ext i j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  map_add' c d := by
    ext i j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> by_cases h : i = Fin.last n <;> simp [h]

theorem colN_apply {n : ℕ} (c : Fin n → R) (i j : Fin (n + 1)) :
    colN n c i j = Fin.lastCases 0 c i * if j = Fin.last n then 1 else 0 := rfl

theorem rowN_apply {n : ℕ} (c : Fin n → R) (i j : Fin (n + 1)) :
    rowN n c i j = (if i = Fin.last n then 1 else 0) * Fin.lastCases 0 c j := rfl

theorem K1.cls_colN {n : ℕ} (c : Fin n → R) :
    ∃ g : GLn R (n + 1), g.val = 1 + colN n c ∧ K1.cls (n + 1) g = 1 := by
  refine K1.cls_one_add (colN n) (fun c d => ?_) Fin.castSucc (fun _ => Fin.last n)
    (fun k => (Fin.castSucc_lt_last k).ne) (fun k x => ?_) c
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [colN_apply]
  · ext i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [colN_apply]
    · by_cases h1 : k = i <;> by_cases h2 : j = Fin.last n <;>
        simp [colN_apply, h1, h2, eq_comm]

theorem K1.cls_rowN {n : ℕ} (c : Fin n → R) :
    ∃ g : GLn R (n + 1), g.val = 1 + rowN n c ∧ K1.cls (n + 1) g = 1 := by
  refine K1.cls_one_add (rowN n) (fun c d => ?_) (fun _ => Fin.last n) Fin.castSucc
    (fun k => (Fin.castSucc_lt_last k).ne') (fun k x => ?_) c
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [rowN_apply]
  · ext i j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [rowN_apply]
    · by_cases h1 : k = j <;> by_cases h2 : i = Fin.last n <;>
        simp [rowN_apply, h1, h2, eq_comm]

/-- A square matrix that is `1` modulo an ideal of the radical is invertible. -/
theorem exists_GLn {I : Ideal R} (hI : I ≤ Ring.jacobson R) {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R)
    (hD : ∀ i j, D i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ I) : ∃ g : GLn R n, g.val = D := by
  have h1 : D.map (Ideal.Quotient.mk I) = 1 := by
    ext i j
    rw [Matrix.map_apply, Ideal.Quotient.eq.2 (hD i j)]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have h2 : IsUnit D.det := isUnit_of_mk hI (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, h1, det_one]
    exact isUnit_one)
  exact ⟨Matrix.nonsingInvUnit D h2, rfl⟩

/-- An invertible matrix that is `1` modulo an ideal `I` of the radical has the class of a unit
that is `1` modulo `I`. -/
theorem K1.cls_eq_principalUnit {I : Ideal R} (hI : I ≤ Ring.jacobson R) (n : ℕ) :
    ∀ A : GLn R n, (∀ i j, A.val i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ I) →
      ∃ u ∈ principalUnits I, K1.cls n A = K1.ofUnits R u := by
  induction n with
  | zero =>
    intro A _
    refine ⟨1, one_mem _, ?_⟩
    rw [show A = 1 from Units.ext (by ext i; exact i.elim0), map_one, map_one]
  | succ n ih =>
    intro A hA
    set l := Fin.last n
    have hl : A.val l l - 1 ∈ I := by simpa using hA l l
    obtain ⟨u, hu⟩ := isUnit_of_sub_one_mem hI hl
    have hcol : ∀ i : Fin n, A.val i.castSucc l ∈ I := fun i => by
      have h := hA i.castSucc l
      rwa [Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne, sub_zero] at h
    let b : Fin n → R := fun i => A.val i.castSucc l * (u⁻¹ : Rˣ)
    let d : Fin n → R := fun j => (u⁻¹ : Rˣ) * A.val l j.castSucc
    obtain ⟨D, hD⟩ := exists_GLn hI
      (Matrix.of fun i j => A.val i.castSucc j.castSucc - b i * A.val l j.castSucc)
      (fun i j => by
        have h1 := hA i.castSucc j.castSucc
        have h2 : b i * A.val l j.castSucc ∈ I :=
          I.mul_mem_right _ (I.mul_mem_right _ (hcol i))
        have h3 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc j.castSucc =
            (1 : Matrix (Fin n) (Fin n) R) i j := by
          simp [Matrix.one_apply]
        rw [h3] at h1
        have h4 := I.sub_mem h1 h2
        rwa [sub_right_comm] at h4)
    have hDI : ∀ i j, D.val i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ I := fun i j => by
      have h1 := hA i.castSucc j.castSucc
      have h3 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc j.castSucc =
          (1 : Matrix (Fin n) (Fin n) R) i j := by
        simp [Matrix.one_apply]
      rw [h3] at h1
      have h4 := I.sub_mem h1 (I.mul_mem_right (A.val l j.castSucc)
        (I.mul_mem_right ((u⁻¹ : Rˣ) : R) (hcol i)))
      rw [hD]
      rwa [sub_right_comm] at h4
    obtain ⟨v, hv, hDv⟩ := ih D hDI
    obtain ⟨g, hg, hg1⟩ := K1.cls_colN b
    obtain ⟨g', hg', hg1'⟩ := K1.cls_rowN d
    have hle : n ≤ n + 1 := Nat.le_succ n
    let W : GLn R (n + 1) := stab hle D * diagU (n + 1) (Pi.mulSingle l u)
    have hW : ∀ i j, W.val i j =
        stabMat hle D.val i j * ((Pi.mulSingle l u : Fin (n + 1) → Rˣ) j : R) := fun i j => by
      show (stabMat hle D.val * Matrix.diagonal
        fun k => ((Pi.mulSingle l u : Fin (n + 1) → Rˣ) k : R)) i j = _
      rw [Matrix.mul_diagonal]
    have hcc : ∀ i j : Fin n, W.val i.castSucc j.castSucc = D.val i j := fun i j => by
      rw [hW, show stabMat hle D.val i.castSucc j.castSucc = D.val i j from stabMat_castLE hle _ i j,
        Pi.mulSingle_eq_of_ne (Fin.castSucc_lt_last j).ne, Units.val_one, mul_one]
    have hcl : ∀ i : Fin n, W.val i.castSucc l = 0 := fun i => by
      rw [hW, stabMat_of_col hle _ _ _ le_rfl, Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne,
        zero_mul]
    have hlc : ∀ j : Fin n, W.val l j.castSucc = 0 := fun j => by
      rw [hW, stabMat_of_row hle _ _ _ le_rfl, Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne',
        zero_mul]
    have hll : W.val l l = u := by
      rw [hW, stabMat_of_row hle _ _ _ le_rfl, Matrix.one_apply_eq, one_mul, Pi.mulSingle_eq_same]
    have key : A = g * W * g' := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, hg, hg']
      have e1 : ∀ i j, ((1 + colN n b) * W.val) i j =
          W.val i j + Fin.lastCases 0 b i * W.val l j := fun i j => by
        rw [add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
        simp [colN_apply, l]
      have e2 : ∀ (X : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j, (X * (1 + rowN n d)) i j =
          X i j + X i l * Fin.lastCases 0 d j := fun X i j => by
        rw [mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
        simp [rowN_apply, l]
      ext i j
      rw [e2, e1, e1]
      refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Fin.lastCases_last, zero_mul, mul_zero, add_zero]
        exact (hll.trans hu).symm
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, add_zero]
        rw [hlc, hll, zero_add]
        exact (u.mul_inv_cancel_left _).symm
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, add_zero]
        change A.val i.castSucc l = W.val i.castSucc l + b i * W.val l l
        rw [hcl, hll, zero_add]
        exact (u.inv_mul_cancel_right _).symm
      · simp only [Fin.lastCases_castSucc]
        have h5 : b i * (u : R) * d j = b i * A.val l j.castSucc := by
          rw [mul_assoc]
          exact congrArg (b i * ·) (u.mul_inv_cancel_left _)
        rw [hcc, hlc, hcl, hll, hD, mul_zero, add_zero, zero_add, h5]
        exact (sub_add_cancel _ _).symm
    refine ⟨v * u, mul_mem hv (mem_principalUnits.2 (by rw [hu]; exact hl)), ?_⟩
    rw [key, map_mul, map_mul, hg1, hg1', one_mul, mul_one, map_mul, K1.cls_stab, hDv, K1.cls_diagU,
      Fintype.prod_pi_mulSingle', map_mul]

end Elimination

section Quotient

variable {R : Type u} [CommRing R] {I : Ideal R}

theorem GLn.map_mk_surjective (hI : I ≤ Ring.jacobson R) (n : ℕ) :
    Function.Surjective (GLn.map (Ideal.Quotient.mk I) n) := by
  intro B
  choose f hf using fun i j => Ideal.Quotient.mk_surjective (I := I) (B.val i j)
  have h1 : (Matrix.of f).map (Ideal.Quotient.mk I) = B.val := by
    ext i j
    exact hf i j
  have h2 : IsUnit (Matrix.of f).det := isUnit_of_mk hI (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, h1]
    exact (GLn.det n B).isUnit)
  exact ⟨Matrix.nonsingInvUnit _ h2, Units.ext h1⟩

theorem GLinf.map_of {R S : Type u} [Ring R] [Ring S] (f : R →+* S) (n : ℕ) (A : GLn R n) :
    GLinf.map f (GLinf.of n A) = GLinf.of n (GLn.map f n A) := rfl

theorem GLinf.map_mk_surjective (hI : I ≤ Ring.jacobson R) :
    Function.Surjective (GLinf.map (Ideal.Quotient.mk I)) := by
  intro y
  obtain ⟨n, B, rfl⟩ := GLinf.exists_of y
  obtain ⟨A, rfl⟩ := GLn.map_mk_surjective hI n B
  exact ⟨GLinf.of n A, rfl⟩

/-- **THM-031, surjectivity.** `K₁(R) → K₁(R/I)` is onto for `I` in the Jacobson radical. -/
theorem K1.map_mk_surjective (hI : I ≤ Ring.jacobson R) :
    Function.Surjective (K1.map (Ideal.Quotient.mk I)) := by
  intro y
  obtain ⟨n, B, rfl⟩ := K1.exists_cls y
  obtain ⟨A, rfl⟩ := GLn.map_mk_surjective hI n B
  exact ⟨K1.cls n A, K1.map_cls _ _ _⟩

/-- A class of `K₁(R)` that vanishes in `K₁(R/I)` is the class of a unit in `1 + I`. -/
theorem K1.exists_principalUnit (hI : I ≤ Ring.jacobson R) (x : K1 R)
    (hx : K1.map (Ideal.Quotient.mk I) x = 1) :
    ∃ u ∈ principalUnits I, x = K1.ofUnits R u := by
  obtain ⟨y, rfl⟩ := Group.Abelianization.surjective_of _ x
  have h1 : GLinf.map (Ideal.Quotient.mk I) y ∈ commutator (GLinf (R ⧸ I)) := by
    rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker]
    exact hx
  rw [← map_commutator_of_surjective (GLinf.map_mk_surjective hI)] at h1
  obtain ⟨c, hc, hcy⟩ := h1
  have hc1 : Group.Abelianization.of c = 1 := by
    rwa [← MonoidHom.mem_ker, Group.Abelianization.ker_of]
  obtain ⟨n, A, hA⟩ := GLinf.exists_of (c⁻¹ * y)
  have h2 : GLinf.of n (GLn.map (Ideal.Quotient.mk I) n A) = GLinf.of n 1 := by
    rw [← GLinf.map_of, ← hA, map_mul, map_inv, hcy, inv_mul_cancel, map_one]
  obtain ⟨m, hnm, _, h3⟩ : ∃ m, ∃ h : n ≤ m, ∃ _ : n ≤ m,
      stab h (GLn.map (Ideal.Quotient.mk I) n A) = 1 := by
    obtain ⟨m, h, h', e⟩ := Quotient.exact h2
    exact ⟨m, h, h', e.trans (map_one _)⟩
  rw [← GLn.map_stab] at h3
  obtain ⟨u, hu, e⟩ := K1.cls_eq_principalUnit hI m (stab hnm A) (fun i j => by
    have h4 : Ideal.Quotient.mk I ((stab hnm A).val i j) =
        (1 : Matrix (Fin m) (Fin m) (R ⧸ I)) i j := by
      have h5 : (GLn.map (Ideal.Quotient.mk I) m (stab hnm A)).val =
          (1 : Matrix (Fin m) (Fin m) (R ⧸ I)) := by rw [h3]; rfl
      rw [← h5]
      rfl
    rw [← Ideal.Quotient.eq, h4]
    by_cases h : i = j <;> simp [Matrix.one_apply, h])
  refine ⟨u, hu, ?_⟩
  rw [← e, K1.cls_stab]
  show Group.Abelianization.of y = Group.Abelianization.of (GLinf.of n A)
  rw [← hA, map_mul, map_inv, hc1, inv_one, one_mul]

/-- **THM-031, kernel.** `1 + I ≃* ker (K₁(R) → K₁(R/I))` for `I` in the Jacobson radical. -/
def K1.kerEquiv (hI : I ≤ Ring.jacobson R) :
    principalUnits I ≃* (K1.map (Ideal.Quotient.mk I)).ker :=
  MulEquiv.ofBijective
    (((K1.ofUnits R).comp (principalUnits I).subtype).codRestrict _ fun u => by
      rw [MonoidHom.mem_ker]
      show K1.map _ (K1.ofUnits R u) = 1
      rw [K1.map_ofUnits, show Units.map (Ideal.Quotient.mk I).toMonoidHom (u : Rˣ) = 1 from u.2,
        map_one])
    ⟨fun u v h => by
      have h1 : K1.ofUnits R u = K1.ofUnits R v := congrArg Subtype.val h
      have h2 := congrArg (K1.det R) h1
      rw [K1.det_ofUnits, K1.det_ofUnits] at h2
      exact Subtype.ext h2,
    fun x => by
      obtain ⟨u, hu, e⟩ := K1.exists_principalUnit hI x.1 x.2
      exact ⟨⟨u, hu⟩, Subtype.ext e.symm⟩⟩

theorem K1.kerEquiv_apply (hI : I ≤ Ring.jacobson R) (u : principalUnits I) :
    (K1.kerEquiv hI u : K1 R) = K1.ofUnits R u := rfl

end Quotient

section FiniteGeneration

/-- An abelian group is finitely generated iff the kernel and the range of a homomorphism are. -/
theorem addGroup_fg_iff_ker_range {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    AddGroup.FG A ↔ AddGroup.FG f.ker ∧ AddGroup.FG f.range := by
  have key : ∀ (C : Type _) [AddCommGroup C], AddGroup.FG C ↔ IsNoetherian ℤ C := fun C _ =>
    Module.Finite.iff_addGroup_fg.symm.trans
      ⟨fun _ => inferInstance, fun _ => inferInstance⟩
  have key' : ∀ (C : Type _) [AddCommGroup C], AddGroup.FG C ↔ IsNoetherian ℤ C := fun C _ =>
    Module.Finite.iff_addGroup_fg.symm.trans
      ⟨fun _ => inferInstance, fun _ => inferInstance⟩
  rw [key A, key f.ker, key' f.range]
  constructor
  · intro h
    exact ⟨isNoetherian_of_injective f.ker.subtype.toIntLinearMap Subtype.val_injective,
      isNoetherian_of_surjective f.rangeRestrict.toIntLinearMap
        (LinearMap.range_eq_top.2 f.rangeRestrict_surjective)⟩
  · rintro ⟨h1, h2⟩
    refine isNoetherian_of_range_eq_ker f.ker.subtype.toIntLinearMap
      f.rangeRestrict.toIntLinearMap ?_
    ext a
    constructor
    · rintro ⟨x, rfl⟩
      exact Subtype.ext x.2
    · intro h
      exact ⟨⟨a, congrArg Subtype.val h⟩, rfl⟩

theorem addGroup_fg_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    AddGroup.FG A ↔ AddGroup.FG B :=
  ⟨fun _ => AddGroup.fg_of_surjective (f := e.toAddMonoidHom) e.surjective,
    fun _ => AddGroup.fg_of_surjective (f := e.symm.toAddMonoidHom) e.symm.surjective⟩

variable {R : Type u} [CommRing R]

/-- One step of the filtration: if `J² ⊆ K ⊆ J`, then `1 + J` modulo `1 + K` and `J` modulo `K`
are the same group. -/
theorem principalUnits_fg_step {J K : Ideal R} (hJ : J ≤ Ring.jacobson R) (hKJ : K ≤ J)
    (hJJ : J * J ≤ K)
    (h : AddGroup.FG (Additive (principalUnits K)) ↔ AddGroup.FG K) :
    AddGroup.FG (Additive (principalUnits J)) ↔ AddGroup.FG J := by
  let f : Additive (principalUnits J) →+ R ⧸ K :=
    { toFun := fun u => Ideal.Quotient.mk K (((u.toMul : principalUnits J) : Rˣ) - 1 : R)
      map_zero' := by simp
      map_add' := fun u v => by
        rw [← map_add, Ideal.Quotient.eq]
        have hu := mem_principalUnits.1 u.toMul.2
        have hv := mem_principalUnits.1 v.toMul.2
        have := hJJ (Ideal.mul_mem_mul hu hv)
        convert this using 1
        simp only [toMul_add, Subgroup.coe_mul, Units.val_mul]
        ring }
  let g : J →+ R ⧸ K := (Ideal.Quotient.mk K).toAddMonoidHom.comp J.subtype.toAddMonoidHom
  have hr : f.range = g.range := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨⟨_, mem_principalUnits.1 u.toMul.2⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨u, hu⟩ := isUnit_of_sub_one_mem hJ (a := 1 + (a : R)) (by simp)
      refine ⟨Additive.ofMul ⟨u, mem_principalUnits.2 (by rw [hu]; simp)⟩, ?_⟩
      show Ideal.Quotient.mk K ((u : R) - 1) = Ideal.Quotient.mk K a
      rw [hu, add_sub_cancel_left]
  have ef : f.ker ≃+ Additive (principalUnits K) :=
    { toFun := fun u => Additive.ofMul ⟨(u.1.toMul : Rˣ),
        mem_principalUnits.2 (Ideal.Quotient.eq_zero_iff_mem.1 u.2)⟩
      invFun := fun u => ⟨Additive.ofMul ⟨(u.toMul : Rˣ),
        mem_principalUnits.2 (hKJ (mem_principalUnits.1 u.toMul.2))⟩,
        Ideal.Quotient.eq_zero_iff_mem.2 (mem_principalUnits.1 u.toMul.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have eg : g.ker ≃+ K :=
    { toFun := fun a => ⟨(a.1 : R), Ideal.Quotient.eq_zero_iff_mem.1 a.2⟩
      invFun := fun a => ⟨⟨(a : R), hKJ a.2⟩, Ideal.Quotient.eq_zero_iff_mem.2 a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  rw [addGroup_fg_iff_ker_range f, addGroup_fg_iff_ker_range g, hr, addGroup_fg_congr ef,
    addGroup_fg_congr eg, h]

theorem le_jacobson_of_isNilpotent {I : Ideal R} (hI : IsNilpotent I) :
    I ≤ Ring.jacobson R := by
  obtain ⟨m, hm⟩ := hI
  refine le_trans (fun x hx => mem_nilradical.2 ⟨m, ?_⟩) (nilradical_le_jacobson R)
  have h := Ideal.pow_mem_pow hx m
  rwa [hm] at h

/-- **THM-032, units.** For `I` nilpotent, the group `1 + I` is finitely generated iff the additive
group of `I` is. -/
theorem principalUnits_fg_iff {I : Ideal R} (hI : IsNilpotent I) :
    Group.FG (principalUnits I) ↔ AddGroup.FG I := by
  obtain ⟨m, hm⟩ := id hI
  have hj := le_jacobson_of_isNilpotent hI
  have main : ∀ k, ∀ i, 1 ≤ i → i + k = m + 1 →
      (AddGroup.FG (Additive (principalUnits (I ^ i))) ↔ AddGroup.FG (I ^ i : Ideal R)) := by
    intro k
    induction k with
    | zero =>
      intro i _ hi
      have h0 : I ^ i = ⊥ := by
        rw [show i = m + 1 by omega, pow_succ, hm]
        exact Ideal.bot_mul I
      rw [h0]
      have h1 : Subsingleton (principalUnits (⊥ : Ideal R)) := ⟨fun u v => by
        have hu := mem_principalUnits.1 u.2
        have hv := mem_principalUnits.1 v.2
        rw [Ideal.mem_bot, sub_eq_zero] at hu hv
        exact Subtype.ext (Units.ext (hu.trans hv.symm))⟩
      have h2 : Finite (Additive (principalUnits (⊥ : Ideal R))) :=
        inferInstanceAs (Finite (principalUnits (⊥ : Ideal R)))
      have h3 : Finite (⊥ : Ideal R) := inferInstance
      exact ⟨fun _ => inferInstance, fun _ => inferInstance⟩
    | succ k ih =>
      intro i hi hik
      exact principalUnits_fg_step ((Ideal.pow_le_self (by omega)).trans hj)
        (Ideal.pow_le_pow_right (Nat.le_succ i))
        (by rw [← pow_add]; exact Ideal.pow_le_pow_right (by omega))
        (ih (i + 1) (by omega) (by omega))
  have h := main m 1 le_rfl (by omega)
  rw [pow_one] at h
  rw [GroupFG.iff_add_fg]
  exact h

/-- **THM-032.** For `I` nilpotent, `K₁(R)` is finitely generated iff `K₁(R/I)` and the additive
group of `I` are. -/
theorem K1.fg_iff_of_isNilpotent {I : Ideal R} (hI : IsNilpotent I) :
    Group.FG (K1 R) ↔ Group.FG (K1 (R ⧸ I)) ∧ AddGroup.FG I := by
  have hj := le_jacobson_of_isNilpotent hI
  let f := MonoidHom.toAdditive (K1.map (Ideal.Quotient.mk I))
  have hr : f.range = ⊤ := AddMonoidHom.range_eq_top.2 (K1.map_mk_surjective hj)
  have e : Additive (principalUnits I) ≃+ f.ker := MulEquiv.toAdditive (K1.kerEquiv hj)
  have e' : (⊤ : AddSubgroup (Additive (K1 (R ⧸ I)))) ≃+ Additive (K1 (R ⧸ I)) :=
    AddSubgroup.topEquiv
  rw [GroupFG.iff_add_fg, addGroup_fg_iff_ker_range f, ← addGroup_fg_congr e, hr,
    addGroup_fg_congr e', ← GroupFG.iff_add_fg, principalUnits_fg_iff hI,
    ← GroupFG.iff_add_fg, and_comm]

/-- **THM-032, noetherian rings.** `K₁(R)` is finitely generated iff `K₁` of the reduced ring
`R/nil(R)` and the additive group of the nilradical are. -/
theorem K1.fg_iff_nilradical (R : Type u) [CommRing R] [IsNoetherianRing R] :
    Group.FG (K1 R) ↔ Group.FG (K1 (R ⧸ nilradical R)) ∧ AddGroup.FG (nilradical R) :=
  K1.fg_iff_of_isNilpotent (IsNoetherianRing.isNilpotent_nilradical R)

end FiniteGeneration

end

end KTheoryLab
