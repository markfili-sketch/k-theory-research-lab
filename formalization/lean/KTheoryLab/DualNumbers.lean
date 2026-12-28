/-
K-Theory Research Lab — THM-029: functoriality of `K₁`, and `K₁` of the dual numbers.

* `K1.map f : K₁(R) →* K₁(S)` for a ring homomorphism `f`, with `K1.map_id`, `K1.map_comp`;
* `K1.dualEquiv S : K₁(S[ε]) ≃* K₁(S) × S` for a commutative ring `S` (additive group of `S`),
  the first coordinate induced by `ε ↦ 0`, the second the logarithmic derivative of `det`.
-/
import KTheoryLab.K1
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.LinearCombination

universe u

namespace KTheoryLab

open Matrix TrivSqZeroExt
open scoped DualNumber Polynomial

noncomputable section

section Functoriality

variable {R S T : Type u} [Ring R] [Ring S] [Ring T]

/-- `GLₙ(R) →* GLₙ(S)`, entrywise. -/
def GLn.map (f : R →+* S) (n : ℕ) : GLn R n →* GLn S n :=
  Units.map (f.mapMatrix : Matrix (Fin n) (Fin n) R →+* Matrix (Fin n) (Fin n) S).toMonoidHom

theorem GLn.coe_map (f : R →+* S) {n : ℕ} (A : GLn R n) :
    (GLn.map f n A : GLn S n).val = A.val.map f := rfl

theorem GLn.map_stab (f : R →+* S) {n m : ℕ} (h : n ≤ m) (A : GLn R n) :
    GLn.map f m (stab h A) = stab h (GLn.map f n A) := by
  apply Units.ext
  show f.mapMatrix (stabMat h A.val) = stabMat h (f.mapMatrix A.val)
  have h1 : f.mapMatrix (1 : Matrix (Fin m) (Fin m) R) = 1 := map_one _
  have h2 : (incl R h).map f = incl S h := by
    ext i j; simp only [incl, Matrix.map_apply, Matrix.of_apply]; split <;> simp
  have h3 : (proj R h).map f = proj S h := by
    ext i j; simp only [proj, Matrix.map_apply, Matrix.of_apply]; split <;> simp
  rw [stabMat_apply, stabMat_apply, map_add, h1]
  simp only [RingHom.mapMatrix_apply, Matrix.map_mul, h2, h3]
  congr 3
  exact (map_sub f.mapMatrix A.val 1).trans (by rw [map_one]; rfl)

/-- `GL(R) →* GL(S)`. -/
def GLinf.map (f : R →+* S) : GLinf R →* GLinf S where
  toFun := DirectLimit.lift _ (fun n A => GLinf.of n (GLn.map f n A))
    (fun _ _ h A => by rw [GLn.map_stab, GLinf.of_stab])
  map_one' := by
    rw [DirectLimit.one_def 0]
    exact map_one ((GLinf.of 0).comp (GLn.map f 0))
  map_mul' x y := by
    obtain ⟨n, A, B, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ _ x y
    rw [DirectLimit.mul_def n A B]
    exact map_mul ((GLinf.of n).comp (GLn.map f n)) A B

/-- `K₁` is a functor on rings: the map induced by a ring homomorphism. -/
def K1.map (f : R →+* S) : K1 R →* K1 S :=
  Group.Abelianization.lift (Group.Abelianization.of.comp (GLinf.map f))

theorem K1.map_cls (f : R →+* S) (n : ℕ) (A : GLn R n) :
    K1.map f (K1.cls n A) = K1.cls n (GLn.map f n A) :=
  Group.Abelianization.lift_apply_of _ _

theorem K1.map_id (x : K1 R) : K1.map (RingHom.id R) x = x := by
  obtain ⟨n, A, rfl⟩ := K1.exists_cls x
  rw [K1.map_cls]
  rfl

theorem K1.map_comp (g : S →+* T) (f : R →+* S) (x : K1 R) :
    K1.map (g.comp f) x = K1.map g (K1.map f x) := by
  obtain ⟨n, A, rfl⟩ := K1.exists_cls x
  rw [K1.map_cls, K1.map_cls, K1.map_cls]
  rfl

end Functoriality

section Det

variable {R S : Type u} [CommRing R] [CommRing S]

theorem K1.det_map (f : R →+* S) (x : K1 R) :
    K1.det S (K1.map f x) = Units.map f.toMonoidHom (K1.det R x) := by
  obtain ⟨n, A, rfl⟩ := K1.exists_cls x
  rw [K1.map_cls, K1.det_cls, K1.det_cls]
  apply Units.ext
  show (f.mapMatrix A.val).det = f A.val.det
  exact (RingHom.map_det f A.val).symm

theorem K1.map_ofUnits (f : R →+* S) (a : Rˣ) :
    K1.map f (K1.ofUnits R a) = K1.ofUnits S (Units.map f.toMonoidHom a) := by
  show K1.map f (K1.cls 1 _) = K1.cls 1 _
  rw [K1.map_cls]
  congr 1
  apply Units.ext
  ext i j
  show f (Matrix.scalar (Fin 1) (a : R) i j) = Matrix.scalar (Fin 1) (f a) i j
  simp [Subsingleton.elim i j]

end Det

section Dual

variable {S : Type u} [CommRing S]

theorem map_inr_mul_map_inr {n : ℕ} (M N : Matrix (Fin n) (Fin n) S) :
    (M.map inr * N.map inr : Matrix (Fin n) (Fin n) S[ε]) = 0 := by
  ext i j : 1
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ => inr_mul_inr S (M i k) (N k j)

theorem map_inr_add {n : ℕ} (M N : Matrix (Fin n) (Fin n) S) :
    ((M + N).map inr : Matrix (Fin n) (Fin n) S[ε]) = M.map inr + N.map inr :=
  Matrix.map_add _ (inr_add S) M N

theorem one_add_inr_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) S) :
    (1 + M.map inr) * (1 + N.map inr) =
      (1 + (M + N).map inr : Matrix (Fin n) (Fin n) S[ε]) := by
  rw [add_mul, mul_add, mul_add, map_inr_mul_map_inr, map_inr_add, one_mul, mul_one, one_mul,
    add_zero]
  abel

theorem map_inr_zero (n : ℕ) :
    ((0 : Matrix (Fin n) (Fin n) S).map inr : Matrix (Fin n) (Fin n) S[ε]) = 0 :=
  Matrix.map_zero _ (inr_zero S)

/-- `1 + ε M` in `GLₙ(S[ε])`, for any matrix `M` over `S`; additive in `M`. -/
def unip (n : ℕ) : Multiplicative (Matrix (Fin n) (Fin n) S) →* GLn S[ε] n where
  toFun M :=
    { val := 1 + (Multiplicative.toAdd M).map inr
      inv := 1 + (-Multiplicative.toAdd M).map inr
      val_inv := by rw [one_add_inr_mul, add_neg_cancel, map_inr_zero, add_zero]
      inv_val := by rw [one_add_inr_mul, neg_add_cancel, map_inr_zero, add_zero] }
  map_one' := Units.ext (by
    show 1 + (0 : Matrix (Fin n) (Fin n) S).map inr = 1
    rw [map_inr_zero, add_zero])
  map_mul' M N := Units.ext (one_add_inr_mul _ _).symm

/-- The unit `1 + s ε`. -/
def dualUnit : Multiplicative S →* S[ε]ˣ where
  toFun s :=
    { val := 1 + inr (Multiplicative.toAdd s)
      inv := 1 + inr (-Multiplicative.toAdd s)
      val_inv := by ext <;> simp
      inv_val := by ext <;> simp }
  map_one' := by apply Units.ext; ext <;> simp
  map_mul' s t := by apply Units.ext; ext <;> simp [add_comm]

/-- The logarithmic derivative `a + b ε ↦ b / a`. -/
def dlog : S[ε]ˣ →* Multiplicative S where
  toFun u := Multiplicative.ofAdd (snd u.val * fst u.inv)
  map_one' := by simp
  map_mul' u v := by
    have hu : fst u.val * fst u.inv = 1 := by rw [← fst_mul, u.val_inv, fst_one]
    have hv : fst v.val * fst v.inv = 1 := by rw [← fst_mul, v.val_inv, fst_one]
    have e : (u * v).inv = v.inv * u.inv := rfl
    rw [← ofAdd_add, e, Units.val_mul, snd_mul, fst_mul]
    congr 1
    simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    linear_combination (snd v.val * fst v.inv) * hu + (snd u.val * fst u.inv) * hv

/-- `dlog (a + b ε) = b / a`. -/
theorem dlog_mul_fst (v : S[ε]ˣ) : (dlog v).toAdd * fst v.val = snd v.val := by
  have h : fst v.inv * fst v.val = 1 := by
    rw [← TrivSqZeroExt.fst_mul, v.inv_val, TrivSqZeroExt.fst_one]
  show snd v.val * fst v.inv * fst v.val = snd v.val
  rw [mul_assoc, h, mul_one]

theorem dlog_dualUnit (s : Multiplicative S) : dlog (dualUnit s) = s := by
  simp [dlog, dualUnit]

theorem dlog_inl (a : Sˣ) : dlog (Units.map (inlHom S S).toMonoidHom a) = 1 := by
  simp [dlog, inlHom]

/-- In `K₁(S[ε])` the class of `1 + ε M` is that of the unit `1 + ε tr M`. -/
theorem K1.cls_unip (n : ℕ) (M : Matrix (Fin n) (Fin n) S) :
    K1.cls n (unip n (Multiplicative.ofAdd M)) =
      K1.ofUnits S[ε] (dualUnit (Multiplicative.ofAdd M.trace)) := by
  let φ : Matrix (Fin n) (Fin n) S →+ Additive (K1 S[ε]) :=
    MonoidHom.toAdditiveRight ((K1.cls n).comp (unip n))
  let ψ : Matrix (Fin n) (Fin n) S →+ Additive (K1 S[ε]) :=
    (MonoidHom.toAdditiveRight ((K1.ofUnits S[ε]).comp dualUnit)).comp
      (Matrix.traceAddMonoidHom (Fin n) S)
  suffices h : φ = ψ from congrArg Additive.toMul (DFunLike.congr_fun h M)
  apply Matrix.ext_addMonoidHom
  intro i j
  ext c
  apply Additive.toMul.injective
  show K1.cls n (unip n (Multiplicative.ofAdd (Matrix.single i j c))) =
    K1.ofUnits S[ε] (dualUnit (Multiplicative.ofAdd (Matrix.single i j c).trace))
  by_cases hij : i = j
  · subst hij
    have h : unip n (Multiplicative.ofAdd (Matrix.single i i c)) =
        diagU n (Pi.mulSingle i (dualUnit (Multiplicative.ofAdd c))) := by
      apply Units.ext
      ext a b : 1
      show (1 + (Matrix.single i i c).map inr : Matrix (Fin n) (Fin n) S[ε]) a b =
        Matrix.diagonal _ a b
      by_cases hab : a = b
      · subst hab
        by_cases hai : i = a
        · subst hai; simp [dualUnit]
        · simp [hai, Ne.symm hai]
      · have : ¬(i = a ∧ i = b) := fun h => hab (h.1.symm.trans h.2)
        simp [hab, this]
    rw [h, K1.cls_diagU, Fintype.prod_pi_mulSingle', Matrix.trace_single_eq_same]
  · have h : unip n (Multiplicative.ofAdd (Matrix.single i j c)) = elem i j hij (inr c) := by
      apply Units.ext
      show 1 + (Matrix.single i j c).map inr = 1 + Matrix.single i j (inr c)
      rw [show (Matrix.single i j c).map inr = Matrix.single i j (inr c : S[ε]) from
        Matrix.map_single i j c (inrHom S S)]
    rw [h, K1.cls_elem, Matrix.trace_single_eq_of_ne _ _ _ hij, ofAdd_zero, map_one, map_one]

/-- An invertible matrix over `S[ε]` that is `1` modulo `ε` is `1 + ε M`. -/
theorem eq_unip {n : ℕ} (B : GLn S[ε] n) (h : GLn.map (fstHom S S S).toRingHom n B = (1 : GLn S n)) :
    ∃ M : Matrix (Fin n) (Fin n) S, B = unip n (Multiplicative.ofAdd M) := by
  refine ⟨B.val.map snd, Units.ext ?_⟩
  have h' : ∀ i j, fst (B.val i j) = (1 : Matrix (Fin n) (Fin n) S) i j := fun i j => by
    have h1 : (GLn.map (fstHom S S S).toRingHom n B).val = (1 : Matrix (Fin n) (Fin n) S) := by
      rw [h]; rfl
    rw [← h1]; rfl
  ext i j
  · show fst (B.val i j) = fst ((1 : Matrix (Fin n) (Fin n) S[ε]) i j + inr (snd (B.val i j)))
    rw [h']
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · show snd (B.val i j) = snd ((1 : Matrix (Fin n) (Fin n) S[ε]) i j + inr (snd (B.val i j)))
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

variable (S)

/-- `K₁(S[ε]) → K₁(S)`, `ε ↦ 0`. -/
def K1.dualFst : K1 S[ε] →* K1 S := K1.map (fstHom S S S).toRingHom

/-- `K₁(S) → K₁(S[ε])`, induced by the inclusion. -/
def K1.dualInl : K1 S →* K1 S[ε] := K1.map (inlHom S S)

theorem K1.dualFst_dualInl (y : K1 S) : K1.dualFst S (K1.dualInl S y) = y := by
  rw [K1.dualFst, K1.dualInl, ← K1.map_comp]
  exact K1.map_id y

variable {S} in
/-- A class that vanishes for `ε = 0` is the class of a unit `1 + s ε`. -/
theorem K1.eq_dualUnit (x : K1 S[ε]) (h : K1.dualFst S x = 1) :
    ∃ s : Multiplicative S, x = K1.ofUnits S[ε] (dualUnit s) := by
  obtain ⟨n, A, rfl⟩ := K1.exists_cls x
  let f := (fstHom S S S).toRingHom
  let A₀ : GLn S[ε] n := GLn.map (inlHom S S) n (GLn.map f n A)
  have h0 : GLn.map f n A₀ = GLn.map f n A := Units.ext rfl
  have hA₀ : K1.cls n A₀ = 1 := by
    show K1.cls n (GLn.map (inlHom S S) n (GLn.map f n A)) = 1
    rw [← K1.map_cls, ← K1.map_cls]
    exact (congrArg (K1.map (inlHom S S)) h).trans (map_one _)
  obtain ⟨M, hM⟩ := eq_unip (A * A₀⁻¹) (by
    show GLn.map f n (A * A₀⁻¹) = 1
    rw [map_mul, map_inv, h0, mul_inv_cancel])
  refine ⟨Multiplicative.ofAdd M.trace, ?_⟩
  rw [← K1.cls_unip, ← hM, map_mul, map_inv, hA₀, inv_one, mul_one]

/-- **THM-029.** `K₁(S[ε]) ≃* K₁(S) × S` for a commutative ring `S`. -/
def K1.dualEquiv : K1 S[ε] ≃* K1 S × Multiplicative S where
  toFun x := (K1.dualFst S x, dlog (K1.det S[ε] x))
  invFun p := K1.dualInl S p.1 * K1.ofUnits S[ε] (dualUnit p.2)
  left_inv x := by
    have hd : ∀ y : K1 S, dlog (K1.det S[ε] (K1.dualInl S y)) = 1 := fun y => by
      rw [K1.dualInl, K1.det_map, dlog_inl]
    obtain ⟨s, hs⟩ := K1.eq_dualUnit (x * (K1.dualInl S (K1.dualFst S x))⁻¹)
      (by rw [map_mul, map_inv, K1.dualFst_dualInl, mul_inv_cancel])
    have hx : x = K1.dualInl S (K1.dualFst S x) * K1.ofUnits S[ε] (dualUnit s) := by
      rw [← hs, mul_comm x, mul_inv_cancel_left]
    have ht : dlog (K1.det S[ε] x) = s := by
      conv_lhs => rw [hx]
      rw [map_mul, map_mul, hd, one_mul, K1.det_ofUnits, dlog_dualUnit]
    show K1.dualInl S (K1.dualFst S x) * K1.ofUnits S[ε] (dualUnit (dlog (K1.det S[ε] x))) = x
    rw [ht, ← hx]
  right_inv p := by
    have h1 : K1.dualFst S (K1.ofUnits S[ε] (dualUnit p.2)) = 1 := by
      rw [K1.dualFst, K1.map_ofUnits]
      have : Units.map (fstHom S S S).toRingHom.toMonoidHom (dualUnit p.2) = 1 :=
        Units.ext (by
          show fst ((1 : S[ε]) + inr (Multiplicative.toAdd p.2)) = 1
          simp)
      rw [this, map_one]
    refine Prod.ext ?_ ?_
    · show K1.dualFst S (_ * _) = _
      rw [map_mul, h1, mul_one, K1.dualFst_dualInl]
    · show dlog (K1.det S[ε] (_ * _)) = _
      rw [map_mul, map_mul, K1.dualInl, K1.det_map, dlog_inl, one_mul, K1.det_ofUnits,
        dlog_dualUnit]
  map_mul' x y := by simp only [map_mul, Prod.mk_mul_mk]

theorem K1.dualEquiv_fst (x : K1 S[ε]) :
    (K1.dualEquiv S x).1 = K1.map (fstHom S S S).toRingHom x := rfl

/-- The second coordinate is `dlog` of the determinant. -/
theorem K1.dualEquiv_snd (x : K1 S[ε]) :
    (K1.dualEquiv S x).2 = dlog (K1.det S[ε] x) := rfl

/-- The inverse is `(y, s) ↦ ι(y) [1 + s ε]`. -/
theorem K1.dualEquiv_symm_apply (p : K1 S × Multiplicative S) :
    (K1.dualEquiv S).symm p = K1.dualInl S p.1 * K1.ofUnits S[ε] (dualUnit p.2) := rfl

theorem K1.dualEquiv_ofUnits (s : S) :
    K1.dualEquiv S (K1.ofUnits S[ε] (dualUnit (Multiplicative.ofAdd s))) =
      (1, Multiplicative.ofAdd s) := by
  have h := (K1.dualEquiv S).apply_symm_apply (1, Multiplicative.ofAdd s)
  rwa [show (K1.dualEquiv S).symm (1, Multiplicative.ofAdd s) =
    K1.dualInl S 1 * K1.ofUnits S[ε] (dualUnit (Multiplicative.ofAdd s)) from rfl,
    map_one, one_mul] at h

end Dual

end

end KTheoryLab
