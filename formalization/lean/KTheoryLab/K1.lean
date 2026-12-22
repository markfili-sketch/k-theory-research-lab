/-
K-Theory Research Lab — THM-012: `K₁` of a ring and `K₁(F) ≅ Fˣ` for a field.

* `GLn R n`: invertible `n × n` matrices over an arbitrary ring (units of the matrix ring);
* `stab h : GLₙ(R) →* GLₘ(R)` for `n ≤ m`, `A ↦ diag(A, 1)`, written `1 + E (A - 1) Eᵀ`
  (entries: `stabMat_castLE`, `stabMat_of_row`, `stabMat_of_col`);
* `GLinf R`: the direct limit of the `GLₙ(R)`; `K1 R` its abelianization (DEF-006);
* `K1.det : K₁(R) →* Rˣ` for a commutative ring, and `K1.equivUnits : K₁(F) ≃* Fˣ` for a field.

For the field case we use Mathlib's reduction of a matrix to a diagonal one by transvections,
the commutator identity LEM-003, and conjugation by permutation matrices to move the entries of a
diagonal matrix to the first place.
-/
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

universe u

namespace KTheoryLab

open Matrix
open scoped commutatorElement

noncomputable section

section Stabilization

variable (R : Type u) [Ring R]

/-- `GLₙ(R)` for an arbitrary ring. -/
abbrev GLn (n : ℕ) : Type u := (Matrix (Fin n) (Fin n) R)ˣ

variable {R}

/-- The `m × n` matrix of the inclusion of the first `n` coordinates. -/
def incl (R : Type u) [Ring R] {n m : ℕ} (h : n ≤ m) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j => if i = Fin.castLE h j then 1 else 0

/-- Its transpose, the projection to the first `n` coordinates. -/
def proj (R : Type u) [Ring R] {n m : ℕ} (h : n ≤ m) : Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i j => if Fin.castLE h i = j then 1 else 0

theorem proj_mul_incl {n m : ℕ} (h : n ≤ m) : proj R h * incl R h = 1 := by
  ext i j
  simp [proj, incl, Matrix.mul_apply, Matrix.one_apply]

theorem incl_mul_incl {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) :
    incl R h' * incl R h = incl R (h.trans h') := by
  ext i j
  simp [incl, Matrix.mul_apply]

theorem proj_mul_proj {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) :
    proj R h * proj R h' = proj R (h.trans h') := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE h i)]
  · simp [proj]
  · intro x _ hx
    simp [proj, hx.symm]
  · simp

/-- `A ↦ diag(A, 1)` on matrices. -/
def stabMat {n m : ℕ} (h : n ≤ m) : Matrix (Fin n) (Fin n) R →* Matrix (Fin m) (Fin m) R where
  toFun A := 1 + incl R h * (A - 1) * proj R h
  map_one' := by simp
  map_mul' A B := by
    have key : incl R h * (A - 1) * proj R h * (incl R h * (B - 1) * proj R h) =
        incl R h * ((A - 1) * (B - 1)) * proj R h := by
      calc _ = incl R h * (A - 1) * (proj R h * incl R h) * (B - 1) * proj R h := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [proj_mul_incl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have e : A * B - 1 = (A - 1) + (B - 1) + (A - 1) * (B - 1) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one]
      abel
    rw [add_mul, mul_add, mul_add, key, e]
    simp only [Matrix.mul_add, Matrix.add_mul, one_mul, mul_one]
    abel

theorem stabMat_apply {n m : ℕ} (h : n ≤ m) (A : Matrix (Fin n) (Fin n) R) :
    stabMat h A = 1 + incl R h * (A - 1) * proj R h := rfl

/-- The upper left block of `stabMat h A` is `A`. -/
theorem stabMat_castLE {n m : ℕ} (h : n ≤ m) (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    stabMat h A (Fin.castLE h i) (Fin.castLE h j) = A i j := by
  have h1 : proj R h * (incl R h * (A - 1) * proj R h) * incl R h =
      (proj R h * incl R h) * (A - 1) * (proj R h * incl R h) := by
    simp only [Matrix.mul_assoc]
  have h2 : proj R h * stabMat h A * incl R h = A := by
    rw [stabMat_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, proj_mul_incl, h1,
      proj_mul_incl]
    simp
  conv_rhs => rw [← h2]
  simp [Matrix.mul_apply, proj, incl]

/-- The rows of `stabMat h A` outside the block are those of the identity. -/
theorem stabMat_of_row {n m : ℕ} (h : n ≤ m) (A : Matrix (Fin n) (Fin n) R) (i j : Fin m)
    (hi : n ≤ i) : stabMat h A i j = (1 : Matrix (Fin m) (Fin m) R) i j := by
  have h0 : ∀ k, incl R h i k = 0 := fun k => if_neg fun e => by
    have := congrArg Fin.val e
    simp at this
    omega
  rw [stabMat_apply, Matrix.add_apply, Matrix.mul_assoc, Matrix.mul_apply]
  simp [h0]

/-- The columns of `stabMat h A` outside the block are those of the identity. -/
theorem stabMat_of_col {n m : ℕ} (h : n ≤ m) (A : Matrix (Fin n) (Fin n) R) (i j : Fin m)
    (hj : n ≤ j) : stabMat h A i j = (1 : Matrix (Fin m) (Fin m) R) i j := by
  have h0 : ∀ k, proj R h k j = 0 := fun k => if_neg fun e => by
    have := congrArg Fin.val e
    simp at this
    omega
  rw [stabMat_apply, Matrix.add_apply, Matrix.mul_apply]
  simp [h0]

theorem stabMat_self {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : stabMat le_rfl A = A := by
  have h1 : incl R (le_refl n) = 1 := by ext i j; simp [incl, Matrix.one_apply]
  have h2 : proj R (le_refl n) = 1 := by ext i j; simp [proj, Matrix.one_apply]
  rw [stabMat_apply, h1, h2]
  simp

theorem stabMat_stabMat {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) (A : Matrix (Fin n) (Fin n) R) :
    stabMat h' (stabMat h A) = stabMat (h.trans h') A := by
  simp only [stabMat_apply, add_sub_cancel_left]
  rw [← incl_mul_incl h h', ← proj_mul_proj h h']
  simp only [Matrix.mul_assoc]

/-- `E Eᵢⱼ(c) Eᵀ = E_{ιi,ιj}(c)`. -/
theorem incl_single_proj {n m : ℕ} (h : n ≤ m) (i j : Fin n) (c : R) :
    incl R h * Matrix.single i j c * proj R h =
      Matrix.single (Fin.castLE h i) (Fin.castLE h j) c := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same]
    simp only [incl, proj, Matrix.of_apply, Matrix.single_apply]
    by_cases h1 : a = Fin.castLE h i <;> by_cases h2 : Fin.castLE h j = b <;>
      simp [h1, h2, eq_comm]
  · intro x _ hx
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hx, zero_mul]
  · simp

/-- The stabilization homomorphism `GLₙ(R) →* GLₘ(R)`. -/
def stab {n m : ℕ} (h : n ≤ m) : GLn R n →* GLn R m := Units.map (stabMat h)

theorem coe_stab {n m : ℕ} (h : n ≤ m) (A : GLn R n) :
    ((stab h A : GLn R m) : Matrix (Fin m) (Fin m) R) = stabMat h A.val := rfl

theorem stab_self {n : ℕ} (A : GLn R n) : stab le_rfl A = A :=
  Units.ext (by rw [coe_stab, stabMat_self])

theorem stab_stab {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) (A : GLn R n) :
    stab h' (stab h A) = stab (h.trans h') A :=
  Units.ext (by rw [coe_stab, coe_stab, coe_stab, stabMat_stabMat])

instance : DirectedSystem (GLn R) (fun _ _ h => ⇑(stab (R := R) h)) where
  map_self _ A := stab_self A
  map_map _ _ _ h h' A := stab_stab h h' A

variable (R)

/-- `GL(R) = colimₙ GLₙ(R)`. -/
abbrev GLinf : Type u := DirectLimit (GLn R) (fun _ _ h => stab (R := R) h)

/-- **DEF-006.** `K₁(R) = GL(R)^{ab}`. -/
abbrev K1 : Type u := Group.Abelianization (GLinf R)

variable {R}

/-- The map `GLₙ(R) →* GL(R)`. -/
def GLinf.of (n : ℕ) : GLn R n →* GLinf R where
  toFun A := ⟦⟨n, A⟩⟧
  map_one' := (DirectLimit.one_def n).symm
  map_mul' A B := (DirectLimit.mul_def n A B).symm

theorem GLinf.of_stab {n m : ℕ} (h : n ≤ m) (A : GLn R n) :
    GLinf.of m (stab h A) = GLinf.of n A :=
  (DirectLimit.eq_of_le (f := fun _ _ h => stab (R := R) h) ⟨n, A⟩ m h).symm

theorem GLinf.exists_of (x : GLinf R) : ∃ n A, x = GLinf.of n A :=
  DirectLimit.exists_eq_mk _ x

/-- The class in `K₁(R)` of an invertible `n × n` matrix. -/
def K1.cls (n : ℕ) : GLn R n →* K1 R := Group.Abelianization.of.comp (GLinf.of n)

theorem K1.cls_stab {n m : ℕ} (h : n ≤ m) (A : GLn R n) : K1.cls m (stab h A) = K1.cls n A :=
  congrArg Group.Abelianization.of (GLinf.of_stab h A)

theorem K1.exists_cls (x : K1 R) : ∃ n A, x = K1.cls n A := by
  obtain ⟨y, rfl⟩ := Group.Abelianization.surjective_of _ x
  obtain ⟨n, A, rfl⟩ := GLinf.exists_of y
  exact ⟨n, A, rfl⟩

end Stabilization

section Elementary

variable {R : Type u} [Ring R]

/-- The elementary matrix `eᵢⱼ(c) = 1 + c Eᵢⱼ` as an element of `GLₙ(R)`, `i ≠ j`. -/
def elem {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : R) : GLn R n where
  val := 1 + Matrix.single i j c
  inv := 1 + Matrix.single i j (-c)
  val_inv := by
    rw [add_mul, mul_add, mul_add, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, one_mul,
      mul_one, one_mul, add_zero, add_assoc, ← Matrix.single_add, neg_add_cancel,
      Matrix.single_zero, add_zero]
  inv_val := by
    rw [add_mul, mul_add, mul_add, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, one_mul,
      mul_one, one_mul, add_zero, add_assoc, ← Matrix.single_add, add_neg_cancel,
      Matrix.single_zero, add_zero]

theorem stab_elem {n m : ℕ} (h : n ≤ m) (i j : Fin n) (hij : i ≠ j) (c : R) :
    stab h (elem i j hij c) =
      elem (Fin.castLE h i) (Fin.castLE h j) (fun e => hij (Fin.castLE_injective h e)) c := by
  apply Units.ext
  show stabMat h (1 + Matrix.single i j c) = 1 + _
  rw [stabMat_apply, add_sub_cancel_left, incl_single_proj]

/-- **LEM-003.** `eᵢⱼ(c) = [eᵢₖ(c), eₖⱼ(1)]` for distinct `i, j, k`, any ring. -/
theorem elem_eq_commutator {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j)
    (c : R) : elem i j hij c = ⁅elem i k hik c, elem k j hkj 1⁆ := by
  rw [commutatorElement_def, eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
  apply Units.ext
  simp only [Units.val_mul, elem, add_mul, mul_add, one_mul, mul_one,
    Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ hkj.symm, add_zero]
  abel

/-- Elementary matrices are trivial in `K₁`. -/
theorem K1.cls_elem {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : R) : K1.cls n (elem i j hij c) = 1 := by
  have h : n ≤ n + 1 := Nat.le_succ n
  have hi : Fin.castLE h i ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
  have hj : Fin.last n ≠ Fin.castLE h j := (Fin.castSucc_lt_last j).ne'
  rw [← K1.cls_stab h, stab_elem, elem_eq_commutator _ _ (Fin.last n) _ hi hj,
    map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

end Elementary

section Det

variable {R : Type u} [CommRing R]

theorem det_stabMat {n m : ℕ} (h : n ≤ m) (A : Matrix (Fin n) (Fin n) R) :
    (stabMat h A).det = A.det := by
  rw [stabMat_apply, Matrix.det_one_add_mul_comm, ← Matrix.mul_assoc, proj_mul_incl, one_mul,
    add_sub_cancel]

/-- `det : GLₙ(R) →* Rˣ`. -/
def GLn.det (n : ℕ) : GLn R n →* Rˣ := Units.map Matrix.detMonoidHom

theorem GLn.coe_det {n : ℕ} (A : GLn R n) : ((GLn.det n A : Rˣ) : R) = A.val.det := rfl

theorem GLn.det_stab {n m : ℕ} (h : n ≤ m) (A : GLn R n) :
    GLn.det m (stab h A) = GLn.det n A :=
  Units.ext (by rw [GLn.coe_det, GLn.coe_det, coe_stab, det_stabMat])

variable (R) in
/-- `det : GL(R) →* Rˣ`. -/
def GLinf.det : GLinf R →* Rˣ where
  toFun := DirectLimit.lift _ (fun n A => GLn.det n A) (fun _ _ h A => (GLn.det_stab h A).symm)
  map_one' := by
    rw [DirectLimit.one_def 0]
    exact map_one (GLn.det 0)
  map_mul' x y := by
    obtain ⟨n, A, B, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ _ x y
    rw [DirectLimit.mul_def n A B]
    exact map_mul (GLn.det n) A B

variable (R) in
/-- `det : K₁(R) →* Rˣ`, for a commutative ring. -/
def K1.det : K1 R →* Rˣ := Group.Abelianization.lift (GLinf.det R)

theorem K1.det_cls (n : ℕ) (A : GLn R n) : K1.det R (K1.cls n A) = GLn.det n A :=
  Group.Abelianization.lift_apply_of _ _

variable (R) in
/-- `Rˣ = GL₁(R) →* K₁(R)`. -/
def K1.ofUnits : Rˣ →* K1 R := (K1.cls 1).comp (Units.map (Matrix.scalar (Fin 1)).toMonoidHom)

/-- `det` splits `Rˣ → K₁(R)`, for every commutative ring. -/
theorem K1.det_ofUnits (a : Rˣ) : K1.det R (K1.ofUnits R a) = a := by
  apply Units.ext
  show ((K1.det R (K1.cls 1 _) : Rˣ) : R) = a
  rw [K1.det_cls]
  show Matrix.det (Matrix.scalar (Fin 1) (a : R)) = a
  simp

end Det

section Field

variable {R : Type u} [CommRing R]

/-- Diagonal matrices with unit entries. -/
def diagU (n : ℕ) : (Fin n → Rˣ) →* GLn R n where
  toFun d :=
    { val := Matrix.diagonal fun i => (d i : R)
      inv := Matrix.diagonal fun i => ((d i)⁻¹ : Rˣ)
      val_inv := by simp [Matrix.diagonal_mul_diagonal]
      inv_val := by simp [Matrix.diagonal_mul_diagonal] }
  map_one' := Units.ext (by simp)
  map_mul' d d' := Units.ext (by simp [Matrix.diagonal_mul_diagonal])

/-- Permutation matrices. -/
def permU {n : ℕ} (σ : Equiv.Perm (Fin n)) : GLn R n where
  val := Matrix.of fun i j => if σ i = j then 1 else 0
  inv := Matrix.of fun i j => if i = σ j then 1 else 0
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · simp [Matrix.one_apply]
    · intro k _ hk
      simp [hk.symm]
    · simp
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm i)]
    · simp [Matrix.one_apply]
    · intro k _ hk
      have : i ≠ σ k := fun e => hk (by rw [e, σ.symm_apply_apply])
      simp [this]
    · simp

/-- Conjugation by a permutation matrix permutes the diagonal. -/
theorem permU_conj {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n → Rˣ) :
    permU σ * diagU n d = diagU n (d ∘ σ) * permU σ := by
  apply Units.ext
  ext i j
  simp only [Units.val_mul, permU, diagU, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Function.comp_apply, Matrix.of_apply]
  by_cases h : σ i = j
  · simp [h]
  · simp [h]

theorem K1.cls_diagU_comp {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n → Rˣ) :
    K1.cls n (diagU n (d ∘ σ)) = K1.cls n (diagU n d) := by
  have h := congrArg (K1.cls n) (permU_conj (R := R) σ d)
  rw [map_mul, map_mul, mul_comm] at h
  exact (mul_right_cancel h).symm

theorem stab_scalar {n : ℕ} (a : Rˣ) :
    stab (Nat.succ_le_succ (Nat.zero_le n))
      (Units.map (Matrix.scalar (Fin 1)).toMonoidHom a : GLn R 1) =
      diagU (n + 1) (Pi.mulSingle 0 a) := by
  apply Units.ext
  show stabMat _ (Matrix.scalar (Fin 1) (a : R)) = Matrix.diagonal _
  have h1 : Matrix.scalar (Fin 1) (a : R) - 1 = Matrix.single 0 0 ((a : R) - 1) := by
    ext i j
    simp [Subsingleton.elim i 0, Subsingleton.elim j 0]
  rw [stabMat_apply, h1, incl_single_proj]
  ext i j
  have h0 : Fin.castLE (Nat.succ_le_succ (Nat.zero_le n)) (0 : Fin 1) = 0 := rfl
  rw [h0]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = 0
    · subst hi; simp
    · simp [Matrix.single_apply, hi, Ne.symm hi]
  · by_cases hi : 0 = i
    · subst hi; simp [Matrix.single_apply, Matrix.one_apply, hij]
    · simp [Matrix.single_apply, Matrix.one_apply, hij, hi]

/-- `[diag(d)] = ∏ dᵢ` in `K₁(R)`, for units `dᵢ` of a commutative ring. -/
theorem K1.cls_diagU (n : ℕ) (d : Fin n → Rˣ) :
    K1.cls n (diagU n d) = K1.ofUnits R (∏ i, d i) := by
  have single : ∀ (i : Fin n) (a : Rˣ),
      K1.cls n (diagU n (Pi.mulSingle i a)) = K1.ofUnits R a := by
    intro i a
    cases n with
    | zero => exact i.elim0
    | succ n =>
      have h : (Pi.mulSingle i a : Fin (n + 1) → Rˣ) =
          (Pi.mulSingle 0 a : Fin (n + 1) → Rˣ) ∘ Equiv.swap 0 i := by
        funext k
        simp only [Function.comp_apply, Pi.mulSingle_apply]
        congr 1
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
      rw [h, K1.cls_diagU_comp, ← stab_scalar, K1.cls_stab]
      rfl
  conv_lhs => rw [← Finset.univ_prod_mulSingle d]
  show ((K1.cls n).comp (diagU n)) _ = _
  rw [map_prod, map_prod]
  exact Finset.prod_congr rfl fun i _ => single i (d i)

variable (F : Type u) [Field F]

/-- Over a field the class in `K₁` of an invertible matrix depends only on its determinant. -/
theorem K1.cls_eq_ofUnits_det (n : ℕ) (A : GLn F n) :
    K1.cls n A = K1.ofUnits F (GLn.det n A) := by
  classical
  have main : ∀ M : Matrix (Fin n) (Fin n) F, M.det ≠ 0 →
      ∀ A : GLn F n, (A : Matrix (Fin n) (Fin n) F) = M →
        K1.cls n A = K1.ofUnits F (GLn.det n A) := by
    intro M hM
    refine Matrix.diagonal_transvection_induction_of_det_ne_zero
      (fun M => ∀ A : GLn F n, (A : Matrix (Fin n) (Fin n) F) = M →
        K1.cls n A = K1.ofUnits F (GLn.det n A)) M hM ?_ ?_ ?_
    · intro D hD A hA
      rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hD
      have h : A = diagU n fun i => Units.mk0 (D i) (hD i (Finset.mem_univ i)) :=
        Units.ext (by rw [hA]; rfl)
      rw [h, K1.cls_diagU]
      congr 1
      apply Units.ext
      show _ = Matrix.det (Matrix.diagonal _)
      rw [Matrix.det_diagonal]
      simp
    · rintro ⟨i, j, hij, c⟩ A hA
      have h : A = elem i j hij c := Units.ext hA
      have hd : GLn.det n A = 1 := by
        apply Units.ext
        show Matrix.det (A : Matrix (Fin n) (Fin n) F) = 1
        rw [hA]
        exact Matrix.det_transvection_of_ne i j hij c
      rw [hd, map_one, h, K1.cls_elem]
    · intro B C hB hC ihB ihC A hA
      let B' : GLn F n := Matrix.nonsingInvUnit B hB.isUnit
      let C' : GLn F n := Matrix.nonsingInvUnit C hC.isUnit
      have h : A = B' * C' := Units.ext hA
      rw [h, map_mul, map_mul, map_mul, ihB B' rfl, ihC C' rfl]
  have hA : (A : Matrix (Fin n) (Fin n) F).det ≠ 0 := (GLn.det n A).ne_zero
  exact main _ hA A rfl

/-- **THM-012.** `det : K₁(F) ≃* Fˣ` for a field `F`. -/
def K1.equivUnits : K1 F ≃* Fˣ where
  toFun := K1.det F
  invFun := K1.ofUnits F
  left_inv x := by
    obtain ⟨n, A, rfl⟩ := K1.exists_cls x
    show K1.ofUnits F (K1.det F (K1.cls n A)) = _
    rw [K1.det_cls, ← K1.cls_eq_ofUnits_det]
  right_inv a := K1.det_ofUnits a
  map_mul' := map_mul _

/-- The isomorphism is the determinant. -/
theorem K1.equivUnits_cls (n : ℕ) (A : GLn F n) :
    ((K1.equivUnits F (K1.cls n A) : Fˣ) : F) = (A : Matrix (Fin n) (Fin n) F).det :=
  congrArg Units.val (K1.det_cls n A)

end Field

end

end KTheoryLab
