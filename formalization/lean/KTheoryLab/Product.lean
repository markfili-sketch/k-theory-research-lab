/-
K-Theory Research Lab — L3: K₀ of a product of rings (THM-006, products part).

For rings `R S : Type u` and an `R × S`-module `M`, the central idempotents
`e₁ = (1,0)` and `e₂ = (0,1)` split `M ≅ e₁M × e₂M` (`decomp`), where `e₁M` is an
`R`-module and `e₂M` an `S`-module. Finiteness and projectivity pass to the parts
and back (lifting property), giving

* `V.prodEquiv : V(R × S) ≃+ V(R) × V(S)`, `⟨P⟩ ↦ (⟨e₁P⟩, ⟨e₂P⟩)`;
* `K0.prodEquiv : K₀(R × S) ≃+ K₀(R) × K₀(S)`, with
  `[R × S] ↦ ([R], [S])`, `[R × 0] ↦ ([R], 0)`, `[0 × S] ↦ (0, [S])`;
* for division rings `D, D'` (in particular `F × F`):
  `K0.prodEquivIntInt : K₀(D × D') ≃+ ℤ × ℤ` with the three values `(1,1)`, `(1,0)`, `(0,1)`.

No commutativity is assumed. The identification of `e₁P` with the base change
`R ⊗_{R×S} P` (the full statement of THM-006) is not formalized here.
-/
import KTheoryLab.K0
import KTheoryLab.Completion
import Mathlib.Algebra.Ring.Prod

universe u

namespace KTheoryLab

open Algebra (GrothendieckAddGroup)

section Parts

variable (R S : Type u) [Ring R] [Ring S] (M : Type u) [AddCommGroup M] [Module (R × S) M]
/-- The summand `e₁ M = (1,0) • M` of an `R × S`-module, as an additive subgroup. -/
def part₁ : AddSubgroup M where
  carrier := {x | ((1 : R), (0 : S)) • x = x}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_add, ha, hb]
  zero_mem' := smul_zero _
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_neg, ha]

theorem mem_part₁ {x : M} : x ∈ part₁ R S M ↔ ((1 : R), (0 : S)) • x = x := Iff.rfl

theorem smul_mem_part₁ (r : R) (x : M) : (((r : R), (0 : S)) • x) ∈ part₁ R S M := by
  rw [mem_part₁, ← mul_smul, Prod.mk_mul_mk, one_mul, mul_zero]

instance : Module R (part₁ R S M) where
  smul r x := ⟨((r : R), (0 : S)) • (x : M), smul_mem_part₁ R S M r x⟩
  one_smul x := Subtype.ext x.2
  mul_smul r s x := Subtype.ext (by
    show ((r * s : R), (0 : S)) • (x : M) = ((r : R), (0 : S)) • (((s : R), (0 : S)) • (x : M))
    rw [← mul_smul, Prod.mk_mul_mk, mul_zero])
  smul_zero r := Subtype.ext (smul_zero _)
  smul_add r x y := Subtype.ext (smul_add _ (x : M) y)
  add_smul r s x := Subtype.ext (by
    show ((r + s : R), (0 : S)) • (x : M) = ((r : R), (0 : S)) • (x : M) + ((s : R), (0 : S)) • (x : M)
    rw [← add_smul, Prod.mk_add_mk, add_zero])
  zero_smul x := Subtype.ext (by
    show ((0 : R), (0 : S)) • (x : M) = 0
    rw [← Prod.zero_eq_mk, zero_smul])

@[simp] theorem part₁_coe_smul (r : R) (x : part₁ R S M) :
    ((r • x : part₁ R S M) : M) = ((r : R), (0 : S)) • (x : M) := rfl

/-- The projection `M → e₁ M`, `x ↦ (1,0) • x`; it is `fst`-semilinear. -/
def proj₁ : M →ₛₗ[RingHom.fst R S] part₁ R S M where
  toFun x := ⟨((1 : R), (0 : S)) • x, smul_mem_part₁ R S M 1 x⟩
  map_add' x y := Subtype.ext (smul_add _ x y)
  map_smul' c x := Subtype.ext (by
    show ((1 : R), (0 : S)) • (c • x) = ((c.1 : R), (0 : S)) • (((1 : R), (0 : S)) • x)
    rw [← mul_smul, ← mul_smul]
    congr 1
    ext <;> simp)

@[simp] theorem proj₁_coe (x : M) : ((proj₁ R S M x : part₁ R S M) : M) = ((1 : R), (0 : S)) • x :=
  rfl

theorem proj₁_of_mem (x : part₁ R S M) : proj₁ R S M (x : M) = x := Subtype.ext x.2

instance [Module.Finite (R × S) M] : Module.Finite R (part₁ R S M) :=
  Module.Finite.of_surjective (proj₁ R S M) fun x => ⟨x, proj₁_of_mem R S M x⟩

instance [Module.Projective (R × S) M] : Module.Projective R (part₁ R S M) := by
  refine Module.Projective.of_lifting_property ?_
  intro X Y _ _ _ _ f g hf
  letI : Module (R × S) X := Module.compHom X (RingHom.fst R S)
  letI : Module (R × S) Y := Module.compHom Y (RingHom.fst R S)
  let f' : X →ₗ[R × S] Y := { f.toAddMonoidHom with map_smul' := fun c x => f.map_smul c.1 x }
  let g' : M →ₗ[R × S] Y :=
    { (g.toAddMonoidHom.comp (proj₁ R S M).toAddMonoidHom) with
      map_smul' := fun c x => by
        show g (proj₁ R S M (c • x)) = c.1 • g (proj₁ R S M x)
        rw [(proj₁ R S M).map_smulₛₗ, g.map_smul]
        rfl }
  obtain ⟨h', hh'⟩ := Module.projective_lifting_property f' g' hf
  refine ⟨{ toFun := fun y => h' (y : M), map_add' := fun y z => by simp, map_smul' := ?_ }, ?_⟩
  · intro r y
    show h' (((r : R), (0 : S)) • (y : M)) = r • h' (y : M)
    rw [h'.map_smul]
    rfl
  · ext y
    have := DFunLike.congr_fun hh' (y : M)
    simp only [LinearMap.coe_comp, Function.comp_apply] at this ⊢
    change f' (h' (y : M)) = g y
    rw [this]
    show g (proj₁ R S M (y : M)) = g y
    rw [proj₁_of_mem]

/-- An `R × S`-linear equivalence restricts to an `R`-linear equivalence of the `e₁`-parts. -/
def part₁Congr {N : Type u} [AddCommGroup N] [Module (R × S) N] (e : M ≃ₗ[R × S] N) :
    part₁ R S M ≃ₗ[R] part₁ R S N where
  toFun x := ⟨e x, by rw [mem_part₁, ← e.map_smul, x.2]⟩
  invFun y := ⟨e.symm y, by rw [mem_part₁, ← e.symm.map_smul, y.2]⟩
  map_add' x y := Subtype.ext (e.map_add _ _)
  map_smul' r x := Subtype.ext (e.map_smul _ _)
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv y := Subtype.ext (e.apply_symm_apply _)

/-- `e₁ (M × N) ≅ e₁ M × e₁ N`. -/
def part₁Prod (N : Type u) [AddCommGroup N] [Module (R × S) N] :
    part₁ R S (M × N) ≃ₗ[R] part₁ R S M × part₁ R S N where
  toFun x := (⟨(x : M × N).1, congrArg Prod.fst x.2⟩, ⟨(x : M × N).2, congrArg Prod.snd x.2⟩)
  invFun y := ⟨((y.1 : M), (y.2 : N)), Prod.ext y.1.2 y.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
/-- The summand `e₂ M = (0,1) • M` of an `R × S`-module, as an additive subgroup. -/
def part₂ : AddSubgroup M where
  carrier := {x | ((0 : R), (1 : S)) • x = x}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_add, ha, hb]
  zero_mem' := smul_zero _
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_neg, ha]

theorem mem_part₂ {x : M} : x ∈ part₂ R S M ↔ ((0 : R), (1 : S)) • x = x := Iff.rfl

theorem smul_mem_part₂ (r : S) (x : M) : (((0 : R), (r : S)) • x) ∈ part₂ R S M := by
  rw [mem_part₂, ← mul_smul, Prod.mk_mul_mk, one_mul, mul_zero]

instance : Module S (part₂ R S M) where
  smul r x := ⟨((0 : R), (r : S)) • (x : M), smul_mem_part₂ R S M r x⟩
  one_smul x := Subtype.ext x.2
  mul_smul r s x := Subtype.ext (by
    show ((0 : R), (r * s : S)) • (x : M) = ((0 : R), (r : S)) • (((0 : R), (s : S)) • (x : M))
    rw [← mul_smul, Prod.mk_mul_mk, mul_zero])
  smul_zero r := Subtype.ext (smul_zero _)
  smul_add r x y := Subtype.ext (smul_add _ (x : M) y)
  add_smul r s x := Subtype.ext (by
    show ((0 : R), (r + s : S)) • (x : M) = ((0 : R), (r : S)) • (x : M) + ((0 : R), (s : S)) • (x : M)
    rw [← add_smul, Prod.mk_add_mk, add_zero])
  zero_smul x := Subtype.ext (by
    show ((0 : R), (0 : S)) • (x : M) = 0
    rw [← Prod.zero_eq_mk, zero_smul])

@[simp] theorem part₂_coe_smul (r : S) (x : part₂ R S M) :
    ((r • x : part₂ R S M) : M) = ((0 : R), (r : S)) • (x : M) := rfl

/-- The projection `M → e₂ M`, `x ↦ (0,1) • x`; it is `snd`-semilinear. -/
def proj₂ : M →ₛₗ[RingHom.snd R S] part₂ R S M where
  toFun x := ⟨((0 : R), (1 : S)) • x, smul_mem_part₂ R S M 1 x⟩
  map_add' x y := Subtype.ext (smul_add _ x y)
  map_smul' c x := Subtype.ext (by
    show ((0 : R), (1 : S)) • (c • x) = ((0 : R), (c.2 : S)) • (((0 : R), (1 : S)) • x)
    rw [← mul_smul, ← mul_smul]
    congr 1
    ext <;> simp)

@[simp] theorem proj₂_coe (x : M) : ((proj₂ R S M x : part₂ R S M) : M) = ((0 : R), (1 : S)) • x :=
  rfl

theorem proj₂_of_mem (x : part₂ R S M) : proj₂ R S M (x : M) = x := Subtype.ext x.2

instance [Module.Finite (R × S) M] : Module.Finite S (part₂ R S M) :=
  Module.Finite.of_surjective (proj₂ R S M) fun x => ⟨x, proj₂_of_mem R S M x⟩

instance [Module.Projective (R × S) M] : Module.Projective S (part₂ R S M) := by
  refine Module.Projective.of_lifting_property ?_
  intro X Y _ _ _ _ f g hf
  letI : Module (R × S) X := Module.compHom X (RingHom.snd R S)
  letI : Module (R × S) Y := Module.compHom Y (RingHom.snd R S)
  let f' : X →ₗ[R × S] Y := { f.toAddMonoidHom with map_smul' := fun c x => f.map_smul c.2 x }
  let g' : M →ₗ[R × S] Y :=
    { (g.toAddMonoidHom.comp (proj₂ R S M).toAddMonoidHom) with
      map_smul' := fun c x => by
        show g (proj₂ R S M (c • x)) = c.2 • g (proj₂ R S M x)
        rw [(proj₂ R S M).map_smulₛₗ, g.map_smul]
        rfl }
  obtain ⟨h', hh'⟩ := Module.projective_lifting_property f' g' hf
  refine ⟨{ toFun := fun y => h' (y : M), map_add' := fun y z => by simp, map_smul' := ?_ }, ?_⟩
  · intro r y
    show h' (((0 : R), (r : S)) • (y : M)) = r • h' (y : M)
    rw [h'.map_smul]
    rfl
  · ext y
    have := DFunLike.congr_fun hh' (y : M)
    simp only [LinearMap.coe_comp, Function.comp_apply] at this ⊢
    change f' (h' (y : M)) = g y
    rw [this]
    show g (proj₂ R S M (y : M)) = g y
    rw [proj₂_of_mem]

/-- An `R × S`-linear equivalence restricts to an `R`-linear equivalence of the `e₂`-parts. -/
def part₂Congr {N : Type u} [AddCommGroup N] [Module (R × S) N] (e : M ≃ₗ[R × S] N) :
    part₂ R S M ≃ₗ[S] part₂ R S N where
  toFun x := ⟨e x, by rw [mem_part₂, ← e.map_smul, x.2]⟩
  invFun y := ⟨e.symm y, by rw [mem_part₂, ← e.symm.map_smul, y.2]⟩
  map_add' x y := Subtype.ext (e.map_add _ _)
  map_smul' r x := Subtype.ext (e.map_smul _ _)
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv y := Subtype.ext (e.apply_symm_apply _)

/-- `e₂ (M × N) ≅ e₂ M × e₂ N`. -/
def part₂Prod (N : Type u) [AddCommGroup N] [Module (R × S) N] :
    part₂ R S (M × N) ≃ₗ[S] part₂ R S M × part₂ R S N where
  toFun x := (⟨(x : M × N).1, congrArg Prod.fst x.2⟩, ⟨(x : M × N).2, congrArg Prod.snd x.2⟩)
  invFun y := ⟨((y.1 : M), (y.2 : N)), Prod.ext y.1.2 y.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end Parts

section PMod

variable {R S : Type u} [Ring R] [Ring S]

/-- `A × B` for an `R`-module `A` and an `S`-module `B`, as an `R × S`-module with
componentwise action. A type synonym, to avoid a diamond with `Prod.instModule`. -/
def PMod (A B : Type u) : Type u := A × B

variable (A B : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module S B]

instance : AddCommGroup (PMod A B) := inferInstanceAs (AddCommGroup (A × B))

/-- The identification of `PMod A B` with `A × B` (as additive groups). -/
def PMod.equiv : PMod A B ≃+ A × B := AddEquiv.refl _

instance : Module (R × S) (PMod A B) where
  smul c x := (PMod.equiv A B).symm (c.1 • (PMod.equiv A B x).1, c.2 • (PMod.equiv A B x).2)
  one_smul x := Prod.ext (one_smul R (Prod.fst x)) (one_smul S (Prod.snd x))
  mul_smul c d x := Prod.ext (mul_smul c.1 d.1 (Prod.fst x)) (mul_smul c.2 d.2 (Prod.snd x))
  smul_zero c := Prod.ext (smul_zero c.1) (smul_zero c.2)
  smul_add c x y := Prod.ext (smul_add c.1 (Prod.fst x) (Prod.fst y))
    (smul_add c.2 (Prod.snd x) (Prod.snd y))
  add_smul c d x := Prod.ext (add_smul c.1 d.1 (Prod.fst x)) (add_smul c.2 d.2 (Prod.snd x))
  zero_smul x := Prod.ext (zero_smul R (Prod.fst x)) (zero_smul S (Prod.snd x))

variable {A B}

/-- Build an element of `PMod A B`. -/
def PMod.mk (a : A) (b : B) : PMod A B := (PMod.equiv A B).symm (a, b)

@[simp] theorem PMod.smul_mk (c : R × S) (a : A) (b : B) :
    c • PMod.mk a b = PMod.mk (c.1 • a) (c.2 • b) := rfl

theorem PMod.mk_add_mk (a a' : A) (b b' : B) :
    PMod.mk a b + PMod.mk a' b' = PMod.mk (a + a') (b + b') := rfl

theorem PMod.eta (x : PMod A B) : PMod.mk (Prod.fst x) (Prod.snd x) = x := rfl

variable (A B)

/-- `e₁ (A × B) ≅ A`. -/
def PMod.part₁Equiv : part₁ R S (PMod A B) ≃ₗ[R] A where
  toFun x := Prod.fst (x : PMod A B)
  invFun a := ⟨PMod.mk a 0, by rw [mem_part₁, PMod.smul_mk, one_smul, zero_smul]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Subtype.ext (by
    have h := congrArg Prod.snd x.2
    change (0 : S) • Prod.snd (x : PMod A B) = Prod.snd (x : PMod A B) at h
    rw [zero_smul] at h
    exact Prod.ext rfl h)
  right_inv _ := rfl

/-- `e₂ (A × B) ≅ B`. -/
def PMod.part₂Equiv : part₂ R S (PMod A B) ≃ₗ[S] B where
  toFun x := Prod.snd (x : PMod A B)
  invFun b := ⟨PMod.mk 0 b, by rw [mem_part₂, PMod.smul_mk, one_smul, zero_smul]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Subtype.ext (by
    have h := congrArg Prod.fst x.2
    change (0 : R) • Prod.fst (x : PMod A B) = Prod.fst (x : PMod A B) at h
    rw [zero_smul] at h
    exact Prod.ext h rfl)
  right_inv _ := rfl

variable {A B}

/-- Componentwise linear equivalences give an `R × S`-linear equivalence. -/
def PMod.congr {A' B' : Type u} [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module S B']
    (e : A ≃ₗ[R] A') (f : B ≃ₗ[S] B') : PMod A B ≃ₗ[R × S] PMod A' B' where
  toFun x := PMod.mk (e (Prod.fst x)) (f (Prod.snd x))
  invFun y := PMod.mk (e.symm (Prod.fst y)) (f.symm (Prod.snd y))
  map_add' x y := Prod.ext (e.map_add _ _) (f.map_add _ _)
  map_smul' c x := Prod.ext (e.map_smul _ _) (f.map_smul _ _)
  left_inv x := Prod.ext (e.symm_apply_apply _) (f.symm_apply_apply _)
  right_inv y := Prod.ext (e.apply_symm_apply _) (f.apply_symm_apply _)

/-- `(A × B) ⊕ (A' × B') ≅ (A ⊕ A') × (B ⊕ B')` as `R × S`-modules. -/
def PMod.prodEquiv (A' B' : Type u) [AddCommGroup A'] [Module R A'] [AddCommGroup B']
    [Module S B'] : (PMod A B × PMod A' B') ≃ₗ[R × S] PMod (A × A') (B × B') where
  toFun x := PMod.mk (Prod.fst x.1, Prod.fst x.2) (Prod.snd x.1, Prod.snd x.2)
  invFun y := (PMod.mk (Prod.fst y).1 (Prod.snd y).1, PMod.mk (Prod.fst y).2 (Prod.snd y).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable (M : Type u) [AddCommGroup M] [Module (R × S) M]

/-- **Idempotent decomposition.** `M ≅ e₁ M × e₂ M` as `R × S`-modules. -/
def decomp : M ≃ₗ[R × S] PMod (part₁ R S M) (part₂ R S M) where
  toFun x := PMod.mk (proj₁ R S M x) (proj₂ R S M x)
  invFun y := ((Prod.fst y : part₁ R S M) : M) + ((Prod.snd y : part₂ R S M) : M)
  map_add' x y := by
    simp only [map_add]
    rfl
  map_smul' c x := by
    simp only [RingHom.id_apply, PMod.smul_mk]
    rw [(proj₁ R S M).map_smulₛₗ, (proj₂ R S M).map_smulₛₗ]
    rfl
  left_inv x := by
    show ((1 : R), (0 : S)) • x + ((0 : R), (1 : S)) • x = x
    rw [← add_smul, Prod.mk_add_mk, add_zero, zero_add, Prod.mk_one_one, one_smul]
  right_inv y := by
    obtain ⟨a, b⟩ := y
    have ha : ((0 : R), (1 : S)) • (a : M) = 0 := by
      rw [← a.2, ← mul_smul, Prod.mk_mul_mk, zero_mul, mul_zero, Prod.mk_zero_zero, zero_smul]
    have hb : ((1 : R), (0 : S)) • (b : M) = 0 := by
      rw [← b.2, ← mul_smul, Prod.mk_mul_mk, zero_mul, mul_zero, Prod.mk_zero_zero, zero_smul]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show ((1 : R), (0 : S)) • ((a : M) + (b : M)) = a
      rw [smul_add, a.2, hb, add_zero]
    · show ((0 : R), (1 : S)) • ((a : M) + (b : M)) = b
      rw [smul_add, b.2, ha, zero_add]

end PMod

section Transfer

variable {R S : Type u} [Ring R] [Ring S]

theorem smul_coe_part₁ {X : Type u} [AddCommGroup X] [Module (R × S) X] (c : R × S)
    (y : part₁ R S X) : c • (y : X) = ((c.1 : R), (0 : S)) • (y : X) := by
  conv_lhs => rw [← y.2]
  rw [← mul_smul]
  congr 1
  ext <;> simp

theorem smul_coe_part₂ {X : Type u} [AddCommGroup X] [Module (R × S) X] (c : R × S)
    (y : part₂ R S X) : c • (y : X) = ((0 : R), (c.2 : S)) • (y : X) := by
  conv_lhs => rw [← y.2]
  rw [← mul_smul]
  congr 1
  ext <;> simp

variable {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module S B]

theorem PMod.mem_span_of {s : Set A} {t : Set B} {N : Submodule (R × S) (PMod A B)}
    (hs : ∀ a ∈ s, PMod.mk a (0 : B) ∈ N) (ht : ∀ b ∈ t, PMod.mk (0 : A) b ∈ N)
    (hsA : Submodule.span R s = ⊤) (htB : Submodule.span S t = ⊤) (x : PMod A B) : x ∈ N := by
  have h1 : ∀ a : A, PMod.mk a (0 : B) ∈ N := by
    intro a
    have ha : a ∈ Submodule.span R s := hsA ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem a ha => exact hs a ha
    | zero => exact N.zero_mem
    | add a b _ _ iha ihb =>
      have := N.add_mem iha ihb
      rwa [PMod.mk_add_mk, add_zero] at this
    | smul r a _ ih =>
      have := N.smul_mem ((r, 0) : R × S) ih
      rwa [PMod.smul_mk, smul_zero] at this
  have h2 : ∀ b : B, PMod.mk (0 : A) b ∈ N := by
    intro b
    have hb : b ∈ Submodule.span S t := htB ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem b hb => exact ht b hb
    | zero => exact N.zero_mem
    | add a b _ _ iha ihb =>
      have := N.add_mem iha ihb
      rwa [PMod.mk_add_mk, add_zero] at this
    | smul r b _ ih =>
      have := N.smul_mem ((0, r) : R × S) ih
      rwa [PMod.smul_mk, smul_zero] at this
  have := N.add_mem (h1 (Prod.fst x)) (h2 (Prod.snd x))
  rwa [PMod.mk_add_mk, add_zero, zero_add, PMod.eta] at this

instance [Module.Finite R A] [Module.Finite S B] : Module.Finite (R × S) (PMod A B) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := A)
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := S) (M := B)
  refine ⟨⟨s.image (fun a => PMod.mk a (0 : B)) ∪ t.image (fun b => PMod.mk (0 : A) b), ?_⟩⟩
  rw [eq_top_iff]
  rintro x -
  refine PMod.mem_span_of (s := (s : Set A)) (t := (t : Set B)) (fun a ha => ?_) (fun b hb => ?_)
    hs ht x
  · exact Submodule.subset_span (by simp only [Finset.coe_union, Finset.coe_image]; exact Or.inl ⟨a, ha, rfl⟩)
  · exact Submodule.subset_span (by simp only [Finset.coe_union, Finset.coe_image]; exact Or.inr ⟨b, hb, rfl⟩)

instance [Module.Projective R A] [Module.Projective S B] :
    Module.Projective (R × S) (PMod A B) := by
  refine Module.Projective.of_lifting_property ?_
  intro X Y _ _ _ _ f g hf
  let f₁ : part₁ R S X →ₗ[R] part₁ R S Y :=
    { toFun := fun x => ⟨f x, by rw [mem_part₁, ← f.map_smul, x.2]⟩
      map_add' := fun x y => Subtype.ext (f.map_add _ _)
      map_smul' := fun r x => Subtype.ext (f.map_smul _ _) }
  let f₂ : part₂ R S X →ₗ[S] part₂ R S Y :=
    { toFun := fun x => ⟨f x, by rw [mem_part₂, ← f.map_smul, x.2]⟩
      map_add' := fun x y => Subtype.ext (f.map_add _ _)
      map_smul' := fun r x => Subtype.ext (f.map_smul _ _) }
  have hf₁ : Function.Surjective f₁ := fun y => by
    obtain ⟨x, hx⟩ := hf y
    exact ⟨proj₁ R S X x, Subtype.ext (by
      show f (((1 : R), (0 : S)) • x) = y
      rw [f.map_smul, hx, y.2])⟩
  have hf₂ : Function.Surjective f₂ := fun y => by
    obtain ⟨x, hx⟩ := hf y
    exact ⟨proj₂ R S X x, Subtype.ext (by
      show f (((0 : R), (1 : S)) • x) = y
      rw [f.map_smul, hx, y.2])⟩
  let g₁ : A →ₗ[R] part₁ R S Y :=
    { toFun := fun a => ⟨g (PMod.mk a 0), by
        rw [mem_part₁, ← g.map_smul, PMod.smul_mk, one_smul, smul_zero]⟩
      map_add' := fun a a' => Subtype.ext (by
        show g (PMod.mk (a + a') 0) = g (PMod.mk a 0) + g (PMod.mk a' 0)
        rw [← map_add, PMod.mk_add_mk, add_zero])
      map_smul' := fun r a => Subtype.ext (by
        show g (PMod.mk (r • a) 0) = ((r : R), (0 : S)) • g (PMod.mk a 0)
        rw [← g.map_smul, PMod.smul_mk, smul_zero]) }
  let g₂ : B →ₗ[S] part₂ R S Y :=
    { toFun := fun b => ⟨g (PMod.mk 0 b), by
        rw [mem_part₂, ← g.map_smul, PMod.smul_mk, one_smul, smul_zero]⟩
      map_add' := fun b b' => Subtype.ext (by
        show g (PMod.mk 0 (b + b')) = g (PMod.mk 0 b) + g (PMod.mk 0 b')
        rw [← map_add, PMod.mk_add_mk, add_zero])
      map_smul' := fun r b => Subtype.ext (by
        show g (PMod.mk 0 (r • b)) = ((0 : R), (r : S)) • g (PMod.mk 0 b)
        rw [← g.map_smul, PMod.smul_mk, smul_zero]) }
  obtain ⟨h₁, hh₁⟩ := Module.projective_lifting_property f₁ g₁ hf₁
  obtain ⟨h₂, hh₂⟩ := Module.projective_lifting_property f₂ g₂ hf₂
  refine ⟨{ toFun := fun x => (h₁ (Prod.fst x) : X) + (h₂ (Prod.snd x) : X),
            map_add' := fun x y => by
              show (h₁ (Prod.fst x + Prod.fst y) : X) + (h₂ (Prod.snd x + Prod.snd y) : X) = _
              rw [map_add, map_add]
              simp only [AddSubgroup.coe_add]
              abel,
            map_smul' := fun c x => by
              show (h₁ (c.1 • Prod.fst x) : X) + (h₂ (c.2 • Prod.snd x) : X) = _
              rw [map_smul, map_smul, RingHom.id_apply, smul_add, smul_coe_part₁ c,
                smul_coe_part₂ c]
              rfl }, ?_⟩
  ext x
  have e₁ := congrArg Subtype.val (DFunLike.congr_fun hh₁ (Prod.fst x))
  have e₂ := congrArg Subtype.val (DFunLike.congr_fun hh₂ (Prod.snd x))
  change f (h₁ (Prod.fst x) : X) = g (PMod.mk (Prod.fst x) 0) at e₁
  change f (h₂ (Prod.snd x) : X) = g (PMod.mk 0 (Prod.snd x)) at e₂
  show f ((h₁ (Prod.fst x) : X) + (h₂ (Prod.snd x) : X)) = g x
  rw [map_add, e₁, e₂, ← map_add, PMod.mk_add_mk, add_zero, zero_add, PMod.eta]

end Transfer

section VProd

variable (R S : Type u) [Ring R] [Ring S]

/-- `e₁ P` as a bundled f.g. projective `R`-module. -/
def FGProj.part₁ (P : FGProj (R × S)) : FGProj R :=
  ⟨KTheoryLab.part₁ R S P.carrier, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- `e₂ P` as a bundled f.g. projective `S`-module. -/
def FGProj.part₂ (P : FGProj (R × S)) : FGProj S :=
  ⟨KTheoryLab.part₂ R S P.carrier, inferInstance, inferInstance, inferInstance, inferInstance⟩

variable {R S} in
/-- `P × Q` with componentwise `R × S`-action. -/
def FGProj.pmod (P : FGProj R) (Q : FGProj S) : FGProj (R × S) :=
  ⟨PMod P.carrier Q.carrier, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- `V(R × S) → V(R) × V(S)`, `⟨P⟩ ↦ (⟨e₁P⟩, ⟨e₂P⟩)`. -/
def V.prodHom : V (R × S) →+ V R × V S where
  toFun := Quotient.lift (fun P => (V.mk (FGProj.part₁ R S P), V.mk (FGProj.part₂ R S P)))
    (fun _ _ ⟨e⟩ => Prod.ext (Quotient.sound ⟨part₁Congr R S _ e⟩)
      (Quotient.sound ⟨part₂Congr R S _ e⟩))
  map_zero' := by
    haveI : Subsingleton (FGProj.part₁ R S (FGProj.zero (R × S))).carrier :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _)⟩
    haveI : Subsingleton (FGProj.part₂ R S (FGProj.zero (R × S))).carrier :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _)⟩
    exact Prod.ext (Quotient.sound ⟨LinearEquiv.ofSubsingleton _ _⟩)
      (Quotient.sound ⟨LinearEquiv.ofSubsingleton _ _⟩)
  map_add' := by
    rintro ⟨P⟩ ⟨Q⟩
    exact Prod.ext (Quotient.sound ⟨part₁Prod R S _ _⟩) (Quotient.sound ⟨part₂Prod R S _ _⟩)

/-- `V(R) × V(S) → V(R × S)`, `(⟨P⟩, ⟨Q⟩) ↦ ⟨P × Q⟩`. -/
def V.prodInv (x : V R × V S) : V (R × S) :=
  Quotient.map₂ (sa := FGProj.isoSetoid R) (sb := FGProj.isoSetoid S)
    (sc := FGProj.isoSetoid (R × S)) FGProj.pmod
    (fun _ _ h _ _ h' => h.elim fun e => h'.elim fun f => ⟨PMod.congr e f⟩) x.1 x.2

/-- **L3 (monoid level).** `V(R × S) ≃+ V(R) × V(S)`. -/
def V.prodEquiv : V (R × S) ≃+ V R × V S :=
  { V.prodHom R S with
    invFun := V.prodInv R S
    left_inv := by
      rintro ⟨P⟩
      exact Quotient.sound ⟨(decomp (R := R) (S := S) P.carrier).symm⟩
    right_inv := by
      rintro ⟨⟨P⟩, ⟨Q⟩⟩
      exact Prod.ext (Quotient.sound ⟨PMod.part₁Equiv P.carrier Q.carrier⟩)
        (Quotient.sound ⟨PMod.part₂Equiv P.carrier Q.carrier⟩) }

theorem V.prodEquiv_mk (P : FGProj (R × S)) :
    V.prodEquiv R S (V.mk P) = (V.mk (FGProj.part₁ R S P), V.mk (FGProj.part₂ R S P)) := rfl

/-- **L3 / THM-006 (products).** `K₀(R × S) ≃+ K₀(R) × K₀(S)`, `[P] ↦ ([e₁P], [e₂P])`. -/
noncomputable def K0.prodEquiv : K0 (R × S) ≃+ K0 R × K0 S :=
  (grCongr (V.prodEquiv R S)).trans grProdEquiv

theorem K0.prodEquiv_cls (P : FGProj (R × S)) :
    K0.prodEquiv R S (K0.cls P) = (K0.cls (FGProj.part₁ R S P), K0.cls (FGProj.part₂ R S P)) := by
  rw [K0.prodEquiv, AddEquiv.trans_apply, K0.cls, grCongr_of, grProdEquiv_of]
  rfl

variable {R S}

theorem K0.prodEquiv_pmod (P : FGProj R) (Q : FGProj S) :
    K0.prodEquiv R S (K0.cls (FGProj.pmod P Q)) = (K0.cls P, K0.cls Q) := by
  rw [K0.prodEquiv_cls]
  exact Prod.ext (congrArg GrothendieckAddGroup.of
      (Quotient.sound ⟨PMod.part₁Equiv P.carrier Q.carrier⟩))
    (congrArg GrothendieckAddGroup.of (Quotient.sound ⟨PMod.part₂Equiv P.carrier Q.carrier⟩))

theorem K0.cls_zero : K0.cls (FGProj.zero R) = 0 := map_zero GrothendieckAddGroup.of

theorem K0.cls_congr {P Q : FGProj R} (e : P.carrier ≃ₗ[R] Q.carrier) : K0.cls P = K0.cls Q :=
  congrArg GrothendieckAddGroup.of (Quotient.sound ⟨e⟩)

variable (R S)

/-- The regular `R × S`-module is `R × S` with componentwise action. -/
def regularEquivPMod : (R × S) ≃ₗ[R × S] PMod R S where
  toFun x := PMod.mk x.1 x.2
  invFun y := (Prod.fst y, Prod.snd y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `[R × S] ↦ ([R], [S])`. -/
theorem K0.prodEquiv_regular :
    K0.prodEquiv R S (K0.cls (FGProj.regular (R × S))) =
      (K0.cls (FGProj.regular R), K0.cls (FGProj.regular S)) := by
  rw [K0.cls_congr (Q := FGProj.pmod (FGProj.regular R) (FGProj.regular S))
    (regularEquivPMod R S), K0.prodEquiv_pmod]

/-- `[R × 0] ↦ ([R], 0)`. -/
theorem K0.prodEquiv_fstSummand :
    K0.prodEquiv R S (K0.cls (FGProj.pmod (FGProj.regular R) (FGProj.zero S))) =
      (K0.cls (FGProj.regular R), 0) := by
  rw [K0.prodEquiv_pmod, K0.cls_zero]

/-- `[0 × S] ↦ (0, [S])`. -/
theorem K0.prodEquiv_sndSummand :
    K0.prodEquiv R S (K0.cls (FGProj.pmod (FGProj.zero R) (FGProj.regular S))) =
      (0, K0.cls (FGProj.regular S)) := by
  rw [K0.prodEquiv_pmod, K0.cls_zero]

end VProd

section DivisionRings

variable (D D' : Type u) [DivisionRing D] [DivisionRing D']

/-- **THM-006 for two division rings (e.g. `F × F`).** `K₀(D × D') ≃+ ℤ × ℤ`, the dimension
of `e₁P` over `D` and of `e₂P` over `D'`. -/
noncomputable def K0.prodEquivIntInt : K0 (D × D') ≃+ ℤ × ℤ :=
  (K0.prodEquiv D D').trans (AddEquiv.prodCongr (K0.equivInt D) (K0.equivInt D'))

theorem K0.prodEquivIntInt_regular :
    K0.prodEquivIntInt D D' (K0.cls (FGProj.regular (D × D'))) = (1, 1) := by
  rw [K0.prodEquivIntInt, AddEquiv.trans_apply, K0.prodEquiv_regular]
  exact Prod.ext (K0.equivInt_regular D) (K0.equivInt_regular D')

theorem K0.prodEquivIntInt_fstSummand :
    K0.prodEquivIntInt D D' (K0.cls (FGProj.pmod (FGProj.regular D) (FGProj.zero D'))) =
      (1, 0) := by
  rw [K0.prodEquivIntInt, AddEquiv.trans_apply, K0.prodEquiv_fstSummand]
  exact Prod.ext (K0.equivInt_regular D) (map_zero (K0.equivInt D'))

theorem K0.prodEquivIntInt_sndSummand :
    K0.prodEquivIntInt D D' (K0.cls (FGProj.pmod (FGProj.zero D) (FGProj.regular D'))) =
      (0, 1) := by
  rw [K0.prodEquivIntInt, AddEquiv.trans_apply, K0.prodEquiv_sndSummand]
  exact Prod.ext (map_zero (K0.equivInt D)) (K0.equivInt_regular D')

end DivisionRings

end KTheoryLab
