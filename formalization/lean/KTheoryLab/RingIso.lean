/-
K-Theory Research Lab — transport of `V` and `K₀` along ring isomorphisms, and finite products.

* `V.ringEquiv e : V(R) ≃+ V(S)` and `K0.ringEquiv e : K₀(R) ≃+ K₀(S)` for `e : R ≃+* S`, `[R] ↦ [S]`;
* `V.piFin R : V(∏ᵢ Rᵢ) ≃+ ∏ᵢ V(Rᵢ)` for finitely many arbitrary rings, by induction from the
  binary case `V.prodEquiv`; the regular module goes to the family of regular modules;
* `grPiNatEquiv : G(M) ≃+ ℤⁿ` when `M ≃+ ℕⁿ`, with `of m ↦ e m`; its positive cone is `ℕⁿ`.
-/
import KTheoryLab.Product

universe u

namespace KTheoryLab

open Algebra (GrothendieckAddGroup)

section RingIso

variable {R S : Type u} [Ring R] [Ring S]

/-- The `S`-module obtained from an `R`-module along `e : R ≃+* S`. -/
def Transport (_ : R ≃+* S) (M : Type u) : Type u := M

namespace Transport

variable (e : R ≃+* S) (M : Type u) [AddCommGroup M] [Module R M]

instance : AddCommGroup (Transport e M) := inferInstanceAs (AddCommGroup M)

instance : Module S (Transport e M) := Module.compHom M (e.symm : S →+* R)

/-- The identity map, semilinear along `e`. -/
def of : M →ₛₗ[(e : R →+* S)] Transport e M where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' r x := by
    show r • x = e.symm (e r) • x
    rw [e.symm_apply_apply]

instance [Module.Finite R M] : Module.Finite S (Transport e M) :=
  Module.Finite.of_surjective (of e M) fun x => ⟨x, rfl⟩

instance [Module.Projective R M] : Module.Projective S (Transport e M) := by
  refine Module.Projective.of_lifting_property ?_
  intro X Y _ _ _ _ f g hf
  letI : Module R X := Module.compHom X (e : R →+* S)
  letI : Module R Y := Module.compHom Y (e : R →+* S)
  let f' : X →ₗ[R] Y := { f.toAddMonoidHom with map_smul' := fun r x => f.map_smul (e r) x }
  let g' : M →ₗ[R] Y :=
    { g.toAddMonoidHom with
      map_smul' := fun r x =>
        (congrArg g ((of e M).map_smulₛₗ r x)).trans (g.map_smul (e r) (of e M x)) }
  obtain ⟨h', hh'⟩ := Module.projective_lifting_property f' g' hf
  refine ⟨{ h'.toAddMonoidHom with
    map_smul' := fun s x => ?_ }, LinearMap.ext fun x => DFunLike.congr_fun hh' x⟩
  have := h'.map_smul (e.symm s) x
  have hs : (e.symm s • h' x : X) = s • h' x := by
    show e (e.symm s) • h' x = _
    rw [e.apply_symm_apply]
  rw [hs] at this
  exact this

end Transport

/-- `P` as an `S`-module, bundled. -/
def FGProj.transport (e : R ≃+* S) (P : FGProj R) : FGProj S :=
  ⟨Transport e P.carrier, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- `V(R) → V(S)` along a ring isomorphism. -/
def V.ringHomOfEquiv (e : R ≃+* S) : V R →+ V S where
  toFun := Quotient.lift (fun P => V.mk (FGProj.transport e P)) (fun P Q ⟨f⟩ => Quotient.sound
    ⟨{ toFun := fun x : P.carrier => (f x : Q.carrier)
       invFun := fun x : Q.carrier => (f.symm x : P.carrier)
       map_add' := fun x y => f.map_add x y
       map_smul' := fun s x => f.map_smul (e.symm s) x
       left_inv := f.symm_apply_apply
       right_inv := f.apply_symm_apply }⟩)
  map_zero' := by
    haveI : Subsingleton (FGProj.transport e (FGProj.zero R)).carrier :=
      inferInstanceAs (Subsingleton PUnit.{u + 1})
    exact Quotient.sound ⟨LinearEquiv.ofSubsingleton _ _⟩
  map_add' := by
    rintro ⟨P⟩ ⟨Q⟩
    exact Quotient.sound
      ⟨{ toFun := fun x => x
         invFun := fun x => x
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl }⟩

theorem V.ringHomOfEquiv_symm (e : R ≃+* S) (x : V R) :
    V.ringHomOfEquiv e.symm (V.ringHomOfEquiv e x) = x := by
  obtain ⟨P⟩ := x
  exact Quotient.sound
    ⟨{ toFun := fun x => x
       invFun := fun x => x
       map_add' := fun _ _ => rfl
       map_smul' := fun r (x : P.carrier) => by
         show e.symm (e r) • x = r • x
         rw [e.symm_apply_apply]
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl }⟩

/-- `V(R) ≃+ V(S)` for `R ≃+* S`. -/
def V.ringEquiv (e : R ≃+* S) : V R ≃+ V S :=
  { V.ringHomOfEquiv e with
    invFun := V.ringHomOfEquiv e.symm
    left_inv := V.ringHomOfEquiv_symm e
    right_inv := V.ringHomOfEquiv_symm e.symm }

/-- `[R] ↦ [S]` at the level of `V`. -/
theorem V.ringEquiv_regular (e : R ≃+* S) :
    V.ringEquiv e (V.mk (FGProj.regular R)) = V.mk (FGProj.regular S) :=
  Quotient.sound
    ⟨{ toFun := fun x : R => (e x : S)
       invFun := fun x : S => (e.symm x : R)
       map_add' := fun x y => e.map_add x y
       map_smul' := fun s (x : R) => by
         show e (e.symm s * x) = s * e x
         rw [map_mul, e.apply_symm_apply]
       left_inv := e.symm_apply_apply
       right_inv := e.apply_symm_apply }⟩

/-- **`K₀` along a ring isomorphism.** -/
noncomputable def K0.ringEquiv (e : R ≃+* S) : K0 R ≃+ K0 S := grCongr (V.ringEquiv e)

theorem K0.ringEquiv_regular (e : R ≃+* S) :
    K0.ringEquiv e (K0.cls (FGProj.regular R)) = K0.cls (FGProj.regular S) := by
  rw [K0.ringEquiv, K0.cls, grCongr_of, V.ringEquiv_regular]
  rfl

end RingIso

section PiFin

/-- Splitting off the first factor of a finite product of rings. -/
def piSuccRingEquiv {n : ℕ} (R : Fin (n + 1) → Type u) [∀ i, Ring (R i)] :
    (∀ i, R i) ≃+* R 0 × (∀ i : Fin n, R i.succ) where
  toFun x := (x 0, fun i => x i.succ)
  invFun y := Fin.cons y.1 y.2
  left_inv x := Fin.cons_self_tail x
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Splitting off the first factor of a finite product of additive monoids. -/
def piSuccAddEquiv {n : ℕ} (M : Fin (n + 1) → Type*) [∀ i, AddCommMonoid (M i)] :
    (M 0 × (∀ i : Fin n, M i.succ)) ≃+ (∀ i, M i) where
  toFun y := Fin.cons y.1 y.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv _ := rfl
  right_inv x := Fin.cons_self_tail x
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem V.subsingleton_of_ring (R : Type u) [Ring R] [Subsingleton R] : Subsingleton (V R) := by
  constructor
  rintro ⟨P⟩ ⟨Q⟩
  haveI := Module.subsingleton R P.carrier
  haveI := Module.subsingleton R Q.carrier
  exact Quotient.sound ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- **THM-006 for finite products.** `V(∏ᵢ Rᵢ) ≃+ ∏ᵢ V(Rᵢ)`, arbitrary rings. -/
noncomputable def V.piFin : ∀ {n : ℕ} (R : Fin n → Type u) [∀ i, Ring (R i)],
    V (∀ i, R i) ≃+ (∀ i, V (R i))
  | 0, R, _ =>
    haveI := V.subsingleton_of_ring (∀ i, R i)
    { toFun := fun _ i => i.elim0
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => funext fun i => i.elim0
      map_add' := fun _ _ => funext fun i => i.elim0 }
  | _ + 1, R, _ =>
    (V.ringEquiv (piSuccRingEquiv R)).trans <| (V.prodEquiv _ _).trans <|
      (AddEquiv.prodCongr (AddEquiv.refl _) (V.piFin fun i => R i.succ)).trans <|
        piSuccAddEquiv fun i => V (R i)

theorem V.prodEquiv_regular (R S : Type u) [Ring R] [Ring S] :
    V.prodEquiv R S (V.mk (FGProj.regular (R × S))) =
      (V.mk (FGProj.regular R), V.mk (FGProj.regular S)) := by
  have h : V.mk (FGProj.regular (R × S)) =
      V.mk (FGProj.pmod (FGProj.regular R) (FGProj.regular S)) :=
    Quotient.sound ⟨regularEquivPMod R S⟩
  rw [h]
  exact Prod.ext (Quotient.sound ⟨PMod.part₁Equiv _ _⟩) (Quotient.sound ⟨PMod.part₂Equiv _ _⟩)

/-- The regular module of `∏ᵢ Rᵢ` corresponds to the family of regular modules. -/
theorem V.piFin_regular : ∀ {n : ℕ} (R : Fin n → Type u) [∀ i, Ring (R i)],
    V.piFin R (V.mk (FGProj.regular (∀ i, R i))) = fun i => V.mk (FGProj.regular (R i))
  | 0, _, _ => funext fun i => i.elim0
  | n + 1, R, _ => by
    have ih := V.piFin_regular fun i : Fin n => R i.succ
    simp only [V.piFin, AddEquiv.trans_apply, V.ringEquiv_regular, V.prodEquiv_regular]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact congrFun ih j

end PiFin

section PiNat

variable {M : Type*} [AddCommMonoid M] {n : ℕ}

/-- The map `G(M) → ℤⁿ` induced by `e : M ≃+ ℕⁿ`. -/
noncomputable def grPiNatHom (e : M ≃+ (Fin n → ℕ)) : GrothendieckAddGroup M →+ (Fin n → ℤ) :=
  GrothendieckAddGroup.lift
    { toFun := fun m i => (e m i : ℤ)
      map_zero' := by funext i; simp
      map_add' := fun a b => by funext i; simp }

theorem grPiNatHom_of (e : M ≃+ (Fin n → ℕ)) (m : M) :
    grPiNatHom e (GrothendieckAddGroup.of m) = fun i => (e m i : ℤ) := by
  rw [grPiNatHom, lift_of]
  rfl

theorem grPiNatHom_bijective (e : M ≃+ (Fin n → ℕ)) : Function.Bijective (grPiNatHom e) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, b⟩, h⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).surj x
    change x + GrothendieckAddGroup.of (b : M) = GrothendieckAddGroup.of a at h
    have h' := congrArg (grPiNatHom e) h
    rw [map_add, hx, zero_add, grPiNatHom_of, grPiNatHom_of] at h'
    have : (b : M) = a := e.injective (funext fun i => by exact_mod_cast congrFun h' i)
    rw [this] at h
    simpa using h
  · intro y
    refine ⟨GrothendieckAddGroup.of (e.symm fun i => (y i).toNat) -
      GrothendieckAddGroup.of (e.symm fun i => (-y i).toNat), ?_⟩
    rw [map_sub, grPiNatHom_of, grPiNatHom_of]
    funext i
    simp only [AddEquiv.apply_symm_apply, Pi.sub_apply]
    exact Int.toNat_sub_toNat_neg (y i)

/-- `G(M) ≃+ ℤⁿ` when `M ≃+ ℕⁿ`. -/
noncomputable def grPiNatEquiv (e : M ≃+ (Fin n → ℕ)) : GrothendieckAddGroup M ≃+ (Fin n → ℤ) :=
  AddEquiv.ofBijective (grPiNatHom e) (grPiNatHom_bijective e)

theorem grPiNatEquiv_of (e : M ≃+ (Fin n → ℕ)) (m : M) :
    grPiNatEquiv e (GrothendieckAddGroup.of m) = fun i => (e m i : ℤ) :=
  grPiNatHom_of e m

/-- The image of `M` in `G(M) ≅ ℤⁿ` is the cone `ℕⁿ`. -/
theorem grPiNatEquiv_cone (e : M ≃+ (Fin n → ℕ)) :
    Set.range (fun m : M => grPiNatEquiv e (GrothendieckAddGroup.of m)) =
      {x : Fin n → ℤ | ∀ i, 0 ≤ x i} := by
  ext x
  constructor
  · rintro ⟨m, rfl⟩ i
    simp only [grPiNatEquiv_of]
    exact Int.natCast_nonneg _
  · intro hx
    refine ⟨e.symm fun i => (x i).toNat, ?_⟩
    simp only [grPiNatEquiv_of, AddEquiv.apply_symm_apply]
    funext i
    exact Int.toNat_of_nonneg (hx i)

end PiNat

end KTheoryLab
