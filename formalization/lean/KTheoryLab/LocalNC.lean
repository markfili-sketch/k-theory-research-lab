/-
K-Theory Research Lab — THM-008 for arbitrary (possibly noncommutative) local rings.

Here "local" is Mathlib's `IsLocalRing`: nontrivial, and `a + b = 1` implies that `a` or `b`
is a unit; for a ring this is equivalent to having a unique maximal left ideal.

The proof is different from the paper proof (no Nakayama, no residue division ring). The key
is an exchange lemma (`exchange`): if `R × N ≅ A × B` with `R` local, then `R` splits off `A`
or `B`, and the complement is `N`. Consequences:
* a direct summand of `Rⁿ` is `≅ Rᵃ` (`free_of_summand`);
* cancellation `R × N ≅ R × N' ⇒ N ≅ N'` (`cancel_regular`), so ranks are unique;
* `V(R) ≃+ ℕ` and `K₀(R) ≃+ ℤ`, `[R] ↦ 1` (`K0.equivIntLocalNC`).
-/
import KTheoryLab.Split
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Algebra.Module.Submodule.Ker

universe u

namespace KTheoryLab

open Algebra (GrothendieckAddGroup)

variable {R : Type u} [Ring R]

section Exchange

variable {A B N : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup N] [Module R N]

/-- One half of the exchange lemma: if the component `R → A → R` is a unit, `R` splits off
`A` and the complement is `N`. -/
theorem exchange_aux (e : (R × N) ≃ₗ[R] A × B)
    (hu : IsUnit (e.symm ((e (1, 0)).1, 0)).1) :
    ∃ (A' : Type u) (_ : AddCommGroup A') (_ : Module R A'),
      Nonempty (A ≃ₗ[R] R × A') ∧ Nonempty (N ≃ₗ[R] A' × B) := by
  obtain ⟨v, hv⟩ := hu
  let p : A →ₗ[R] R :=
    (LinearMap.fst R R N).comp (e.symm.toLinearMap.comp (LinearMap.inl R A B))
  let s : R →ₗ[R] A := LinearMap.toSpanSingleton R A ((↑v⁻¹ : R) • (e (1, 0)).1)
  have hpa : ∀ a : A, p a = (e.symm (a, 0)).1 := fun _ => rfl
  have hs : ∀ r, p (s r) = r := by
    intro r
    simp only [s, LinearMap.toSpanSingleton_apply, map_smul]
    rw [hpa, ← hv, smul_eq_mul, smul_eq_mul, Units.inv_mul, mul_one]
  refine ⟨LinearMap.ker p, inferInstance, inferInstance, ⟨splitOff p s hs⟩, ⟨?_⟩⟩
  let f : N →ₗ[R] LinearMap.ker p × B :=
    { toFun := fun n => (⟨(e (0, n)).1 - s (p (e (0, n)).1), by
          rw [LinearMap.mem_ker, map_sub, hs, sub_self]⟩, (e (0, n)).2)
      map_add' := fun n n' => by
        have h : ((0 : R), n + n') = (0, n) + (0, n') := by simp
        refine Prod.ext (Subtype.ext ?_) ?_
        · simp only [h, map_add, Prod.fst_add, Submodule.coe_add]
          abel
        · simp only [h, map_add, Prod.snd_add]
      map_smul' := fun r n => by
        have h : ((0 : R), r • n) = r • (0, n) := by simp
        refine Prod.ext (Subtype.ext ?_) ?_
        · simp only [h, map_smul, Prod.smul_fst, RingHom.id_apply, Submodule.coe_smul, smul_sub]
        · simp only [h, map_smul, Prod.smul_snd, RingHom.id_apply] }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro n hn
    have h1 : (e (0, n)).1 = s (p (e (0, n)).1) :=
      sub_eq_zero.mp (congrArg Subtype.val (congrArg Prod.fst hn))
    have h2 : (e (0, n)).2 = 0 := congrArg Prod.snd hn
    have h3 : p (e (0, n)).1 = 0 := by
      have h4 : ((e (0, n)).1, (0 : B)) = e (0, n) := Prod.ext rfl h2.symm
      rw [hpa, h4, e.symm_apply_apply]
    have h5 : e (0, n) = 0 := Prod.ext (by rw [h1, h3, map_zero]; rfl) h2
    have h6 := e.injective (h5.trans (map_zero e).symm)
    exact congrArg Prod.snd h6
  · rintro ⟨⟨k, hk⟩, b⟩
    rw [LinearMap.mem_ker] at hk
    set m := e.symm (k, b) with hm
    set m' := m - e.symm (s m.1, 0) with hm'
    have h1 : m'.1 = 0 := by
      have := hs m.1
      rw [hpa] at this
      rw [hm', Prod.fst_sub, this, sub_self]
    have h2 : ((0 : R), m'.2) = m' := Prod.ext h1.symm rfl
    have h3 : e m' = (k - s m.1, b) := by
      rw [hm', map_sub, hm, e.apply_symm_apply, e.apply_symm_apply]
      ext <;> simp
    refine ⟨m'.2, Prod.ext (Subtype.ext ?_) ?_⟩
    · show (e (0, m'.2)).1 - s (p (e (0, m'.2)).1) = k
      rw [h2, h3]
      simp only [map_sub, hk, hs, zero_sub, map_neg]
      abel
    · show (e (0, m'.2)).2 = b
      rw [h2, h3]

variable [IsLocalRing R]

/-- **Exchange lemma.** `R` local, `R × N ≅ A × B`: `R` splits off `A` or `B`, and the rest
is `N`. -/
theorem exchange (e : (R × N) ≃ₗ[R] A × B) :
    (∃ (A' : Type u) (_ : AddCommGroup A') (_ : Module R A'),
      Nonempty (A ≃ₗ[R] R × A') ∧ Nonempty (N ≃ₗ[R] A' × B)) ∨
    (∃ (B' : Type u) (_ : AddCommGroup B') (_ : Module R B'),
      Nonempty (B ≃ₗ[R] R × B') ∧ Nonempty (N ≃ₗ[R] A × B')) := by
  have h : (e.symm ((e (1, 0)).1, 0)).1 + (e.symm (0, (e (1, 0)).2)).1 = 1 := by
    rw [← Prod.fst_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta,
      e.symm_apply_apply]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one h with hu | hu
  · exact Or.inl (exchange_aux e hu)
  · obtain ⟨B', _, _, ⟨f⟩, ⟨g⟩⟩ :=
      exchange_aux (e.trans (LinearEquiv.prodComm R A B)) hu
    exact Or.inr ⟨B', _, _, ⟨f⟩, ⟨g.trans (LinearEquiv.prodComm R B' A)⟩⟩

/-- A local ring has no left- but not right-invertible elements. -/
theorem mul_eq_one_symm_of_local {x y : R} (h : x * y = 1) : y * x = 1 := by
  have hi : (y * x) * (y * x) = y * x := by
    rw [mul_assoc, ← mul_assoc x y x, h, one_mul]
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (y * x) with hu | hu
  · exact hu.mul_left_cancel (by rw [hi, mul_one])
  · have h0 : y * x = 0 := hu.mul_left_cancel (by rw [sub_mul, one_mul, hi, sub_self, mul_zero])
    exfalso
    have : x = 0 := by
      calc x = (x * y) * x := by rw [h, one_mul]
        _ = 0 := by rw [mul_assoc, h0, mul_zero]
    rw [this, zero_mul] at h
    exact zero_ne_one h

/-- `R` is not isomorphic to `R × A'` unless `A' = 0`. -/
theorem subsingleton_of_regular_equiv (e : R ≃ₗ[R] R × A) : Subsingleton A := by
  set x : R := (e 1).1
  set y : R := e.symm (1, 0)
  have hyx : y * x = 1 := by
    have : e (y • 1) = (1, 0) := by simp [y]
    rw [map_smul] at this
    exact congrArg Prod.fst this
  have hxy := mul_eq_one_symm_of_local hyx
  refine ⟨fun a b => ?_⟩
  have key : ∀ a : A, a = 0 := by
    intro a
    set z : R := e.symm (0, a)
    have hz : e (z • 1) = (0, a) := by simp [z]
    have hzx : z * x = 0 := by
      rw [map_smul] at hz
      exact congrArg Prod.fst hz
    have hz0 : z = 0 := by rw [← mul_one z, ← hxy, ← mul_assoc, hzx, zero_mul]
    rw [hz0, zero_smul, map_zero] at hz
    exact (congrArg Prod.snd hz).symm
  rw [key a, key b]

/-- **Cancellation of `R`** over a local ring. -/
theorem cancel_regular (e : (R × N) ≃ₗ[R] R × B) : Nonempty (N ≃ₗ[R] B) := by
  rcases exchange e with ⟨A', _, _, ⟨f⟩, ⟨g⟩⟩ | ⟨B', _, _, ⟨f⟩, ⟨g⟩⟩
  · haveI := subsingleton_of_regular_equiv f
    haveI : Unique A' := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
    exact ⟨g.trans LinearEquiv.uniqueProd⟩
  · exact ⟨g.trans f.symm⟩

variable (R) in
/-- `Rⁿ⁺¹ ≅ R × Rⁿ`. -/
def consEquiv (n : ℕ) : (R × (Fin n → R)) ≃ₗ[R] (Fin (n + 1) → R) :=
  Fin.consLinearEquiv R (fun _ : Fin (n + 1) => R)

/-- Over a local ring a direct summand of `Rⁿ` is `≅ Rᵃ`. -/
theorem free_of_summand : ∀ (n : ℕ) {A B : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (_ : (Fin n → R) ≃ₗ[R] A × B),
    ∃ a : ℕ, Nonempty (A ≃ₗ[R] (Fin a → R))
  | 0, A, B, _, _, _, _, e => by
    haveI : Subsingleton A := ⟨fun a a' => by
      have : ((a, 0) : A × B) = (a', 0) := e.symm.injective (Subsingleton.elim _ _)
      exact congrArg Prod.fst this⟩
    exact ⟨0, ⟨LinearEquiv.ofSubsingleton _ _⟩⟩
  | n + 1, A, B, _, _, _, _, e => by
    rcases exchange ((consEquiv R n).trans e) with ⟨A', _, _, ⟨f⟩, ⟨g⟩⟩ | ⟨B', _, _, _, ⟨g⟩⟩
    · obtain ⟨a, ⟨h⟩⟩ := free_of_summand n g
      exact ⟨a + 1, ⟨f.trans (((LinearEquiv.refl R R).prodCongr h).trans (consEquiv R a))⟩⟩
    · exact free_of_summand n g

/-- Over a local ring the rank of `Rⁿ` is well defined. -/
theorem rank_unique : ∀ (n m : ℕ) (_ : (Fin n → R) ≃ₗ[R] (Fin m → R)), n = m
  | 0, 0, _ => rfl
  | 0, m + 1, e => by
    have := congrFun (e.symm.injective (Subsingleton.elim (e.symm 1) (e.symm 0))) 0
    exact absurd this one_ne_zero
  | n + 1, 0, e => by
    have := congrFun (e.injective (Subsingleton.elim (e 1) (e 0))) 0
    exact absurd this one_ne_zero
  | n + 1, m + 1, e => by
    obtain ⟨f⟩ := cancel_regular ((consEquiv R n).trans (e.trans (consEquiv R m).symm))
    rw [rank_unique n m f]

end Exchange

section V

variable (R)

/-- `n • ⟨R⟩ = ⟨Rⁿ⟩` in `V(R)`, for any ring. -/
theorem V.nsmul_regular (n : ℕ) : n • V.mk (FGProj.regular R) =
    V.mk ⟨Fin n → R, inferInstance, inferInstance, inferInstance, inferInstance⟩ := by
  induction n with
  | zero =>
    rw [zero_smul]
    exact Quotient.sound ⟨LinearEquiv.ofSubsingleton (PUnit.{u + 1}) (Fin 0 → R)⟩
  | succ n ih =>
    rw [succ_nsmul', ih]
    exact Quotient.sound ⟨consEquiv R n⟩

variable [IsLocalRing R]

theorem V.multiples_bijective_of_local :
    Function.Bijective (multiplesHom (V R) (V.mk (FGProj.regular R))) := by
  constructor
  · intro n m h
    simp only [multiplesHom_apply, V.nsmul_regular] at h
    obtain ⟨e⟩ := Quotient.exact h
    exact rank_unique n m e
  · rintro ⟨P⟩
    obtain ⟨n, Q, ⟨e⟩⟩ := exists_complement P
    obtain ⟨a, ⟨g⟩⟩ := free_of_summand n e
    refine ⟨a, ?_⟩
    simp only [multiplesHom_apply, V.nsmul_regular]
    exact Quotient.sound ⟨g.symm⟩

/-- `V(R) ≃+ ℕ` for a local ring `R`; `⟨R⟩ ↦ 1`. -/
noncomputable def V.equivNatLocal : V R ≃+ ℕ :=
  (AddEquiv.ofBijective _ (V.multiples_bijective_of_local R)).symm

theorem V.equivNatLocal_regular : V.equivNatLocal R (V.mk (FGProj.regular R)) = 1 := by
  rw [V.equivNatLocal, AddEquiv.symm_apply_eq]
  exact (one_nsmul _).symm

/-- `V.equivNatLocal` is the rank: `⟨P⟩ ↦ n` iff `P ≅ Rⁿ`. -/
theorem V.equivNatLocal_eq_iff (P : FGProj R) (n : ℕ) :
    V.equivNatLocal R (V.mk P) = n ↔ Nonempty (P.carrier ≃ₗ[R] (Fin n → R)) := by
  rw [V.equivNatLocal, AddEquiv.symm_apply_eq]
  show V.mk P = n • V.mk (FGProj.regular R) ↔ _
  rw [V.nsmul_regular, V.mk_eq_mk]

/-- **THM-008 (arbitrary local rings).** `K₀(R) ≃+ ℤ`. -/
noncomputable def K0.equivIntLocalNC : K0 R ≃+ ℤ :=
  grothendieckEquivIntOfEquivNat (V.equivNatLocal R)

/-- `[P] ↦ n` whenever `P ≅ Rⁿ`; such an `n` exists and is unique for every `P`. -/
theorem K0.equivIntLocalNC_cls (P : FGProj R) (n : ℕ) (e : P.carrier ≃ₗ[R] (Fin n → R)) :
    K0.equivIntLocalNC R (K0.cls P) = n := by
  rw [K0.equivIntLocalNC, K0.cls, grothendieckEquivIntOfEquivNat_of,
    (V.equivNatLocal_eq_iff R P n).mpr ⟨e⟩]

theorem K0.equivIntLocalNC_regular : K0.equivIntLocalNC R (K0.cls (FGProj.regular R)) = 1 := by
  rw [K0.equivIntLocalNC, K0.cls, grothendieckEquivIntOfEquivNat_of, V.equivNatLocal_regular]
  rfl

end V

end KTheoryLab
