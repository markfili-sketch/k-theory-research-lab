/-
K-Theory Research Lab — regular rings are reduced (used in THM-030).

* `isDomain_of_isRegularLocalRing`: a regular local ring is a domain;
* `isReduced_of_isRegularRing`: a regular ring is reduced;
* `dual_not_isRegularRing`: `S[ε]` is not regular if `S ≠ 0`.

"Regular" is Mathlib's `IsRegularRing`: noetherian, and the localization at every prime is a regular
local ring. The proof is the classical induction on the dimension; it is also in Tau Ceti
(`TauCeti.IsRegularLocalRing.isDomain`), which is not used here.
-/
import KTheoryLab.FiniteGeneration
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.LocalProperties.Reduced

open IsLocalRing

universe u

namespace KTheoryLab

/-- In a noetherian local ring whose dimension is not zero, some element of the maximal ideal is
neither in its square nor in a minimal prime. -/
theorem exists_mem_maximalIdeal_notMem {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (h : ringKrullDim R ≠ 0) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ ∀ P ∈ minimalPrimes R, x ∉ P := by
  classical
  have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
  by_contra! hc
  have hsub : (maximalIdeal R : Set R) ⊆
      ⋃ i ∈ (↑(insert (maximalIdeal R ^ 2) hfin.toFinset) : Set (Ideal R)), (i : Set R) := by
    intro x hx
    by_cases h2 : x ∈ maximalIdeal R ^ 2
    · exact Set.mem_biUnion (by simp) h2
    · obtain ⟨P, hP, hxP⟩ := hc x hx h2
      exact Set.mem_biUnion (by simp [hP]) hxP
  obtain ⟨J, hJ, hle⟩ := (Ideal.subset_union_prime (f := fun i : Ideal R => i)
    (maximalIdeal R ^ 2) (maximalIdeal R ^ 2) (fun i hi h1 _ => by
      rw [Finset.mem_insert, Set.Finite.mem_toFinset] at hi
      exact (hi.resolve_left h1).1.1)).1 hsub
  rw [Finset.mem_insert, Set.Finite.mem_toFinset] at hJ
  rcases hJ with rfl | hJ
  · have hbot : maximalIdeal R = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal R) (maximalIdeal R)
        (IsNoetherian.noetherian _) (by rwa [smul_eq_mul, ← pow_two])
        (IsLocalRing.ringJacobson_eq_maximalIdeal (R := R)).ge
    exact h (ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.2 hbot))
  · have := hJ.1.1
    have hJm : J = maximalIdeal R := le_antisymm (le_maximalIdeal hJ.1.1.ne_top) hle
    apply h
    rw [← maximalIdeal_height_eq_ringKrullDim, ← hJm, Ideal.height_eq_zero_iff.2 hJ]
    rfl

theorem le_of_succ_le_add_one {n : ℕ} {d : WithBot ℕ∞}
    (h : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ d + 1) : (n : WithBot ℕ∞) ≤ d := by
  induction d using WithBot.recBotCoe with
  | bot => exact absurd (by simp at h) (WithBot.coe_ne_bot (a := ((n + 1 : ℕ) : ℕ∞)))
  | coe d =>
    induction d using ENat.recTopCoe with
    | top => exact WithBot.coe_le_coe.2 le_top
    | coe d =>
      have h' : n + 1 ≤ d + 1 := by exact_mod_cast h
      exact_mod_cast Nat.le_of_succ_le_succ h'

theorem finrank_pos_of_mem {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (W : Submodule k V) {v : V} (hv : v ∈ W) (h0 : v ≠ 0) :
    0 < Module.finrank k W :=
  Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, hv⟩, fun h => h0 (congrArg Subtype.val h)⟩

theorem isDomain_of_spanFinrank (n : ℕ) : ∀ (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R], (maximalIdeal R).spanFinrank = n → ringKrullDim R = n → IsDomain R := by
  induction n with
  | zero =>
    intro R _ _ _ h1 _
    have hbot : maximalIdeal R = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).1 h1
    exact (isField_iff_maximalIdeal_eq.2 hbot).isDomain
  | succ n ih =>
    intro R _ _ _ h1 h2
    obtain ⟨x, hx, hx2, hxP⟩ := exists_mem_maximalIdeal_notMem (R := R)
      (by rw [h2]; exact_mod_cast Nat.succ_ne_zero n)
    have hne : Ideal.span {x} ≠ ⊤ := fun h =>
      (maximalIdeal.isMaximal R).ne_top
        (top_le_iff.1 (h ▸ (Ideal.span_singleton_le_iff_mem _).2 hx))
    have : Nontrivial (R ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.2 hne
    have : IsLocalRing (R ⧸ Ideal.span {x}) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective
    have : IsLocalHom (algebraMap R (R ⧸ Ideal.span {x})) :=
      Function.Surjective.isLocalHom _ Ideal.Quotient.mk_surjective
    have e1 := IsLocalRing.spanFinrank_maximalIdeal_add_finrank_eq_of_surjective (R := R)
      (S := R ⧸ Ideal.span {x}) Ideal.Quotient.mk_surjective
    have e2 : 0 < Module.finrank (ResidueField R)
        ((Submodule.comap (maximalIdeal R).subtype
          (RingHom.ker (algebraMap R (R ⧸ Ideal.span {x})))).map (toCotangentSpace R)) := by
      refine finrank_pos_of_mem _ (v := toCotangentSpace R ⟨x, hx⟩) (Submodule.mem_map_of_mem ?_)
        fun h => hx2 ((Ideal.toCotangent_eq_zero _ ⟨x, hx⟩).1 h)
      show algebraMap R (R ⧸ Ideal.span {x}) x = 0
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self x)
    have e3 := ringKrullDim_le_ringKrullDim_quotient_add_encard ({x} : Set R)
      (Set.singleton_subset_iff.2 (by
        rw [SetLike.mem_coe, ← Ideal.jacobson_bot]
        exact IsLocalRing.maximalIdeal_le_jacobson _ hx))
    have e4 := ringKrullDim_le_spanFinrank_maximalIdeal (R ⧸ Ideal.span {x})
    have e5 : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank ≤ n := by omega
    have e6 : (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Ideal.span {x}) := by
      rw [h2, Set.encard_singleton] at e3
      exact le_of_succ_le_add_one e3
    have e7 : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = n :=
      le_antisymm e5 (by exact_mod_cast e6.trans e4)
    have : IsDomain (R ⧸ Ideal.span {x}) :=
      ih _ e7 (le_antisymm (by rw [← e7]; exact e4) e6)
    have hprime : (Ideal.span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 this
    obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := Ideal.span {x})
      bot_le
    have hPp : P.IsPrime := hP.1.1
    have hPbot : P = ⊥ := by
      refine Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {x}) P
        (IsNoetherian.noetherian _) (fun y hy => ?_) ?_
      · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 (hPx hy)
        rw [mul_comm]
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x)
          ((hPp.mem_or_mem hy).resolve_right (hxP P hP))
      · exact ((Ideal.span_singleton_le_iff_mem _).2 hx).trans
          (IsLocalRing.ringJacobson_eq_maximalIdeal (R := R)).ge
    rw [hPbot] at hPp
    exact IsDomain.of_bot_isPrime R

/-- A regular local ring is a domain. -/
theorem isDomain_of_isRegularLocalRing (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R :=
  isDomain_of_spanFinrank _ R rfl IsRegularLocalRing.spanFinrank_maximalIdeal.symm

/-- A regular ring is reduced. -/
theorem isReduced_of_isRegularRing (R : Type u) [CommRing R] [IsRegularRing R] : IsReduced R :=
  isReduced_ofLocalizationMaximal R fun J _ =>
    have := isDomain_of_isRegularLocalRing (Localization.AtPrime J)
    inferInstance

/-- `S[ε]` is not regular if `S ≠ 0`; this covers the three rings of THM-030. -/
theorem dual_not_isRegularRing (S : Type u) [CommRing S] [Nontrivial S] :
    ¬ IsRegularRing (DualNumber S) := fun _ =>
  dual_not_isReduced S (isReduced_of_isRegularRing _)

end KTheoryLab
