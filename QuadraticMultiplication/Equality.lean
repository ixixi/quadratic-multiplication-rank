module

public import QuadraticMultiplication.Doubling

/-!
# Equality at the doubling step beyond interpolation

All orthogonality here is for the bilinear pairing without conjugation.
-/

@[expose] public section

namespace QuadraticMultiplication
open Module Finset

variable {t N : ℕ} {K : Type*} [Field K] {z : Fin t → Fin N → K} {w : Fin N → K}

private theorem lower_iff (h : EndpointData z w) (I : Finset (Fin t))
    (hi : I.Nonempty) (hp : I ≠ univ) (hs : partialDim z I + partialDim z Iᶜ = N + 2)
    (x : Fin N → K) :
    x ∈ lowerSpace z I ↔ ∀ y ∈ upperSpace z Iᶜ, weightedPair w x y = 0 := by
  have hinc : (lowerSpace z I).map (weightedPair w) ≤ (upperSpace z Iᶜ).dualAnnihilator := by
    rintro _ ⟨v, hv, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr fun _ hy => h.lower_orthogonal I hv hy
  have he : (lowerSpace z I).map (weightedPair w) = (upperSpace z Iᶜ).dualAnnihilator := by
    apply Submodule.eq_of_le_of_finrank_eq hinc
    let e := LinearEquiv.ofInjectiveOfFinrankEq (weightedPair w)
      (weightedPair_injective h.hw) (by rw [Subspace.dual_finrank_eq])
    have hc := e.finrank_map_eq (lowerSpace z I)
    change finrank K ((lowerSpace z I).map (weightedPair w)) = finrank K (lowerSpace z I) at hc
    have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (upperSpace z Iᶜ)
    rw [finrank_pi, Fintype.card_fin] at hd
    have hl := h.lower_dim I hi hp
    have hu := h.upper_dim Iᶜ (by simpa [Finset.nonempty_iff_ne_empty] using hp)
      (by simpa [Finset.nonempty_iff_ne_empty] using hi)
    rw [hc]
    apply Nat.add_left_cancel (n := finrank K (upperSpace z Iᶜ))
    exact Eq.trans (show finrank K (upperSpace z Iᶜ) + finrank K (lowerSpace z I) = N by omega) hd.symm
  refine ⟨fun hx _ hy => h.lower_orthogonal I hx hy, fun hx => ?_⟩
  have hm : weightedPair w x ∈ (upperSpace z Iᶜ).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).mpr hx
  rw [← he] at hm
  obtain ⟨v,hv,hve⟩ := hm
  rwa [← weightedPair_injective h.hw hve]

/-- An equality in the dimension cap identifies the whole orthogonal space,
for arbitrary vectors of the ambient row space. -/
theorem EndpointData.intersection_iff (h : EndpointData z w) (I : Finset (Fin t))
    (hi : I.Nonempty) (hp : I ≠ univ) (hs : partialDim z I + partialDim z Iᶜ = N + 2)
    (x : Fin N → K) :
    x ∈ lowerSpace z I ⊓ upperSpace z I ↔
      ∀ y ∈ partialSpace z Iᶜ, weightedPair w x y = 0 := by
  have hsum : weightedPair w x 1 = ∑ j, w j * x j := by simp [weightedPair_apply]
  constructor
  · rintro ⟨ha,hb⟩ y hy
    obtain ⟨v,hv,u,hu,rfl⟩ := Submodule.mem_sup.mp (partial_le_upper_sup_one z Iᶜ hy)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_add, map_smul, hsum, h.upper_sum I hp hb, smul_zero, add_zero]
    exact h.lower_orthogonal I ha hv
  · intro hx
    have ha := (lower_iff h I hi hp hs x).mpr fun _ hy => hx _ (upper_le_partial z Iᶜ hy)
    refine ⟨ha,h.mem_upper I hp (lower_le_partial z I ha) ?_⟩
    rw [← hsum]
    exact hx _ (Submodule.subset_span ⟨∅, empty_subset _, prod_empty⟩)

namespace Doubling

/-- On a remaining set J, a repeated class must retain an axis outside that
class which supplies the two-block dimension bound. The condition is vacuous
for a set of pairwise nonproportional axes. -/
def Protects (z : Fin t → Fin N → K) (J : Finset (Fin t)) (y : Fin t) : Prop :=
  ∀ i ∈ J, ∀ k ∈ J, i ≠ k → axisProportional z i k →
    ¬axisProportional z i y ∧ ∀ B : Finset (Fin t),
      (∀ j ∈ B, axisProportional z i j) → 2 * (#B + 1) ≤ partialDim z (insert y B)

/-- The two alternatives for the axes left after a prefix of the selection. -/
def Remaining (z : Fin t → Fin N → K) (J : Finset (Fin t)) : Prop :=
  (∀ x, ∃ i ∈ J, axisProportional z x i) ∨
    (2 ≤ #J ∧ ∃ y ∈ J, Protects z J y)

/-- The companion conclusion for all axes, as supplied by the block argument. -/
def HasCompanions (z : Fin t → Fin N → K) : Prop :=
  ∀ x, ∃ v, ¬axisProportional z x v ∧ ∀ y, axisProportional z v y →
    ∀ B : Finset (Fin t), (∀ j ∈ B, axisProportional z x j) →
      #B + 2 ≤ t ∧ 2 * (#B + 1) ≤ partialDim z (insert y B)

private theorem erase_copy {J : Finset (Fin t)} (h : ∀ x, ∃ i ∈ J, axisProportional z x i)
    {i k : Fin t} (hk : k ∈ J) (hne : i ≠ k) (hp : axisProportional z i k) :
    ∀ x, ∃ j ∈ J.erase i, axisProportional z x j := by
  intro x
  obtain ⟨j,hj,hx⟩ := h x
  by_cases e : j = i
  · subst j
    exact ⟨k,mem_erase.mpr ⟨hne.symm,hk⟩,(proportional_equiv z).trans hx hp⟩
  exact ⟨j,mem_erase.mpr ⟨e,hj⟩,hx⟩

/-- Either the remaining part is already large enough, or both members of a
nonproportional pair can be removed individually without losing the reserve. -/
private def CanFinish (z : Fin t → Fin N → K) (J : Finset (Fin t)) : Prop :=
  2 ≤ #J ∧ (2 * #J ≤ partialDim z J ∨ (3 ≤ #J ∧
    ∃ i ∈ J, ∃ k ∈ J, ¬axisProportional z i k ∧
      Remaining z (J.erase i) ∧ Remaining z (J.erase k)))

private theorem protected_finish (h : EndpointData z w) (ht : 4 ≤ t)
    {J : Finset (Fin t)} (hc : 2 ≤ #J) {y : Fin t} (hy : y ∈ J)
    (hp : Protects z J y) : CanFinish z J := by
  have ep := proportional_equiv z
  refine ⟨hc,?_⟩
  by_cases h2 : #J = 2
  · left
    obtain ⟨i,k,hik,e⟩ := card_eq_two.mp h2
    have np : ¬axisProportional z i k := by
      intro p
      have hn := (hp i (by simp [e]) k (by simp [e]) hik p).1
      simp only [e,mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact hn (ep.refl _)
      · exact hn p
    rw [h2,e]
    exact h.pair_dim (by omega) i k np
  have big : 3 ≤ #J := by omega
  have rm (i) (hi : i ∈ J.erase y) : Remaining z (J.erase i) := by
    obtain ⟨hiy,hi⟩ := mem_erase.mp hi
    right
    refine ⟨by rw [card_erase_of_mem hi]; omega, y,mem_erase.mpr ⟨hiy.symm,hy⟩,?_⟩
    exact fun a ha b hb => hp a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
  by_cases p : ∀ i ∈ J.erase y, ∀ k ∈ J.erase y, axisProportional z i k
  · left
    have hd := card_erase_of_mem hy
    obtain ⟨i,hi,k,hk,hik⟩ := one_lt_card.mp (show 1 < #(J.erase y) by omega)
    have hh := (hp i (mem_of_mem_erase hi) k (mem_of_mem_erase hk) hik (p i hi k hk)).2
      (J.erase y) (p i hi)
    rw [insert_erase hy] at hh
    omega
  push Not at p
  obtain ⟨i,hi,k,hk,hp'⟩ := p
  exact Or.inr ⟨big,i,mem_of_mem_erase hi,k,mem_of_mem_erase hk,hp',rm i hi,rm k hk⟩

private theorem remaining_finish (h : EndpointData z w) (ht : 4 ≤ t)
    (hc : HasCompanions z) {J : Finset (Fin t)} (hr : Remaining z J) :
    CanFinish z J := by
  rcases hr with r|⟨hj,y,hy,hp⟩
  case inr => exact protected_finish h ht hj hy hp
  have ep := proportional_equiv z
  by_cases only : ∃ x, ∀ i ∈ J, ∀ k ∈ J, i ≠ k → axisProportional z i k →
      axisProportional z x i
  · obtain ⟨x,rep⟩ := only
    obtain ⟨v,hv,hcomp⟩ := hc x
    obtain ⟨u,hu,hxu⟩ := r x
    obtain ⟨y,hy,hvy⟩ := r v
    have hxy : ¬axisProportional z x y := fun e => hv (ep.trans e (ep.symm hvy))
    have hj : 1 < #J := one_lt_card.mpr ⟨u,hu,y,hy,by rintro rfl; exact hxy hxu⟩
    apply protected_finish h ht hj hy
    intro i hi k hk hik hp
    have hxi := rep i hi k hk hik hp
    exact ⟨fun he => hxy (ep.trans hxi he),fun B hb =>
      (hcomp y hvy B fun j hj => ep.trans hxi (hb j hj)).2⟩
  push Not at only
  obtain ⟨i,hi,k,hk,hik,hp,_⟩ := only ⟨0,by omega⟩
  obtain ⟨u,hu,v,hv,huv,hq,hno⟩ := only i
  have hiu : i ≠ u := by rintro rfl; exact hno (ep.refl _)
  have hku : k ≠ u := by rintro rfl; exact hno hp
  have hj : 2 < #J := two_lt_card.mpr ⟨i,hi,k,hk,u,hu,hik,hiu,hku⟩
  exact ⟨by omega, Or.inr ⟨hj,i,hi,u,hu,hno,Or.inl (erase_copy r hk hik hp),Or.inl (erase_copy r hv huv hq)⟩⟩

/-- For a nonempty prefix, twice the remaining cardinality plus the current
dimension is at most N+2. No assumption of rapid growth on the prefix. -/
theorem remaining_bound (h : EndpointData z w) (ht : 4 ≤ t) (hc : HasCompanions z)
    (J : Finset (Fin t)) (hp : J ≠ univ) (hr : Remaining z J) :
    partialDim z Jᶜ + 2 * #J ≤ N + 2 := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    obtain ⟨two,done|⟨big,i,hi,k,hk,hik,ri,rk⟩⟩ := remaining_finish h ht hc hr
    · have hd := h.cap J (card_pos.mp (by omega)) hp
      omega
    have hh : #Jᶜ + 3 ≤ t := by rw [card_compl,Fintype.card_fin]; omega
    have apply_erase (u : Fin t) (hu : u ∈ J) (hru : Remaining z (J.erase u))
        (hg : partialDim z Jᶜ + 2 ≤ partialDim z (insert u Jᶜ)) :
        partialDim z Jᶜ + 2 * #J ≤ N + 2 := by
      have hu' : J.erase u ≠ univ := fun e => (notMem_erase u J) (e.symm ▸ mem_univ u)
      have hb := ih (J.erase u) (erase_ssubset hu) hu' hru
      rw [compl_erase,card_erase_of_mem hu] at hb
      omega
    have hg := h.growth_step Jᶜ (by simpa [Finset.nonempty_iff_ne_empty] using hp)
      hh i (by simpa using hi) k (by simpa using hk) hik
    exact hg.elim (apply_erase i hi ri) (apply_erase k hk rk)

/-- Two or more pairwise nonproportional axes meet the second alternative. -/
theorem remaining_of_pairwise {J : Finset (Fin t)} (hj : 2 ≤ #J)
    (hp : ∀ i ∈ J, ∀ k ∈ J, i ≠ k → ¬axisProportional z i k) :
    Remaining z J := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #J by omega)
  exact Or.inr ⟨hj,y,hy,fun i hi k hk ne he => (hp i hi k hk ne he).elim⟩

/-- The two conclusions at one side of a split. -/
def Tight (z : Fin t → Fin N → K) (w : Fin N → K) (I : Finset (Fin t)) : Prop :=
  partialDim z I = 2 * #I ∧ ∀ x : Fin N → K,
    x ∈ lowerSpace z I ⊓ upperSpace z I ↔ ∀ y ∈ partialSpace z Iᶜ, weightedPair w x y = 0

theorem tight_of_split (h : EndpointData z w) (hn : N + 2 = 2 * t)
    (I : Finset (Fin t)) (hi : I.Nonempty) (hp : I ≠ univ)
    (ha : 2 * #I ≤ partialDim z I) (hb : 2 * #Iᶜ ≤ partialDim z Iᶜ) :
    Tight z w I ∧ Tight z w Iᶜ := by
  have hcap := h.cap I hi hp
  have he := card_compl I
  have hcard := card_le_univ I
  rw [Fintype.card_fin] at he hcard
  have hs : partialDim z I + partialDim z Iᶜ = N + 2 := by omega
  refine ⟨⟨by omega,h.intersection_iff I hi hp hs⟩,by omega,?_⟩
  exact h.intersection_iff Iᶜ (by simpa [Finset.nonempty_iff_ne_empty] using hp)
    (by simpa [Finset.nonempty_iff_ne_empty] using hi) (by rw [compl_compl,add_comm]; exact hs)

end Doubling

open Doubling

variable {F : Type*} [Field F] [Algebra F K]
    {l : K →ₗ[F] F} {f : Fin N → Fin t → K →ₗ[F] F}

variable [FiniteDimensional F K] [Finite F]

/-- Bound a nonempty set of axes in any shortest formula beyond interpolation.
The complement may be a reserve from any phase, or meet the final size bound. -/
theorem shortest_partial_bound [NeZero t] (hl : l ≠ 0) (hd : finrank F K = 2)
    (ht : Nat.card F + 2 ≤ t)
    (hf : ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (hmin : N ≤ rank l t) (I : Finset (Fin t)) (hi : I.Nonempty)
    (hr : Remaining (kernelLabels f) Iᶜ ∨
      (I ≠ univ ∧ 2 * #Iᶜ ≤ partialDim (kernelLabels f) Iᶜ)) :
    partialDim (kernelLabels f) I + 2 * #Iᶜ ≤ N + 2 := by
  obtain ⟨w,h,hker,_⟩ := endpoints_kernelLabels hl hd hf hmin
  rcases hr with r|⟨hp,hb⟩
  · have hq : 1 < Nat.card F := Finite.one_lt_card
    have he := remaining_bound h (by omega) (companion hl hd hf hker ht) Iᶜ
      (by simpa [Finset.nonempty_iff_ne_empty] using hi) r
    rwa [compl_compl] at he
  exact (Nat.add_le_add_left hb _).trans (h.cap I hi hp)

/-- Every formula of length twice the number of inputs at the doubling point
admits a split. Every split satisfying the two lower bounds is tight on both
sides, for the same kernel labels, weights and summands. -/
theorem doubling_structure (hl : l ≠ 0) (hd : finrank F K = 2)
    (ht : t = Nat.card F + 2) (hn : N = 2 * (Nat.card F + 1))
    (hf : ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i)) :
    ∃ w, EndpointData (kernelLabels f) w ∧
      (∀ (j : Fin N) (x : Fin t → K), algebraMap F K (∏ i, f j i (x i)) =
        w j * ∏ i, (x i + kernelLabels f i j * x i ^ Nat.card F)) ∧
      (∃ I : Finset (Fin t), I.Nonempty ∧ I ≠ univ ∧
        Tight (kernelLabels f) w I ∧ Tight (kernelLabels f) w Iᶜ) ∧
      (∀ I : Finset (Fin t), I.Nonempty → I ≠ univ →
        2 * #I ≤ partialDim (kernelLabels f) I → 2 * #Iᶜ ≤ partialDim (kernelLabels f) Iᶜ →
        Tight (kernelLabels f) w I ∧ Tight (kernelLabels f) w Iᶜ) := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have : NeZero t := ⟨by omega⟩
  have hmin : N ≤ rank l t := by subst t; rw [rank_doubling hl hd,hn]
  obtain ⟨w,h,hker,hrow⟩ := endpoints_kernelLabels hl hd hf hmin
  obtain ⟨I,hi,hp,ha,hb⟩ := split_axes (by omega) (proportional_equiv (kernelLabels f))
    (h.single_dim (by omega)) (h.pair_dim (by omega)) h.growth_step (companion hl hd hf hker ht.ge)
  have hh := tight_of_split h (by omega)
  exact ⟨w,h,hrow,⟨I,hi,hp,hh I hi hp ha hb⟩,hh⟩

/-- All admissible prefixes obey the upper bound, even if chosen in an
arbitrary order or before imposing a lower bound on their growth. -/
theorem doubling_prefix (hl : l ≠ 0) (hd : finrank F K = 2)
    (ht : t = Nat.card F + 2) (hn : N = 2 * (Nat.card F + 1))
    (hf : ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (I : Finset (Fin t)) (hi : I.Nonempty)
    (hr : Remaining (kernelLabels f) Iᶜ ∨
      (I ≠ univ ∧ 2 * #Iᶜ ≤ partialDim (kernelLabels f) Iᶜ)) :
    partialDim (kernelLabels f) I ≤ 2 * #I := by
  have : NeZero t := ⟨by omega⟩
  have hmin : N ≤ rank l t := by subst t; rw [rank_doubling hl hd,hn]
  have hb := shortest_partial_bound hl hd ht.ge hf hmin I hi hr
  rw [card_compl,Fintype.card_fin] at hb
  omega

/-- In particular an arbitrary nonempty seed may leave one representative
of every proportionality class. -/
theorem doubling_seed (hl : l ≠ 0) (hd : finrank F K = 2)
    (ht : t = Nat.card F + 2) (hn : N = 2 * (Nat.card F + 1))
    (hf : ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (I : Finset (Fin t)) (hi : I.Nonempty)
    (hr : ∀ x, ∃ i ∉ I, axisProportional (kernelLabels f) x i) :
    partialDim (kernelLabels f) I ≤ 2 * #I := by
  refine doubling_prefix hl hd ht hn hf I hi (Or.inl (Or.inl ?_))
  simpa using hr

/-- Only the last complement has to be admissible. Every intervening
increment of at least two must then have been exactly two. -/
theorem Doubling.exact_step (hl : l ≠ 0) (hd : finrank F K = 2)
    (ht : t = Nat.card F + 2) (hn : N = 2 * (Nat.card F + 1))
    (hf : ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (A : ℕ → Finset (Fin t)) {m : ℕ} (hm : 1 ≤ m)
    (hfirst : #(A 1) = 1) (hlast : #(A m) = m)
    (hr : Remaining (kernelLabels f) (A m)ᶜ ∨
      (A m ≠ univ ∧ 2 * #(A m)ᶜ ≤ partialDim (kernelLabels f) (A m)ᶜ))
    (hg : ∀ k, 1 ≤ k → k < m →
      partialDim (kernelLabels f) (A k) + 2 ≤ partialDim (kernelLabels f) (A (k+1))) :
    (∀ k, 1 ≤ k → k ≤ m → partialDim (kernelLabels f) (A k) = 2 * k) ∧
    (∀ k, 1 ≤ k → k < m →
      partialDim (kernelLabels f) (A (k+1)) = partialDim (kernelLabels f) (A k) + 2) := by
  obtain ⟨w,h,_⟩ := doubling_structure hl hd ht hn hf
  have h1 : 2 ≤ partialDim (kernelLabels f) (A 1) := by
    obtain ⟨i,hi⟩ := card_eq_one.mp hfirst
    rw [hi]
    exact h.single_dim (by omega) i
  have hend := doubling_prefix hl hd ht hn hf (A m) (card_pos.mp (by omega)) hr
  have growth (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m) :
      partialDim (kernelLabels f) (A i) + 2 * j ≤ partialDim (kernelLabels f) (A j) + 2 * i := by
    induction j,hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      have := hg j (by omega) hj
      have := ih (by omega)
      omega
  have he (k) (hk : 1 ≤ k) (hk' : k ≤ m) :
      partialDim (kernelLabels f) (A k) = 2 * k := by
    have := growth 1 k le_rfl hk hk'
    have := growth k m hk hk' le_rfl
    omega
  refine ⟨he,fun k hk hk' => ?_⟩
  rw [he (k+1) (by omega) hk',he k hk hk'.le]
  omega

namespace Doubling

/-- Every possible remaining size at least two can either cover all classes
or consist of mutually nonproportional axes. -/
theorem exists_remaining (z : Fin t → Fin N → K) (n : ℕ) (hn : 2 ≤ n) (hnt : n ≤ t) :
    ∃ J : Finset (Fin t), #J = n ∧ Remaining z J := by
  classical
  let R (J : Finset (Fin t)) := ∀ x, ∃ i ∈ J, axisProportional z x i
  let A := univ.filter R
  have mem (J) : J ∈ A ↔ R J := by simp [A]
  have hA : A.Nonempty := ⟨univ,(mem _).mpr
    fun x => ⟨x,mem_univ _,(proportional_equiv z).refl x⟩⟩
  obtain ⟨U,hu,hmin⟩ := A.exists_min_image card hA
  have rep := (mem U).mp hu
  rcases le_total (#U) n with h|h
  · obtain ⟨J,hj,_,he⟩ := exists_subsuperset_card_eq (subset_univ U) h
      (by simpa using hnt)
    refine ⟨J,he,Or.inl fun x => ?_⟩
    obtain ⟨i,hi,hx⟩ := rep x
    exact ⟨i,hj hi,hx⟩
  obtain ⟨J,hj,he⟩ := exists_subset_card_eq h
  refine ⟨J,he,remaining_of_pairwise (by omega) ?_⟩
  intro i hi k hk ne hp
  have hrep : R (U.erase i) := erase_copy rep (hj hk) ne hp
  exact (card_lt_card (erase_ssubset (hj hi))).not_ge (hmin _ ((mem _).mpr hrep))

/-- A drop below the number of squarefree products forces a relation among
the products indexed by subsets, even if some vectors already coincide. -/
theorem dependent_of_partialDim {I : Finset (Fin t)} (h : partialDim z I < 2 ^ #I) :
    ¬ LinearIndependent K (fun J : ↥I.powerset => ∏ i ∈ (J : Finset (Fin t)), z i) := by
  intro hin
  have hs : Submodule.span K
      (Set.range (fun J : ↥I.powerset => ∏ i ∈ (J : Finset (Fin t)), z i)) ≤ partialSpace z I := by
    apply Submodule.span_mono
    rintro _ ⟨J,rfl⟩
    exact ⟨J,mem_powerset.mp J.property,rfl⟩
  have he := Submodule.finrank_mono hs
  rw [finrank_span_eq_card hin,Fintype.card_coe,card_powerset] at he
  exact h.not_ge he

end Doubling

/-- For each k there is a k-axis subspace whose dimension is at most twice
k plus the excess of the actual length over the twice-input-count bound. -/
theorem exists_small_partial [NeZero t] (hl : l ≠ 0) (hd : finrank F K = 2)
    (ht : Nat.card F + 2 ≤ t)
    (hf : ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (hmin : N ≤ rank l t) (k : ℕ) (hk : 0 < k) (hk' : k + 2 ≤ t) :
    ∃ I : Finset (Fin t), #I = k ∧ Remaining (kernelLabels f) Iᶜ ∧
      partialDim (kernelLabels f) I + 2 * t ≤ N + 2 + 2 * k := by
  obtain ⟨J,hj,hr⟩ := exists_remaining (kernelLabels f) (t-k) (by omega) (by omega)
  have hk'' : #Jᶜ = k := by rw [card_compl,Fintype.card_fin,hj]; omega
  have hr' : Remaining (kernelLabels f) Jᶜᶜ := by rwa [compl_compl]
  have hb := shortest_partial_bound hl hd ht hf hmin Jᶜ (card_pos.mp (by omega)) (Or.inl hr')
  rw [compl_compl] at hb
  exact ⟨Jᶜ,hk'',hr',by omega⟩

/-- At the true doubling length a triple with at least two missing
dimensions exists whenever the base field has at least three elements. -/
theorem doubling_dependent_triple (hl : l ≠ 0) (hd : finrank F K = 2)
    (hq : 3 ≤ Nat.card F) (ht : t = Nat.card F + 2) (hn : N = 2 * (Nat.card F + 1))
    (hf : ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i)) :
    ∃ I : Finset (Fin t), #I = 3 ∧ partialDim (kernelLabels f) I ≤ 6 ∧
      ¬LinearIndependent K (fun J : ↥I.powerset =>
        ∏ i ∈ (J : Finset (Fin t)), kernelLabels f i) := by
  have : NeZero t := ⟨by omega⟩
  have hmin : N ≤ rank l t := by subst t; rw [rank_doubling hl hd,hn]
  obtain ⟨I,hi,_,hb⟩ := exists_small_partial hl hd ht.ge hf hmin 3 (by decide) (by omega)
  exact ⟨I,hi,by omega,dependent_of_partialDim (by rw [hi]; omega)⟩

end QuadraticMultiplication
