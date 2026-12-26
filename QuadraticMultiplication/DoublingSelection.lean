module

public import QuadraticMultiplication.PartialProducts

/-!
# Splitting the axes into two parts of large dimension

Minimize the remaining axes twice. The first minimum retains a representative
of every class. The second retains a companion of the repeated class.
-/

@[expose] public section

namespace QuadraticMultiplication.Doubling
open Finset

variable {t : ℕ} {P : Fin t → Fin t → Prop} {h : Finset (Fin t) → ℕ}

private def good (h : Finset (Fin t) → ℕ) (J : Finset (Fin t)) : Prop :=
  2 * #Jᶜ ≤ h Jᶜ

private def represents (P : Fin t → Fin t → Prop) (J : Finset (Fin t)) : Prop :=
  ∀ x, ∃ i ∈ J, P x i

private theorem represents_erase (ep : Equivalence P)
    {J : Finset (Fin t)} (r : represents P J)
    {i k : Fin t} (hk : k ∈ J) (hne : i ≠ k) (hp : P i k) :
    represents P (J.erase i) := by
  intro x
  obtain ⟨j, hj, hx⟩ := r x
  by_cases e : j = i
  · subst j
    exact ⟨k, mem_erase.mpr ⟨hne.symm, hk⟩, ep.trans hx hp⟩
  exact ⟨j, mem_erase.mpr ⟨e, hj⟩, hx⟩

private theorem peel
    (hsingle : ∀ i, 2 ≤ h {i})
    (hstep : ∀ I : Finset (Fin t), I.Nonempty → #I + 3 ≤ t →
      ∀ i ∉ I, ∀ k ∉ I, ¬P i k →
      h I + 2 ≤ h (insert i I) ∨ h I + 2 ≤ h (insert k I))
    (J : Finset (Fin t)) (hg : good h J) (hJ : 3 ≤ #J)
    (i : Fin t) (hi : i ∈ J) (k : Fin t) (hk : k ∈ J) (hp : ¬P i k) :
    good h (J.erase i) ∨ good h (J.erase k) := by
  unfold good at *
  rw [compl_erase, compl_erase]
  have hi' : i ∉ Jᶜ := by simpa using hi
  have hk' : k ∉ Jᶜ := by simpa using hk
  rcases Jᶜ.eq_empty_or_nonempty with he|hne
  · left
    simpa [he] using hsingle i
  have hc := card_le_univ J
  rw [Fintype.card_fin] at hc
  have hj : #(Jᶜ) + 3 ≤ t := by rw [card_compl, Fintype.card_fin]; omega
  have hw := hstep Jᶜ hne hj i hi' k hk' hp
  rw [card_insert_of_notMem hi', card_insert_of_notMem hk']
  omega

/-- At most one class still has a repeated representative. -/
private theorem one_repeated (ht : 4 ≤ t) (ep : Equivalence P)
    (reduce : ∀ J : Finset (Fin t), good h J → 3 ≤ #J →
      ∀ i ∈ J, ∀ k ∈ J, ¬P i k →
      good h (J.erase i) ∨ good h (J.erase k)) :
    ∃ J : Finset (Fin t), good h J ∧ represents P J ∧
      ∃ x, ∀ i ∈ J, ∀ k ∈ J, i ≠ k → P i k → P x i := by
  classical
  let A := univ.filter fun J => good h J ∧ represents P J
  have hA (J) : J ∈ A ↔ good h J ∧ represents P J := by simp [A]
  have hn : A.Nonempty :=
    ⟨univ, (hA _).mpr ⟨by simp [good], fun x => ⟨x,mem_univ _,ep.refl _⟩⟩⟩
  obtain ⟨J,m,hm⟩ := A.exists_min_image card hn
  obtain ⟨hg,hr⟩ := (hA J).mp m
  refine ⟨J,hg,hr,?_⟩
  by_cases twice : ∃ i ∈ J, ∃ k ∈ J, i ≠ k ∧ P i k
  · obtain ⟨i,hi,k,hk,hik,hp⟩ := twice
    refine ⟨i, ?_⟩
    intro u hu v hv huv hq
    by_contra hno
    have hiu : i ≠ u := by rintro rfl; exact hno (ep.refl _)
    have hku : k ≠ u := by rintro rfl; exact hno hp
    have hc : 2 < #J := two_lt_card.mpr ⟨i,hi,k,hk,u,hu,hik,hiu,hku⟩
    rcases reduce J hg hc i hi u hu hno with a|a
    · exact (card_lt_card (erase_ssubset hi)).not_ge
        (hm _ ((hA _).mpr ⟨a,represents_erase ep hr hk hik hp⟩))
    · exact (card_lt_card (erase_ssubset hu)).not_ge
        (hm _ ((hA _).mpr ⟨a,represents_erase ep hr hv huv hq⟩))
  exact ⟨⟨0,by omega⟩, fun i hi k hk hne hp => (twice ⟨i,hi,k,hk,hne,hp⟩).elim⟩

/-- The companion bound yields a partition into two nonempty sets.
On each piece the dimension is at least twice its size. -/
theorem split_axes (ht : 4 ≤ t) (ep : Equivalence P)
    (hsingle : ∀ i, 2 ≤ h {i})
    (hpair : ∀ i k, ¬P i k → 4 ≤ h {i,k})
    (hstep : ∀ I : Finset (Fin t), I.Nonempty → #I + 3 ≤ t →
      ∀ i ∉ I, ∀ k ∉ I, ¬P i k →
      h I + 2 ≤ h (insert i I) ∨ h I + 2 ≤ h (insert k I))
    (companion : ∀ x, ∃ w, ¬P x w ∧ ∀ y, P w y → ∀ B : Finset (Fin t),
      (∀ j ∈ B, P x j) → #B + 2 ≤ t ∧ 2 * (#B + 1) ≤ h (insert y B)) :
    ∃ I : Finset (Fin t), I.Nonempty ∧ I ≠ univ ∧
      2 * #I ≤ h I ∧ 2 * #Iᶜ ≤ h Iᶜ := by
  classical
  obtain ⟨J,hg,hr,x,rep⟩ := one_repeated ht ep (peel hsingle hstep)
  obtain ⟨w,hw,hcomp⟩ := companion x
  obtain ⟨y,hy,hy'⟩ := hr w
  have hxy : ¬P x y := fun e => hw (ep.trans e (ep.symm hy'))
  obtain ⟨u,hu,hxu⟩ := hr x
  have hc : 1 < #J := one_lt_card.mpr ⟨u,hu,y,hy,by rintro rfl; exact hxy hxu⟩
  let A := univ.filter fun I => I ⊆ J ∧ good h I ∧ y ∈ I ∧ 2 ≤ #I
  have ha (I) : I ∈ A ↔ I ⊆ J ∧ good h I ∧ y ∈ I ∧ 2 ≤ #I := by simp [A]
  obtain ⟨I,m,hm⟩ := A.exists_min_image card ⟨J,(ha _).mpr ⟨Subset.rfl,hg,hy,hc⟩⟩
  obtain ⟨his,hi,hyi,hic⟩ := (ha I).mp m
  suffices res : #I < t ∧ 2 * #I ≤ h I by
    exact ⟨I,⟨y,hyi⟩,fun e => by simp [e] at res, res.2, hi⟩
  by_cases h2 : #I = 2
  · obtain ⟨i,k,hik,e⟩ := card_eq_two.mp h2
    have hiJ : i ∈ J := his (by simp [e])
    have hkJ : k ∈ J := his (by simp [e])
    have np : ¬P i k := by
      intro hp
      apply hxy
      have hxi := rep i hiJ k hkJ hik hp
      simp only [e, mem_insert,mem_singleton] at hyi
      rcases hyi with rfl|rfl
      · exact hxi
      · exact ep.trans hxi hp
    rw [h2, e]
    exact ⟨by omega,hpair i k np⟩
  have big : 3 ≤ #I := by omega
  have stuck (i : Fin t) (hii : i ∈ I.erase y) : ¬good h (I.erase i) := by
    obtain ⟨hiy,hii⟩ := mem_erase.mp hii
    intro ge
    have hs : 2 ≤ #(I.erase i) := by rw [card_erase_of_mem hii]; omega
    exact (card_lt_card (erase_ssubset hii)).not_ge (hm _ ((ha _).mpr
      ⟨(erase_subset _ _).trans his,ge,mem_erase.mpr ⟨hiy.symm,hyi⟩,hs⟩))
  have same (i : Fin t) (hii : i ∈ I.erase y) (k : Fin t) (hkk : k ∈ I.erase y) : P i k := by
    by_contra ne
    exact (peel hsingle hstep I hi big i (mem_of_mem_erase hii) k
      (mem_of_mem_erase hkk) ne).elim (stuck i hii) (stuck k hkk)
  have he : #(I.erase y) = #I - 1 := card_erase_of_mem hyi
  obtain ⟨i,hii,k,hkk,hik⟩ := one_lt_card.mp (show 1 < #(I.erase y) by omega)
  have hxi := rep i (his (mem_of_mem_erase hii)) k (his (mem_of_mem_erase hkk))
    hik (same i hii k hkk)
  have hv := hcomp y hy' (I.erase y) fun j hj => ep.trans hxi (same i hii j hj)
  rw [insert_erase hyi, he] at hv
  omega

end QuadraticMultiplication.Doubling
