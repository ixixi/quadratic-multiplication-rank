module

public import QuadraticMultiplication.Arcs

/-!
# A common projective coordinate from four-term relations

Shorten each of two labelled families of linear forms at a set of `d-2`
labels. If every pair of disjoint shortenings gives a full-support bilinear
relation on each remaining four-set, their normalized coordinates agree.
A third shortening set transports a coordinate between two choices on the
same axis. Thus all but one of the original labels inject into the field.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Finset

namespace CrossRatio

variable {F K J : Type*} [Field F] [AddCommGroup K] [Module F K]
    [DecidableEq J] {d : ℕ} {f g : J → K →ₗ[F] F} {A B : Finset J → J → K}
    {a b c j k : J} {S T : Finset J}

private def Exact (d : ℕ) (f : J → K →ₗ[F] F) (A : Finset J → J → K) : Prop :=
  ∀ S : Finset J, ∀ a : J, S.card = d - 2 → a ∉ S →
    ∀ j, f j (A S a) = 0 ↔ j ∈ S ∨ j = a

private theorem select (hd : 3 ≤ d)
    (h : ∀ P : Finset J, P.card = d - 1 →
      ∃ x : K, x ≠ 0 ∧ ∀ j, f j x = 0 ↔ j ∈ P) :
    ∃ A, Exact d f A := by
  have aux (S : Finset J) (a : J) : ∃ x : K, S.card = d - 2 → a ∉ S →
      ∀ j, f j x = 0 ↔ j ∈ S ∨ j = a := by
    by_cases ha : S.card = d - 2 ∧ a ∉ S
    · obtain ⟨x, _, hx⟩ := h (insert a S) (by rw [card_insert_of_notMem ha.2]; omega)
      exact ⟨x, fun _ _ j => by rw [hx, mem_insert, or_comm]⟩
    · exact ⟨0, fun hS ha' => (ha ⟨hS, ha'⟩).elim⟩
  choose A hA using aux
  exact ⟨A, hA⟩

private def coord (f : J → K →ₗ[F] F) (A : Finset J → J → K)
    (S : Finset J) (a b c j : J) : F :=
  (f j (A S a) * f c (A S b)) / (f j (A S b) * f c (A S a))

private theorem inj
    (hf : ∀ x : K, x ≠ 0 → ∀ P : Finset J, P.card = d → (∀ i ∈ P, f i x = 0) → False)
    (hA : Exact d f A) (hd : 3 ≤ d)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hjb : j ≠ b) (hkb : k ≠ b) (hS : S.card = d - 2)
    (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S) (hj : j ∉ S) (hk : k ∉ S)
    (he : coord f A S a b c j = coord f A S a b c k) : j = k := by
  by_contra hjk
  have za := hA S a hS ha
  have zb := hA S b hS hb
  have hca : f c (A S a) ≠ 0 := (za c).not.mpr (not_or.mpr ⟨hc, hac.symm⟩)
  have hcb : f c (A S b) ≠ 0 := (zb c).not.mpr (not_or.mpr ⟨hc, hbc.symm⟩)
  have hjb' : f j (A S b) ≠ 0 := (zb j).not.mpr (not_or.mpr ⟨hj, hjb⟩)
  have hkb' : f k (A S b) ≠ 0 := (zb k).not.mpr (not_or.mpr ⟨hk, hkb⟩)
  have hba : f b (A S a) ≠ 0 := (za b).not.mpr (not_or.mpr ⟨hb, hab.symm⟩)
  have hbb : f b (A S b) = 0 := (zb b).mpr (Or.inr rfl)
  have det : f j (A S b) * f k (A S a) = f j (A S a) * f k (A S b) := by
    have eq := (div_eq_div_iff (mul_ne_zero hjb' hca) (mul_ne_zero hkb' hca)).mp he
    apply mul_right_cancel₀ (mul_ne_zero hcb hca)
    calc
      _ = f k (A S a) * f c (A S b) * (f j (A S b) * f c (A S a)) := by ac_rfl
      _ = _ := eq.symm
      _ = _ := by ac_rfl
  let x := f j (A S b) • A S a - f j (A S a) • A S b
  have ev (i : J) : f i x = f j (A S b) * f i (A S a) - f j (A S a) * f i (A S b) := by
    simp only [x, map_sub, map_smul, smul_eq_mul]
  have hx : x ≠ 0 := by
    intro h
    have evb := ev b
    rw [h, map_zero, hbb, mul_zero, sub_zero] at evb
    exact mul_ne_zero hjb' hba evb.symm
  refine hf x hx (insert j (insert k S)) ?_ ?_
  · rw [card_insert_of_notMem (by simp [hjk, hj]), card_insert_of_notMem hk]
    omega
  · intro i hi
    rw [ev, sub_eq_zero]
    simp only [mem_insert] at hi
    rcases hi with rfl | rfl | hi
    · exact mul_comm _ _
    · exact det
    · rw [(za i).mpr (Or.inl hi), (zb i).mpr (Or.inl hi), mul_zero, mul_zero]

private def Compatible (d : ℕ) (f g : J → K →ₗ[F] F) : Prop :=
  ∀ W S T : Finset J, W.card = 4 → S.card = d - 2 → T.card = d - 2 →
    Disjoint W S → Disjoint W T → Disjoint S T →
    ∃ w : J → F, (∀ j ∈ W, w j ≠ 0) ∧ ∀ x y : K,
      (∀ j ∈ S, f j x = 0) → (∀ j ∈ T, g j y = 0) →
      ∑ j ∈ W, w j * f j x * g j y = 0

private theorem agree (hA : Exact d f A) (hB : Exact d g B) (h : Compatible d f g)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c)
    (hS : S.card = d - 2) (hT : T.card = d - 2)
    (hwS : Disjoint ({a,b,c,j} : Finset J) S) (hwT : Disjoint ({a,b,c,j} : Finset J) T)
    (hst : Disjoint S T) :
    coord f A S a b c j = coord g B T a b c j := by
  have ha : a ∉ ({b,c,j} : Finset J) := by simp [hab, hac, hja.symm]
  have hb : b ∉ ({c,j} : Finset J) := by simp [hbc, hjb.symm]
  have hc : c ∉ ({j} : Finset J) := by simp [hjc.symm]
  obtain ⟨w, hw, rel⟩ := h {a,b,c,j} S T
    (by rw [card_insert_of_notMem ha, card_insert_of_notMem hb, card_pair hjc.symm])
    hS hT hwS hwT hst
  simp only [disjoint_insert_left, disjoint_singleton_left] at hwS hwT
  obtain ⟨as', bs, cs, js⟩ := hwS
  obtain ⟨at', bt, ct, jt⟩ := hwT
  have fa := hA S a hS as'
  have fb := hA S b hS bs
  have ga := hB T a hT at'
  have gb := hB T b hT bt
  have r₁ := rel (A S a) (B T b) (fun i hi => (fa i).mpr (Or.inl hi))
    (fun i hi => (gb i).mpr (Or.inl hi))
  have r₂ := rel (A S b) (B T a) (fun i hi => (fb i).mpr (Or.inl hi))
    (fun i hi => (ga i).mpr (Or.inl hi))
  simp only [sum_insert ha, sum_insert hb, sum_insert hc, sum_singleton,
    (fa a).mpr (Or.inr rfl), (fb b).mpr (Or.inr rfl), (ga a).mpr (Or.inr rfl),
    (gb b).mpr (Or.inr rfl), mul_zero, zero_mul, zero_add] at r₁ r₂
  apply (div_eq_div_iff
    (mul_ne_zero ((fb j).not.mpr (not_or.mpr ⟨js, hjb⟩))
      ((fa c).not.mpr (not_or.mpr ⟨cs, hac.symm⟩)))
    (mul_ne_zero ((gb j).not.mpr (not_or.mpr ⟨jt, hjb⟩))
      ((ga c).not.mpr (not_or.mpr ⟨ct, hac.symm⟩)))).mpr
  apply mul_left_cancel₀ (hw j (by simp))
  calc
    _ = w j * f j (A S a) * g j (B T b) * (f c (A S b) * g c (B T a)) := by ac_rfl
    _ = w j * f j (A S b) * g j (B T a) * (f c (A S a) * g c (B T b)) := by
      rw [eq_neg_of_add_eq_zero_right r₁, eq_neg_of_add_eq_zero_right r₂, neg_mul, neg_mul]
      congr 1
      ac_rfl
    _ = _ := by ac_rfl

private theorem four_le (a b c j : J) : ({a,b,c,j} : Finset J).card ≤ 4 := by
  have := card_insert_le a ({b,c,j} : Finset J)
  have := card_insert_le b ({c,j} : Finset J)
  have := card_insert_le c ({j} : Finset J)
  have := card_singleton j
  omega

variable [Fintype J]

private theorem avoid (W : Finset J) (k : ℕ) (h : W.card + k ≤ Fintype.card J) :
    ∃ T : Finset J, T.card = k ∧ Disjoint W T := by
  obtain ⟨T, ht, hcard⟩ := exists_subset_card_eq
    (show k ≤ Wᶜ.card by rw [card_compl]; omega)
  exact ⟨T, hcard, disjoint_left.mpr fun _ hw ht' => mem_compl.mp (ht ht') hw⟩

private theorem invariant {U : Finset J}
    (hs : 4 + 3 * (d - 2) ≤ Fintype.card J)
    (hA : Exact d f A) (hB : Exact d g B) (h : Compatible d f g)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hjb : j ≠ b)
    (hS : S.card = d - 2) (hU : U.card = d - 2)
    (hwS : Disjoint ({a,b,c,j} : Finset J) S) (hwU : Disjoint ({a,b,c,j} : Finset J) U) :
    coord f A S a b c j = coord f A U a b c j := by
  by_cases hja : j = a
  · subst j
    have za (P : Finset J) (hp : P.card = d - 2) (ha : a ∉ P) : coord f A P a b c a = 0 := by
      simp [coord, (hA P a hp ha a).mpr (Or.inr rfl)]
    rw [za S hS (disjoint_insert_left.mp hwS).1, za U hU (disjoint_insert_left.mp hwU).1]
  by_cases hjc : j = c
  · subst j
    have one (P : Finset J) (hp : P.card = d - 2) (hw : Disjoint ({a,b,c,c} : Finset J) P) :
        coord f A P a b c c = 1 := by
      simp only [disjoint_insert_left, disjoint_singleton_left] at hw
      obtain ⟨ha, hb, hc, _⟩ := hw
      have ca := (hA P a hp ha c).not.mpr (not_or.mpr ⟨hc, hac.symm⟩)
      have cb := (hA P b hp hb c).not.mpr (not_or.mpr ⟨hc, hbc.symm⟩)
      rw [coord, mul_comm, div_self (mul_ne_zero cb ca)]
    rw [one S hS hwS, one U hU hwU]
  let W : Finset J := {a,b,c,j}
  obtain ⟨T, hT, hwT⟩ := avoid (W ∪ S ∪ U) (d - 2) (by
    have : W.card ≤ 4 := four_le a b c j
    have := card_union_le W S
    have := card_union_le (W ∪ S) U
    omega)
  rw [disjoint_union_left, disjoint_union_left] at hwT
  exact (agree hA hB h hab hac hbc hja hjb hjc hS hT hwS hwT.1.1 hwT.1.2).trans
    (agree hA hB h hab hac hbc hja hjb hjc hU hT hwU hwT.1.1 hwT.2).symm

end CrossRatio

open CrossRatio

/-- Four-row relations on disjoint shortenings imply a projective-line length
bound. The hypothesis on length leaves room for a common auxiliary shortening
even when two choices of the first shortening are disjoint. -/
theorem length_le_card_add_one {F K J : Type*} [Field F] [Finite F]
    [AddCommGroup K] [Module F K] [Fintype J] {d : ℕ} {f g : J → K →ₗ[F] F}
    (hd : 3 ≤ d) (hs : 4 + 3 * (d - 2) ≤ Fintype.card J)
    (hf : ∀ x : K, x ≠ 0 → ∀ P : Finset J, P.card = d → (∀ i ∈ P, f i x = 0) → False)
    (ha : ∀ P : Finset J, P.card = d - 1 → ∃ x : K, x ≠ 0 ∧ ∀ j, f j x = 0 ↔ j ∈ P)
    (hb : ∀ P : Finset J, P.card = d - 1 → ∃ x : K, x ≠ 0 ∧ ∀ j, g j x = 0 ↔ j ∈ P)
    (hrel : ∀ W S T : Finset J, W.card = 4 → S.card = d - 2 → T.card = d - 2 →
      Disjoint W S → Disjoint W T → Disjoint S T →
      ∃ w : J → F, (∀ j ∈ W, w j ≠ 0) ∧ ∀ x y : K,
        (∀ j ∈ S, f j x = 0) → (∀ j ∈ T, g j y = 0) →
        ∑ j ∈ W, w j * f j x * g j y = 0) :
    Fintype.card J ≤ Nat.card F + 1 := by
  classical
  obtain ⟨a, b, c, _, _, _, hab, hac, hbc⟩ := two_lt_card_iff.mp
    (show 2 < (univ : Finset J).card by rw [card_univ]; omega)
  obtain ⟨A, hA⟩ := CrossRatio.select hd ha
  obtain ⟨B, hB⟩ := CrossRatio.select hd hb
  have room (j : J) := avoid ({a,b,c,j} : Finset J) (d - 2) (by
    have := four_le a b c j
    omega)
  choose S hS hW using room
  let X := (univ : Finset J).erase b
  let r : X → F := fun j => coord f A (S j) a b c j
  have hr : Function.Injective r := by
    intro j k he
    have hjb := (mem_erase.mp j.property).1
    have hkb := (mem_erase.mp k.property).1
    obtain ⟨U, hU, hu⟩ := avoid (insert k.val ({a,b,c,j.val} : Finset J)) (d - 2) (by
      have := four_le a b c j.val
      have := card_insert_le k.val ({a,b,c,j.val} : Finset J)
      omega)
    obtain ⟨hk, hwj⟩ := disjoint_insert_left.mp hu
    have hwk : Disjoint ({a,b,c,k.val} : Finset J) U := by
      simp only [disjoint_insert_left, disjoint_singleton_left] at hwj ⊢
      exact ⟨hwj.1, hwj.2.1, hwj.2.2.1, hk⟩
    have eqj := invariant hs hA hB hrel hab hac hbc hjb (hS j) hU (hW j) hwj
    have eqk := invariant hs hA hB hrel hab hac hbc hkb (hS k) hU (hW k) hwk
    simp only [disjoint_insert_left, disjoint_singleton_left] at hwj
    obtain ⟨hua, hub, huc, hj⟩ := hwj
    exact Subtype.ext (inj hf hA hd hab hac hbc hjb hkb hU hua hub huc hj hk
      (eqj.symm.trans (he.trans eqk)))
  have hcard := Nat.card_le_card_of_injective r hr
  rw [Nat.card_eq_fintype_card (α := ↥X), Fintype.card_coe] at hcard
  unfold X at hcard
  rw [card_erase_of_mem (mem_univ b), card_univ] at hcard
  omega

end QuadraticMultiplication
