module

public import QuadraticMultiplication.Formula

/-!
# Recovering shifts from all sets of d−1 zeros

Use an exchange of one label to propagate the direction identity.
Once these input directions are known, isolating a single term
recovers its output direction as well.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication.Formula
open Finset Module

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {n s : ℕ}

private theorem cancel {G : Type*} [CommGroup G] {x y z : G} (h : x * z = y * z) :
    x = y := mul_right_cancel h

private theorem assoc {G : Type*} [CommGroup G] (x y z : G) :
    x * (y * z) = x * y * z := (mul_assoc _ _ _).symm

private theorem div_mul {G : Type*} [CommGroup G] (x y : G) :
    x / y * y = x := div_mul_cancel _ _

private theorem inverse {G : Type*} [CommGroup G] {x y : G} (h : x * y = 1) :
    x⁻¹ = y := inv_eq_of_mul_eq_one_right h

private theorem connected {G : Type*} (d : ℕ) (f : Finset (Fin s) → G)
    (h : ∀ T : Finset (Fin s), T.card = d + 1 → ∀ a ∈ T, ∀ b ∈ T,
      f (T.erase a) = f (T.erase b))
    (S U : Finset (Fin s)) (hs : S.card = d) (hu : U.card = d) : f S = f U := by
  by_cases he : S = U
  · rw [he]
  obtain ⟨a,ha,ha'⟩ := not_subset.mp (show ¬ U ⊆ S from fun h =>
    he (eq_of_subset_of_card_le h (by omega)).symm)
  obtain ⟨b,hb,hb'⟩ := not_subset.mp (show ¬ S ⊆ U from fun h =>
    he (eq_of_subset_of_card_le h (by omega)))
  let T := insert a S
  have hbT : b ∈ T := mem_insert_of_mem hb
  have ht : T.card = d + 1 := by rw [card_insert_of_notMem ha', hs]
  have e := h T ht a (mem_insert_self _ _) b hbT
  rw [show T.erase a = S from erase_insert ha'] at e
  exact e.trans (connected d f h _ _ (by rw [card_erase_of_mem hbT, ht, Nat.add_sub_cancel]) hu)
termination_by (S \ U).card
decreasing_by
  apply card_lt_card
  refine ⟨?_, fun he => (mem_erase.mp (mem_sdiff.mp (he (mem_sdiff.mpr ⟨hb,hb'⟩))).1).1 rfl⟩
  intro k hk
  obtain ⟨hk,hu'⟩ := mem_sdiff.mp hk
  refine mem_sdiff.mpr ⟨?_,hu'⟩
  rcases mem_insert.mp (mem_erase.mp hk).2 with rfl | hk
  · exact (hu' ha).elim
  exact hk

/-- The direction on input i that kills a prescribed set of d−1 terms.
The statement tests actual linear forms and all representatives. -/
def Matches (D : Formula F K n s) (b : Fin s → Ray F K) (g : Fin n → Ray F K) : Prop :=
  ∀ i (S : Finset (Fin s)), S.card = finrank F K - 1 → ∀ x : Kˣ,
    (∀ j ∈ S, D.form j i x = 0) ↔ ray F x = g i * ∏ j ∈ S, b j

variable [FiniteDimensional F K] (D : Formula F K n s)
    (hs : s = 1 + n * (finrank F K - 1))

include hs in
private theorem propagate (i : Fin n) :
    ∃ g : Ray F K, ∀ (S : Finset (Fin s)), S.card = finrank F K - 1 → ∀ x : Kˣ,
      (∀ j ∈ S, D.form j i x = 0) ↔ ray F x = g * ∏ j ∈ S, ray F (D.node hs j) := by
  let m := finrank F K - 1
  let b := fun j => ray F (D.node hs j)
  have hd : finrank F K = m + 1 := by
    have : 0 < finrank F K := finrank_pos
    unfold m
    omega
  have hl : m < s := by
    have h := Nat.mul_le_mul_right m (show 1 ≤ n by have := i.isLt; omega)
    rw [one_mul] at h
    change s = 1 + n * m at hs
    omega
  have hh (S : Finset (Fin s)) : ∃ x : Kˣ, S.card = m → ∀ j ∈ S, D.form j i x = 0 := by
    by_cases h : S.card = m
    · obtain ⟨x,hx⟩ := D.kill i S h
      exact ⟨x, fun _ => hx⟩
    exact ⟨1, fun h' => (h h').elim⟩
  choose X hX using hh
  let f := fun S => ray F (X S) / ∏ j ∈ S, b j
  have local_eq (T : Finset (Fin s)) (ht : T.card = m + 1) :
      ∀ a ∈ T, ∀ c ∈ T, f (T.erase a) = f (T.erase c) := by
    obtain ⟨r, hr⟩ := D.reserve hs i (ht.trans hd.symm)
    have he (a) (ha : a ∈ T) : f (T.erase a) * (∏ j ∈ T, b j) = r := by
      unfold f
      rw [← prod_erase_mul _ b ha, assoc, div_mul (ray F (X (T.erase a))) (∏ k ∈ T.erase a, b k)]
      exact hr _ ha _ (hX _ (by rw [card_erase_of_mem ha, ht, Nat.add_sub_cancel]))
    exact fun a ha c hc => cancel ((he a ha).trans (he c hc).symm)
  obtain ⟨U,_,hu⟩ := exists_subset_card_eq
    (show m ≤ (univ : Finset (Fin s)).card by simpa using hl.le)
  refine ⟨f U, fun S hS x => ?_⟩
  have he : f S = f U := connected m f local_eq S U hS hu
  rw [← he, show f S * (∏ j ∈ S, ray F (D.node hs j)) = ray F (X S) from div_mul_cancel _ _]
  constructor
  · intro hx
    obtain ⟨a, ha, ha'⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < (univ : Finset (Fin s)).card by rw [card_univ,Fintype.card_fin, hS]; exact hl)
    obtain ⟨r,hr⟩ := D.reserve hs i (T := insert a S) (by
      rw [card_insert_of_notMem ha', show S.card = m from hS]; exact hd.symm)
    have h := hr a (mem_insert_self _ _)
    rw [erase_insert ha'] at h
    exact cancel ((h x hx).trans (h _ (hX S hS)).symm)
  · intro h a ha
    obtain ⟨c,hc⟩ := (ray_eq_iff F _ _).mp h.symm
    rw [← hc, map_smul, hX S hS a ha, smul_zero]

/-- Every formula at the linear bound has one shift per input, with
the projective reciprocals of its own outputs as nodes. -/
theorem extract :
    ∃ g : Fin n → Ray F K, D.Matches (fun j => ray F (D.node hs j)) g := by
  choose g hg using D.propagate hs
  exact ⟨g,hg⟩

variable {D} {b : Fin s → Ray F K} {g : Fin n → Ray F K}

omit [FiniteDimensional F K] in
theorem Matches.exists_input (h : D.Matches b g) (i : Fin n)
    {S : Finset (Fin s)} (hS : S.card = finrank F K - 1) :
    ∃ x : Kˣ, (∀ j ∈ S, D.form j i x = 0) ∧ ray F x = g i * ∏ j ∈ S, b j := by
  obtain ⟨x,hx⟩ := ray_surjective F K (g i * ∏ j ∈ S, b j)
  exact ⟨x, (h i S hS x).mpr hx, hx⟩

/-- The node and shift products recover the projective output.
This does not assume any normalization of the shifts. -/
theorem Matches.output (h : D.Matches b g) (j : Fin s) :
    ray F (Units.mk0 (D.out j) (D.out_ne hs j)) =
      (∏ i, g i) * ∏ k ∈ univ.erase j, b k := by
  obtain ⟨B,hB,hp,hi⟩ := D.isolate hs j
  choose x hx he using fun i => h.exists_input i (hB i)
  obtain ⟨c,_,hc⟩ := hi x hx
  have hh : ray F (Units.mk0 (D.out j) (D.out_ne hs j)) = ray F (∏ i, x i) :=
    (ray_eq_iff F _ _).mpr ⟨c,hc.symm⟩
  rw [hh, map_prod, ← hp, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => he i

theorem Matches.normalized (h : D.Matches (fun j => ray F (D.node hs j)) g) :
    (∏ i, g i) * (∏ j, ray F (D.node hs j)) = 1 := by
  let j : Fin s := ⟨0, by omega⟩
  rw [← prod_erase_mul _ _ (mem_univ j), assoc, ← h.output hs, node, map_inv]
  exact mul_inv_cancel _

theorem Matches.reciprocal (h : D.Matches b g)
    (hp : (∏ i, g i) * (∏ j, b j) = 1) (j : Fin s) :
    ray F (D.node hs j) = b j := by
  rw [node, map_inv, h.output hs]
  rw [← prod_erase_mul _ b (mem_univ j), assoc] at hp
  exact inverse hp

end QuadraticMultiplication.Formula
