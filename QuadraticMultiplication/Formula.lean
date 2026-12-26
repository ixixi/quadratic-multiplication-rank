module

public import QuadraticMultiplication.LineSpan

/-!
# Isolating a single summand of an arbitrary multiplication formula

For a formula at the linear lower bound, reserve any d rows and one input.
All remaining rows can be killed by the other inputs. On each axis any
d factors have zero common kernel. Killing any d−1 of them then isolates
a term, and determines the corresponding input direction uniquely.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication

open Finset Module

/-- A multiplication formula with labelled inputs and ordered terms over F. -/
structure Formula (F K : Type*) [Field F] [Field K] [Algebra F K] (n s : ℕ) where
  out : Fin s → K
  form : Fin s → Fin n → (K →ₗ[F] F)
  eval : ∀ x : Fin n → K, (∏ i, x i) = ∑ j, (∏ i, form j i (x i)) • out j

namespace Formula
variable {F K : Type*} [Field F] [Field K] [Algebra F K] {n s : ℕ}

theorem blocks {m : ℕ} (I : Finset (Fin n)) (R : Finset (Fin s))
    (hc : R.card = I.card * m) :
    ∃ B : Fin n → Finset (Fin s),
      (∀ i ∈ I, (B i).card = m) ∧
      (∀ j ∈ R, ∃ i ∈ I, j ∈ B i) ∧
      ∀ (G : Type*) [CommMonoid G] (b : Fin s → G),
        (∏ i ∈ I, ∏ j ∈ B i, b j) = ∏ j ∈ R, b j := by
  induction I using Finset.induction_on generalizing R with
  | empty =>
    have : R = ∅ := card_eq_zero.mp (by simpa using hc)
    exact ⟨fun _ => ∅, by simp [this]⟩
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi, Nat.succ_mul] at hc
    obtain ⟨T, ht, hT⟩ := exists_subset_card_eq (show m ≤ R.card by omega)
    obtain ⟨B, hB, hr, hp⟩ := ih (R \ T) (by rw [card_sdiff_of_subset ht]; omega)
    let C := Function.update B i T
    have ci : C i = T := Function.update_self _ _ _
    have ce (k) (hk : k ∈ I) : C k = B k :=
      Function.update_of_ne (show k ≠ i by rintro rfl; exact hi hk) _ _
    refine ⟨C, ?_, ?_, ?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · rw [ci, hT]
      · rw [ce _ hk, hB _ hk]
    · intro j hj
      by_cases h : j ∈ T
      · exact ⟨i, mem_insert_self _ _, ci.symm ▸ h⟩
      obtain ⟨k, hk, hjk⟩ := hr _ (mem_sdiff.mpr ⟨hj,h⟩)
      exact ⟨k, mem_insert_of_mem hk, by rw [ce _ hk]; exact hjk⟩
    · intro G _ b
      rw [prod_insert hi, ci, mul_comm]
      have he : (∏ k ∈ I, ∏ j ∈ C k, b j) = ∏ k ∈ I, ∏ j ∈ B k, b j :=
        prod_congr rfl fun k hk => by rw [ce _ hk]
      rw [he, hp, prod_sdiff ht]

variable [FiniteDimensional F K] (D : Formula F K n s)
  (hs : s = 1 + n * (finrank F K - 1))

theorem kill (i : Fin n) (S : Finset (Fin s)) (hS : S.card = finrank F K - 1) :
    ∃ x : Kˣ, ∀ j ∈ S, D.form j i x = 0 := by
  let A : K →ₗ[F] (S → F) := LinearMap.pi (fun j => D.form j.val i)
  have hd : 0 < finrank F K := finrank_pos
  have hdim : finrank F (S → F) < finrank F K := by
    rw [finrank_pi, Fintype.card_coe, hS]
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A) hdim)
  exact ⟨Units.mk0 x hx0, fun j hj => congrFun (LinearMap.mem_ker.mp hx) ⟨j, hj⟩⟩

include hs

private theorem cover (i : Fin n) {T : Finset (Fin s)} (hT : T.card = finrank F K) :
    ∃ y : Fin n → Kˣ, ∀ j ∉ T, ∃ k ≠ i, D.form j k (y k) = 0 := by
  have hd : 0 < finrank F K := finrank_pos
  have hn : n = n - 1 + 1 := by have := i.isLt; omega
  have eqn := congrArg (fun a => 1 + a * (finrank F K - 1)) hn
  simp only [Nat.succ_mul] at eqn
  obtain ⟨B,hB,hr,_⟩ := blocks.{0} (m := finrank F K - 1) (univ.erase i) Tᶜ (by
    rw [card_compl, hT, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      Fintype.card_fin]
    omega)
  have h (k : Fin n) : ∃ y : Kˣ, k ∈ univ.erase i → ∀ j ∈ B k, D.form j k y = 0 := by
    by_cases hk : k ∈ univ.erase i
    · obtain ⟨u, hu⟩ := D.kill k (B k) (hB k hk)
      exact ⟨u, fun _ => hu⟩
    exact ⟨1, fun h => (hk h).elim⟩
  choose y hy using h
  refine ⟨y, fun j hj => ?_⟩
  obtain ⟨k,hk,hjk⟩ := hr j (mem_compl.mpr hj)
  exact ⟨k, (mem_erase.mp hk).1, hy k hk j hjk⟩

omit hs [FiniteDimensional F K] in
private theorem isolated (j : Fin s) (x : Fin n → Kˣ)
    (hx : ∀ a ≠ j, ∃ i, D.form a i (x i) = 0) :
    ∃ c : F, c ≠ 0 ∧ ((∏ i, x i : Kˣ) : K) = c • D.out j := by
  have he : ((∏ i, x i : Kˣ) : K) = (∏ i, D.form j i (x i)) • D.out j := by
    change Units.coeHom K (∏ i, x i) = _
    rw [map_prod, show (∏ i, Units.coeHom K (x i)) = _ from D.eval (fun i => x i),
      sum_eq_single j]
    · intro a _ ha
      obtain ⟨i, hi⟩ := hx a ha
      rw [prod_eq_zero (mem_univ i) hi, zero_smul]
    · simp
  exact ⟨_, fun h => (∏ i, x i).ne_zero (he.trans (by rw [h, zero_smul])), he⟩

/-- Any d forms on one axis have zero common kernel. -/
theorem no_common (i : Fin n) {T : Finset (Fin s)} (hT : T.card = finrank F K)
    {x : K} (hx : ∀ j ∈ T, D.form j i x = 0) : x = 0 := by
  by_contra h
  obtain ⟨y, hy⟩ := D.cover hs i hT
  let z := Function.update y i (Units.mk0 x h)
  have hz (j) : ∃ k, D.form j k (z k) = 0 := by
    by_cases hj : j ∈ T
    · exact ⟨i, by simp only [z, Function.update_self, Units.val_mk0]; exact hx _ hj⟩
    obtain ⟨k,hk,he⟩ := hy j hj
    exact ⟨k, by rw [show z k = y k from Function.update_of_ne hk _ _]; exact he⟩
  apply (∏ k, z k).ne_zero
  change Units.coeHom K (∏ k, z k) = _
  rw [map_prod, show (∏ k, Units.coeHom K (z k)) = _ from D.eval (fun k => z k)]
  refine sum_eq_zero fun j _ => ?_
  obtain ⟨k,hk⟩ := hz j
  rw [prod_eq_zero (mem_univ k) hk, zero_smul]

/-- The zeros prescribed by a set of d−1 labels are exact. -/
theorem exact_zeros (i : Fin n) {S : Finset (Fin s)} (hS : S.card = finrank F K - 1)
    {x : Kˣ} (hx : ∀ j ∈ S, D.form j i x = 0) (a : Fin s) :
    D.form a i x = 0 ↔ a ∈ S := by
  refine ⟨fun ha => ?_, hx a⟩
  by_contra hn
  have hd : 0 < finrank F K := finrank_pos
  apply x.ne_zero
  apply D.no_common hs i (T := insert a S) (by rw [card_insert_of_notMem hn, hS]; omega)
  intro j hj
  rcases mem_insert.mp hj with rfl | hj
  · exact ha
  exact hx j hj

omit hs in
private theorem choose_inputs :
    ∃ X : Fin n → Finset (Fin s) → Kˣ, ∀ i S, S.card = finrank F K - 1 →
      ∀ j ∈ S, D.form j i (X i S) = 0 := by
  have hh (i : Fin n) (S : Finset (Fin s)) :
      ∃ x : Kˣ, S.card = finrank F K - 1 → ∀ j ∈ S, D.form j i x = 0 := by
    by_cases h : S.card = finrank F K - 1
    · obtain ⟨x,hx⟩ := D.kill i S h
      exact ⟨x, fun _ => hx⟩
    exact ⟨1, fun h' => (h h').elim⟩
  choose X hX using hh
  exact ⟨X, hX⟩

omit [FiniteDimensional F K] in
/-- An isolated term shows its output direction, with the product split
over any collection of prescribed zero sets. -/
theorem isolate (j : Fin s) :
    ∃ B : Fin n → Finset (Fin s),
      (∀ i, (B i).card = finrank F K - 1) ∧
      (∀ b : Fin s → Ray F K, (∏ i, ∏ k ∈ B i, b k) = ∏ k ∈ univ.erase j, b k) ∧
      ∀ x : Fin n → Kˣ, (∀ i, ∀ k ∈ B i, D.form k i (x i) = 0) →
        ∃ c : F, c ≠ 0 ∧ ((∏ i, x i : Kˣ) : K) = c • D.out j := by
  obtain ⟨B,hB,hr,hp⟩ := blocks (m := finrank F K - 1)
    (univ : Finset (Fin n)) (univ.erase j) (by
      rw [card_erase_of_mem (mem_univ _), card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
      omega)
  refine ⟨B, fun i => hB i (mem_univ _), hp _, fun x hx =>
    D.isolated j x (fun a ha => ?_)⟩
  obtain ⟨k,_,hk⟩ := hr a (mem_erase.mpr ⟨ha, mem_univ _⟩)
  exact ⟨k,hx k a hk⟩

theorem out_ne (j : Fin s) : D.out j ≠ 0 := by
  obtain ⟨B,hB,_,hi⟩ := D.isolate hs j
  obtain ⟨X,hX⟩ := D.choose_inputs
  obtain ⟨_,_,he⟩ := hi (fun i => X i (B i)) (fun i => hX i _ (hB i))
  intro h
  exact (∏ i, X i (B i)).ne_zero (he.trans (by rw [h, smul_zero]))

/-- A normalized direction in Kˣ given by the reciprocal output. -/
def node (j : Fin s) : Kˣ := (Units.mk0 (D.out j) (D.out_ne hs j))⁻¹

/-- Varying the free input among d reserved rows leaves the same
projective factor on the other inputs. -/
theorem reserve (i : Fin n) {T : Finset (Fin s)} (hT : T.card = finrank F K) :
    ∃ a : Ray F K, ∀ j ∈ T, ∀ x : Kˣ, (∀ k ∈ T.erase j, D.form k i x = 0) →
      ray F x * ray F (D.node hs j) = a := by
  obtain ⟨y, hy⟩ := D.cover hs i hT
  refine ⟨(ray F (∏ k ∈ univ.erase i, y k))⁻¹, fun j _ x hx => ?_⟩
  let z := Function.update y i x
  obtain ⟨c, _, he⟩ := D.isolated j z (by
    intro a ha
    by_cases h : a ∈ T
    · exact ⟨i, by rw [show z i = x from Function.update_self _ _ _]
                   exact hx a (mem_erase.mpr ⟨ha,h⟩)⟩
    obtain ⟨k,hk,he⟩ := hy a h
    exact ⟨k, by rw [show z k = y k from Function.update_of_ne hk _ _]; exact he⟩)
  have hh : ray F (Units.mk0 (D.out j) (D.out_ne hs j)) = ray F (∏ k, z k) :=
    (ray_eq_iff F _ _).mpr ⟨c, he.symm⟩
  have hp : (∏ k, z k) = x * ∏ k ∈ univ.erase i, y k := by
    rw [← mul_prod_erase _ z (mem_univ i), show z i = x from Function.update_self _ _ _]
    congr 1
    exact prod_congr rfl fun k hk => Function.update_of_ne (mem_erase.mp hk).1 _ _
  rw [node, map_inv, hh, hp, map_mul]
  exact (div_mul_cancel_left (ray F x) (ray F (∏ k ∈ univ.erase i, y k)))

end Formula
end QuadraticMultiplication
