module

public import QuadraticMultiplication.Rank
public import Mathlib.Data.Set.Card

/-!
# Shortening a decomposition by contraction

The retained rows are indexed by an injection. All rows outside its image
must vanish, but rows inside the image are allowed to vanish as well.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable {l : K →ₗ[F] F} {t s r k : ℕ}

theorem contract_rows (f : Fin s → Fin (t+2) → (K →ₗ[F] F))
    (hf : ∀ x : Fin (t+2) → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (a : K) (e : Fin r → Fin s) (he : Function.Injective e)
    (hz : ∀ j ∉ Set.range e, f j 0 a = 0) :
    Decomposes (pair l a) (t+1) r := by
  refine ⟨fun j => Fin.cons (f (e j) 0 a • f (e j) (Fin.succ 0))
      (fun i => f (e j) i.succ.succ), fun x => ?_⟩
  have hx := hf (Fin.cons a x)
  simp only [Fin.prod_univ_succ (n := t+1), Fin.cons_zero, Fin.cons_succ] at hx
  rw [pair_apply, hx]
  symm
  apply Fintype.sum_of_injective e he
  · intro j hj
    rw [hz j hj, zero_mul]
  · intro j
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, LinearMap.smul_apply,
      smul_eq_mul, mul_assoc]

variable [FiniteDimensional F K]

theorem rank_le_support (hl : l ≠ 0) (f : Fin s → Fin (t+2) → (K →ₗ[F] F))
    (hf : ∀ x : Fin (t+2) → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    {a : K} (ha : a ≠ 0) :
    rank l (t+1) ≤ {j : Fin s | f j 0 a ≠ 0}.ncard := by
  classical
  let S := {j : Fin s | f j 0 a ≠ 0}
  let e := (Fintype.equivFin S).symm
  rw [rank_eq hl (pair_ne_zero hl ha) t, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine (contract_rows f hf a (fun j => (e j).val)
    (Subtype.val_injective.comp e.injective) ?_).rank_le
  intro j hj
  by_contra hn
  exact hj ⟨e.symm ⟨j, hn⟩, by simp⟩

/-- A common nonzero kernel vector eliminates the first k rows, for any k < d. -/
theorem contract_first (f : Fin (k+s) → Fin (t+2) → (K →ₗ[F] F))
    (hf : ∀ x : Fin (t+2) → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (hk : k < finrank F K) :
    ∃ a : K, a ≠ 0 ∧ (∀ i : Fin k, f (i.castAdd s) 0 a = 0) ∧
      Decomposes (pair l a) (t+1) s := by
  let A : K →ₗ[F] (Fin k → F) := LinearMap.pi (fun i => f (i.castAdd s) 0)
  have hker : LinearMap.ker A ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [finrank_pi] using hk)
  obtain ⟨a, ha, ha'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hz (i : Fin k) : f (i.castAdd s) 0 a = 0 := congrFun (LinearMap.mem_ker.mp ha) i
  refine ⟨a, ha', hz, contract_rows f hf a (Fin.natAdd k) (Fin.natAdd_injective s k) ?_⟩
  intro j
  induction j using Fin.addCases with
  | left i => exact fun _ => hz i
  | right i => exact fun hj => (hj ⟨i, rfl⟩).elim

theorem Decomposes.contract (h : Decomposes l (t+2) (k+s)) (hk : k < finrank F K) :
    ∃ a : K, a ≠ 0 ∧ Decomposes (pair l a) (t+1) s := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨a, ha, _, hrows⟩ := contract_first f hf hk
  exact ⟨a, ha, hrows⟩

theorem rank_add_le_of_lt (hl : l ≠ 0) (t : ℕ) (hk : k < finrank F K) :
    rank l (t+1) + k ≤ rank l (t+2) := by
  let m := min k (rank l (t+2))
  have hm : m < finrank F K := lt_of_le_of_lt (min_le_left _ _) hk
  have hm' : m ≤ rank l (t+2) := min_le_right _ _
  have h : Decomposes l (t+2) (m + (rank l (t+2) - m)) := by
    rw [Nat.add_sub_of_le hm']
    exact rank_spec _ _
  obtain ⟨a, ha, h'⟩ := h.contract hm
  have hle := h'.rank_le
  rw [← rank_eq hl (pair_ne_zero hl ha) t] at hle
  have hpos := rank_pos hl t
  unfold m at hle
  omega

theorem rank_growth (hl : l ≠ 0) (t : ℕ) :
    rank l (t+1) + (finrank F K - 1) ≤ rank l (t+2) :=
  rank_add_le_of_lt hl t (Nat.sub_lt finrank_pos Nat.one_pos)

theorem rank_succ_ge (hl : l ≠ 0) (hd : 2 ≤ finrank F K) (t : ℕ) :
    rank l (t+1) + 1 ≤ rank l (t+2) :=
  rank_add_le_of_lt hl t hd

theorem rank_lower (hl : l ≠ 0) (t : ℕ) :
    1 + t * (finrank F K - 1) ≤ rank l (t+1) := by
  induction t with
  | zero => simp [rank_one hl]
  | succ t ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (Nat.add_le_add_right ih _).trans (rank_growth hl t)

theorem arity_le_rank (hl : l ≠ 0) (hd : 2 ≤ finrank F K) (t : ℕ) :
    t+1 ≤ rank l (t+1) := by
  induction t with
  | zero => exact rank_pos hl 0
  | succ t ih => exact (Nat.succ_le_succ ih).trans (rank_succ_ge hl hd t)

theorem rank_two (hl : l ≠ 0) : rank l 2 = finrank F K := by
  have hlo := rank_growth hl 0
  have hhi := rank_succ_le l 0
  rw [rank_one hl] at hlo
  rw [rank_one hl, Nat.mul_one] at hhi
  change 1 + (finrank F K - 1) ≤ rank l 2 at hlo
  change rank l 2 ≤ finrank F K at hhi
  omega

end QuadraticMultiplication
