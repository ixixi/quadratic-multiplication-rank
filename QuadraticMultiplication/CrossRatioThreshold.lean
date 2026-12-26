module

public import QuadraticMultiplication.CrossRatio
public import QuadraticMultiplication.Shortening
public import QuadraticMultiplication.GeneralNodes
public import QuadraticMultiplication.Threshold

/-!
# Sharp attainment for at least three inputs in every degree

For at least three inputs and degree at least three, a decomposition attaining the linear lower bound
supplies four-row relations for every pair of disjoint shortening sets. The common coordinate yields
the same node budget that suffices for polynomial interpolation.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K] [FiniteDimensional F K]
    {l : K →ₗ[F] F} {n : ℕ}

/-- For at least three inputs, equality in the linear rank bound in any
degree occurs exactly within the interpolation range. -/
theorem rank_general_threshold (hl : l ≠ 0) (hn : 3 ≤ n) :
    rank l (n+1) = 1 + n * (finrank F K - 1) ↔ n * (finrank F K - 1) ≤ Nat.card F := by
  refine ⟨?_, rank_general_nodes hl⟩
  by_cases hd' : finrank F K = 2
  · rw [hd', show 2 - 1 = (1 : ℕ) from rfl, mul_one, Nat.add_comm 1 n]
    exact (rank_eq_arity_iff hl hd' n).mp
  obtain hd | hd := lt_or_ge (finrank F K) 3
  · intro _
    rw [show finrank F K - 1 = 0 by omega, mul_zero]
    exact Nat.zero_le _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro hs
  obtain ⟨f, hf⟩ := rank_spec l (m+4)
  have hcard : 4 + 3 * (finrank F K - 2) ≤ Fintype.card (Fin (rank l (m+4))) := by
    rw [Fintype.card_fin, hs, Nat.add_mul]
    omega
  have h := length_le_card_add_one (f := fun j => f j 0) (g := fun j => f j 1) hd hcard
    (no_common_zero hl hf hs 0) (exists_exact_zeros hl hf hs 0) (exists_exact_zeros hl hf hs 1)
    (shortened_relation hl hf hs hd)
  rw [Fintype.card_fin, hs] at h
  omega

/-- The threshold for multiplication, with no functional specified. -/
theorem general_multiplication_threshold (hn : 3 ≤ n) :
    (∀ s, MultDecomposes F K n s → 1 + n * (finrank F K - 1) ≤ s) ∧
      (MultDecomposes F K n (1 + n * (finrank F K - 1)) ↔
        n * (finrank F K - 1) ≤ Nat.card F) := by
  let b := finBasis F K
  let i : Fin (finrank F K) := ⟨0, finrank_pos⟩
  have hl : b.coord i ≠ 0 := by
    intro h
    have h0 := DFunLike.congr_fun h (b i)
    simp at h0
  have lower := rank_lower hl n
  refine ⟨fun s h => lower.trans ((rank_le_iff_multDecomposes hl n s).mpr h), ?_⟩
  rw [← rank_le_iff_multDecomposes hl, ← rank_general_threshold hl hn]
  exact ⟨fun h => Nat.le_antisymm h lower, fun h => h.le⟩

end QuadraticMultiplication
