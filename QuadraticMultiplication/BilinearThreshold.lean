module

public import QuadraticMultiplication.Bilinear
public import QuadraticMultiplication.CrossRatioThreshold

/-!
# The interpolation threshold from two inputs onward

In the bilinear case, the reciprocal output vectors give distinct
projective points. Counting them supplies the necessity of the same
node budget as for three or more inputs.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Finset Module

private theorem projective_bound {F K J : Type*} [Field F] [Finite F]
    [AddCommGroup K] [Module F K] [Fintype J] (v : J → K)
    (hsize : 1 < Fintype.card J)
    (hdist : ∀ a b, a ≠ b → ∀ c : F, v a ≠ c • v b)
    (hspan : ∀ a b, a ≠ b → ∀ j, ∃ c e : F, v j = c • v a + e • v b) :
    Fintype.card J ≤ Nat.card F + 1 := by
  classical
  obtain ⟨a, b, _, _, hab⟩ := one_lt_card_iff.mp
    (show 1 < (univ : Finset J).card by rw [card_univ]; exact hsize)
  let X := (univ : Finset J).erase a
  have normalize (j : X) : ∃ r : F, ∃ e : F, e ≠ 0 ∧ v j = e • (r • v a + v b) := by
    obtain ⟨c, e, he⟩ := hspan a b hab j
    have he0 : e ≠ 0 := by
      intro hz
      exact hdist j a (mem_erase.mp j.property).1 c (by simpa [hz] using he)
    refine ⟨c / e, e, he0, ?_⟩
    rw [smul_add, smul_smul, mul_div_cancel₀ _ he0]
    exact he
  choose r e he hz using normalize
  have hr : Function.Injective r := by
    intro j k heq
    by_contra hjk
    apply hdist j k (fun h => hjk (Subtype.ext h)) (e j / e k)
    rw [hz j, hz k, heq, smul_smul, div_mul_cancel₀ _ (he k)]
  have hcard := Nat.card_le_card_of_injective r hr
  rw [Nat.card_eq_fintype_card (α := ↥X), Fintype.card_coe] at hcard
  unfold X at hcard
  rw [card_erase_of_mem (mem_univ a), card_univ] at hcard
  omega

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K] [FiniteDimensional F K]
    {l : K →ₗ[F] F} {n : ℕ}

/-- The bilinear threshold in every degree. -/
theorem rank_bilinear_threshold (hl : l ≠ 0) :
    rank l 3 = 2 * finrank F K - 1 ↔ 2 * (finrank F K - 1) ≤ Nat.card F := by
  have hd : 0 < finrank F K := finrank_pos
  have hd' : 2 * finrank F K - 1 = 1 + 2 * (finrank F K - 1) := by omega
  refine ⟨fun hr => ?_, fun h => (rank_general_nodes hl h).trans hd'.symm⟩
  obtain hsmall | hbig := lt_or_ge (finrank F K) 2
  · omega
  obtain ⟨z, f, h⟩ := (rank_le_iff_multDecomposes hl 2 _).mp hr.le
  have formula (x y : K) : x * y = ∑ i, (f i 0 x * f i 1 y) • z i := by
    simpa [Fin.prod_univ_two] using h ![x,y]
  obtain ⟨_, hdist, hspan⟩ := reciprocal_outputs (f := fun j => f j 0)
    (g := fun j => f j 1) hbig (Fintype.card_fin _) formula
  have bound := projective_bound (fun j => (z j)⁻¹)
    (by rw [Fintype.card_fin]; omega) hdist hspan
  rw [Fintype.card_fin] at bound
  omega

/-- The linear lower bound is attained exactly within the interpolation
range for every extension degree and every input count at least two. -/
theorem rank_threshold_two_or_more (hl : l ≠ 0) (hn : 2 ≤ n) :
    rank l (n+1) = 1 + n * (finrank F K - 1) ↔ n * (finrank F K - 1) ≤ Nat.card F := by
  rcases hn.eq_or_lt with rfl | hn'
  · have hd : 0 < finrank F K := finrank_pos
    rw [show 1 + 2 * (finrank F K - 1) = 2 * finrank F K - 1 by omega]
    exact rank_bilinear_threshold hl
  · exact rank_general_threshold hl hn'

/-- The same criterion directly for multiplication, including the
impossibility of any shorter decomposition. -/
theorem multiplication_threshold_two_or_more (hn : 2 ≤ n) :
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
  rw [← rank_le_iff_multDecomposes hl, ← rank_threshold_two_or_more hl hn]
  exact ⟨fun h => Nat.le_antisymm h lower, fun h => h.le⟩

end QuadraticMultiplication
