module

public import QuadraticMultiplication.Rank

/-!
# Dualizing the output of multiplication

The first argument of the scalar form pairs with the output vector.
The remaining arguments are the inputs of the multiplication map.
-/

@[expose] public section

noncomputable section

namespace QuadraticMultiplication

/-- A decomposition of the product of `t` inputs into `s` terms over the base field `F`,
with an output vector in `K` for each term. -/
def MultDecomposes (F K : Type*) [Field F] [Field K] [Algebra F K] (t s : ℕ) : Prop :=
  ∃ v : Fin s → K, ∃ f : Fin s → Fin t → (K →ₗ[F] F),
    ∀ x : Fin t → K, (∏ i, x i) = ∑ j, (∏ i, f j i (x i)) • v j

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Dualizing the output preserves the number of terms and adds one scalar-form argument. -/
theorem multDecomposes_iff [FiniteDimensional F K] {l : K →ₗ[F] F} (hl : l ≠ 0) (t s : ℕ) :
    MultDecomposes F K t s ↔ Decomposes l (t + 1) s := by
  have pair_sum (v : Fin s → K) (c : Fin s → F) (y : K) :
      pair l (∑ j, c j • v j) y = ∑ j, pair l (v j) y * c j := by
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  constructor
  · rintro ⟨v, f, h⟩
    refine ⟨fun j ↦ Fin.cons (pair l (v j)) (f j), fun x ↦ ?_⟩
    rw [Fin.prod_univ_succ, mul_comm, h, ← pair_apply, pair_sum]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  · rintro ⟨g, h⟩
    let v := fun j ↦ (pairEquiv hl).symm (g j 0)
    have hv (j : Fin s) : pair l (v j) = g j 0 := (pairEquiv hl).apply_symm_apply _
    refine ⟨v, fun j i ↦ g j i.succ, fun x ↦ ?_⟩
    apply pair_injective hl
    refine LinearMap.ext fun y ↦ ?_
    rw [pair_sum, pair_apply, mul_comm _ y]
    simp only [hv]
    simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] using h (Fin.cons y x)

theorem rank_le_iff_multDecomposes [FiniteDimensional F K] {l : K →ₗ[F] F}
    (hl : l ≠ 0) (t s : ℕ) :
    rank l (t+1) ≤ s ↔ MultDecomposes F K t s :=
  (rank_le_iff l t s).trans (multDecomposes_iff hl t s).symm

end QuadraticMultiplication
