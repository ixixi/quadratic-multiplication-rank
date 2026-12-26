module

public import QuadraticMultiplication.Growth
public import QuadraticMultiplication.Gap

/-!
# Four multiplication inputs over the two-element field

Counting from the preceding arity meets the upper bound from two pairs.
-/

@[expose] public section

namespace QuadraticMultiplication
open Module

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [Finite F] {l : K →ₗ[F] F}

/-- For a quadratic extension of a field of order two, the scalar five-axis rank is nine. -/
theorem rank_five_of_two (hl : l ≠ 0) (hd : finrank F K = 2) (hq : Nat.card F = 2) :
    rank l 5 = 9 := by
  have lower := rank_direction_bound hl hd 3
  rw [hq, rank_four_of_two hl hd hq] at lower
  have upper := rank_submultiplicative hl 2 2
  have h3 := (rank_eq_arity_iff hl hd 2).mpr hq.ge
  rw [h3] at upper
  change 3 * 6 ≤ 2 * rank l 5 at lower
  exact Nat.le_antisymm upper (by omega)

end QuadraticMultiplication
