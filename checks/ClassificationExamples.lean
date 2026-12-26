module

import QuadraticMultiplication.Enumeration

/-!
# Small counts for fixed nonzero functionals

The variables stay labelled. The quotient identifies row permutations and
rescalings whose product in each row equals one.
-/

open QuadraticMultiplication Module

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [Finite F] {l : K →ₗ[F] F}

example (hl : l ≠ 0) (hd : finrank F K = 2) (hq : Nat.card F = 2) :
    Nat.card (Quotient (decompositionSetoid l 3)) = 3 := by
  rw [card_decompositions hl hd (show 2 ≤ 3 by decide), hq]
  decide

example (hl : l ≠ 0) (hd : finrank F K = 2) (hq : Nat.card F = 3) :
    Nat.card (Quotient (decompositionSetoid l 3)) = 16 ∧
    Nat.card (Quotient (decompositionSetoid l 4)) = 16 := by
  rw [card_decompositions hl hd (show 2 ≤ 3 by decide),
    card_decompositions hl hd (show 2 ≤ 4 by decide), hq]
  decide
