module

import QuadraticMultiplication
import Mathlib.FieldTheory.Finite.Extension

/-! The doubling step over four elements and the two-input boundary in degree three. -/

open QuadraticMultiplication Module

private abbrev F4 := GaloisField 2 2
private abbrev F16 := FiniteField.Extension F4 2 2

private theorem card_four : Nat.card F4 = 4 :=
  GaloisField.card 2 2 (by decide)

-- For four, five and six multiplication inputs the scalar arities are five, six and seven.
example : ∃ l : F16 →ₗ[F4] F4, l ≠ 0 ∧ rank l 5 = 5 ∧ rank l 6 = 10 ∧ 13 ≤ rank l 7 := by
  have hd : finrank F4 F16 = 2 := FiniteField.finrank_extension F4 2 2
  let b := finBasisOfFinrankEq F4 F16 hd
  have hl : b.coord 0 ≠ 0 := by
    intro h
    have h0 := DFunLike.congr_fun h (b 0)
    simp at h0
  refine ⟨b.coord 0, hl, (rank_eq_arity_iff hl hd 4).mpr card_four.ge, ?_, ?_⟩
  · simpa [card_four] using rank_doubling hl hd
  · simpa [card_four] using rank_linear_after_doubling hl hd 1

example (s : ℕ) : MultDecomposes F4 F16 5 s ↔ 10 ≤ s := by
  simpa [card_four] using multiplication_doubling (FiniteField.finrank_extension F4 2 2) s

-- In degree three, the two-input interpolation formula uses all four finite nodes.
example : MultDecomposes F4 (FiniteField.Extension F4 2 3) 2 5 ∧
    ¬ MultDecomposes F4 (FiniteField.Extension F4 2 3) 3 7 := by
  have hd := FiniteField.finrank_extension F4 2 3
  constructor
  · simpa [hd, card_four] using
      (multiplication_threshold_two_or_more (F := F4) (K := FiniteField.Extension F4 2 3)
        (n := 2) le_rfl).2
  · simpa [hd, card_four] using
      (multiplication_threshold_two_or_more (F := F4) (K := FiniteField.Extension F4 2 3)
        (n := 3) (by decide)).2

-- One fewer field element already excludes length five in the bilinear case.
example {l : GaloisField 3 3 →ₗ[ZMod 3] ZMod 3} (hl : l ≠ 0) : 6 ≤ rank l 3 := by
  have hd : finrank (ZMod 3) (GaloisField 3 3) = 3 := GaloisField.finrank 3 (by decide)
  have hq : Nat.card (ZMod 3) = 3 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have h := rank_bilinear_threshold hl
  have lower := rank_lower hl 2
  norm_num [hd, hq] at h lower
  omega
