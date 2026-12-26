module

import QuadraticMultiplication
import Mathlib.FieldTheory.Finite.GaloisField

/-! Boundary tests for the definitions and specializations to the fields of orders four and nine. -/

open QuadraticMultiplication Module

section
variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]

example (t : ℕ) : rank (0 : K →ₗ[F] F) (t+1) = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (rank_le_iff _ t 0).mpr ⟨fun _ _ => 0, fun _ => by simp⟩

example {l : K →ₗ[F] F} (hl : l ≠ 0) : ¬ Decomposes l 1 0 := by
  intro h
  exact (Nat.lt_irrefl 0) (h.pos hl)

example {l : K →ₗ[F] F} (hl : l ≠ 0) : MultDecomposes F K 0 1 :=
  (rank_le_iff_multDecomposes hl 0 1).mp (rank_one hl).le

example {l : K →ₗ[F] F} (hl : l ≠ 0) (hd : finrank F K = 1) (n : ℕ) :
    rank l (n+1) = 1 := by
  apply Nat.le_antisymm _ (rank_pos hl n)
  simpa [hd] using (decomposes_pow l n).rank_le
end

section
private abbrev E := GaloisField 2 2

example : ∃ l : E →ₗ[ZMod 2] ZMod 2, l ≠ 0 ∧ rank l 3 = 3 ∧
    rank l 4 = 6 ∧ rank l 5 = 9 := by
  have hd : finrank (ZMod 2) E = 2 := GaloisField.finrank 2 (by decide)
  let b := finBasisOfFinrankEq (ZMod 2) E hd
  have hl : b.coord 0 ≠ 0 := by
    intro h
    have h0 := DFunLike.congr_fun h (b 0)
    simp at h0
  have hq : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  exact ⟨b.coord 0, hl, (rank_eq_arity_iff hl hd 2).mpr hq.ge,
    rank_four_of_two hl hd hq, rank_five_of_two hl hd hq⟩
end

section
private abbrev L := GaloisField 3 2

example : ∃ l : L →ₗ[ZMod 3] ZMod 3, l ≠ 0 ∧ rank l 5 = 8 := by
  have hd : finrank (ZMod 3) L = 2 := GaloisField.finrank 3 (by decide)
  let b := finBasisOfFinrankEq (ZMod 3) L hd
  have hl : b.coord 0 ≠ 0 := by
    intro h
    have h0 := DFunLike.congr_fun h (b 0)
    simp at h0
  have hq : Nat.card (ZMod 3) = 3 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  exact ⟨b.coord 0, hl, rank_five_of_three hl hd hq⟩
end
