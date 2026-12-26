module

import QuadraticMultiplication
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Boundary cases for the threshold in arbitrary degree

The input count is one less than the number of scalar axes.
-/

open QuadraticMultiplication Module

section
variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [Finite F] {l : K →ₗ[F] F}

example (hl : l ≠ 0) (hd : finrank F K = 1) {n : ℕ} (hn : 3 ≤ n) :
    rank l (n + 1) = 1 := by
  simpa [hd] using rank_general_threshold hl hn

-- The largest input count in the interpolation range can use every finite node.
example (hl : l ≠ 0) (hd : finrank F K = 3) (hq : Nat.card F = 8) :
    rank l 5 = 9 := by
  simpa [hd, hq] using rank_general_threshold hl (n := 4) (by decide)

-- The floor and ceiling of q / (d - 1) differ. Three inputs exceed the budget.
example (hl : l ≠ 0) (hd : finrank F K = 3) (hq : Nat.card F = 5) :
    8 ≤ rank l 4 := by
  have h := rank_general_threshold hl (n := 3) (by decide)
  have lower := rank_lower hl 3
  rw [hd, hq] at h
  rw [hd] at lower
  change 8 ≤ rank l (3 + 1)
  omega

example (hd : finrank F K = 3) (hq : Nat.card F = 5) :
    ¬ MultDecomposes F K 3 7 := by
  simpa [hd, hq] using
    (general_multiplication_threshold (F := F) (K := K) (n := 3) (by decide)).2
end

section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev L := GaloisField 7 3

-- At the smallest arity for shortening, four rows remain after the restrictions.
example :
    ∃ (l : L →ₗ[ZMod 7] ZMod 7) (f : Fin 7 → Fin 4 → (L →ₗ[ZMod 7] ZMod 7))
      (w : Fin 7 → ZMod 7),
    l ≠ 0 ∧ rank l 4 = 7 ∧
    (∀ x : Fin 4 → L, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i)) ∧
    (∀ j ∈ ({0,1,2,3} : Finset (Fin 7)), w j ≠ 0) ∧
    ∀ u v : L, f 4 0 u = 0 → f 5 1 v = 0 →
      ∑ j ∈ ({0,1,2,3} : Finset (Fin 7)), w j * f j 0 u * f j 1 v = 0 := by
  have hd : finrank (ZMod 7) L = 3 := GaloisField.finrank 7 (by decide)
  let b := finBasisOfFinrankEq (ZMod 7) L hd
  have hl : b.coord 0 ≠ 0 := by
    intro h
    have h0 := DFunLike.congr_fun h (b 0)
    simp at h0
  have hq : Nat.card (ZMod 7) = 7 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hr : rank (b.coord 0) 4 = 7 := by
    simpa [hd, hq] using rank_general_threshold hl (n := 3) (by decide)
  obtain ⟨f, hf⟩ := (rank_le_iff (b.coord 0) 3 7).mp hr.le
  obtain ⟨w, hw, hrel⟩ := shortened_relation hl hf (by rw [hd]) hd.ge
    {0,1,2,3} {4} {5} (by decide) (by rw [hd]; decide) (by rw [hd]; decide)
    (by decide) (by decide) (by decide)
  refine ⟨b.coord 0, f, w, hl, hr, hf, hw, ?_⟩
  simpa using hrel
end
