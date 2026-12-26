module

import QuadraticMultiplication
import Mathlib.FieldTheory.Finite.Extension

/-! Regression checks for actual formulas, including an empty parameter space. -/

open QuadraticMultiplication Module

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev K := GaloisField 7 3
private theorem hd : finrank (ZMod 7) K = 3 := GaloisField.finrank 7 (by decide)
private theorem hq : Nat.card (ZMod 7) = 7 := by rw [Nat.card_eq_fintype_card,ZMod.card]

example : Nonempty (Quotient (Formula.classes (ZMod 7) K 3 7) ≃
    Formula.Parameters (ZMod 7) K 2 7) :=
  ⟨Formula.classification (by rw [hd]) (by decide) (by rw [hd]; decide)⟩

example : Nat.card (Quotient (Formula.classes (ZMod 7) K 3 7)) = 1481544 :=
  (Formula.count_cubic_seven hq hd).2.2

example : Nat.card (Quotient (Formula.classes (ZMod 7) K 4 9)) = 0 := by
  rw [Formula.count (by rw [hd]) (by decide) (by rw [hd]; decide),hq,hd,
    Nat.choose_eq_zero_of_lt (by decide),mul_zero,zero_mul]

example : fullDegreeCount 7 3 = 336 := by
  rw [fullDegreeCount_prime _ Nat.prime_three]
  decide

example : ∃ D : Formula (ZMod 2) (GaloisField 2 2) 3 6, threeValues D.out ∧
    ∀ i, threeValues (fun j => D.form j i) :=
  (binary_three_values (GaloisField.finrank 2 (by decide))).1

example {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [Infinite F]
    (n : ℕ) (hn : 2 ≤ n) :
    MultDecomposes F L n (1 + n * (finrank F L - 1)) ↔
      ∃ θ : L, IntermediateField.adjoin F ({θ} : Set L) = ⊤ := by
  rw [multiplication_simple_iff hn]
  exact and_iff_left ⟨Fin.valEmbedding.trans (Infinite.natEmbedding F)⟩

example (l : K →ₗ[ZMod 7] ZMod 7) (hl : l ≠ 0) :
    Nat.card (Quotient (scalarClasses l 4 7)) = 1481544 := by
  rw [← Nat.card_congr (Formula.dualClasses hl 3 7)]
  exact (Formula.count_cubic_seven hq hd).2.2

example (l : GaloisField 2 2 →ₗ[ZMod 2] ZMod 2) (hl : l ≠ 0) :
    Nat.card (twoDirectionClasses l 3) = 108 :=
  TwoDirections.count_binary (GaloisField.finrank 2 (by decide)) hl
    (by rw [Nat.card_eq_fintype_card,ZMod.card])

open Polynomial

example {F : Type*} [Field F] (P Q : F[X]) (hp : P.natDegree ≤ 1) (hq : Q.natDegree ≤ 2) :
    Formula.chart 1 0 3 (P * Q) =
      Formula.chart 1 0 1 P * Formula.chart 1 0 2 Q := by
  have h := Formula.chart_prod_sum (1 : F) 0 (Finset.univ : Finset Bool)
    (fun i => if i then P else Q) (fun i => if i then 1 else 2)
    (by intro i _; cases i <;> simp [hp,hq])
  simpa using h

example {F : Type*} [Field F] (a : F) (m : ℕ) (P : F[X]) :
    Formula.chart a 1 m P = P.eval (-a) := by
  simp [Formula.chart]

example {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    {n s : ℕ} (hs : s = 1 + n * (finrank F L - 1)) {D E : Formula F L n s}
    {b : Fin s → Ray F L} {g : Fin n → Ray F L} (h : D.Matches b g) (k : E.Matches b g) :
    ∀ j, ∃ c : Fin n → Fˣ, (∀ i, E.form j i = (c i : F) • D.form j i) ∧
      (∏ i, (c i : F)) • E.out j = D.out j :=
  h.rescale hs (Equiv.refl _) k
