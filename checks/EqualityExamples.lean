module

import QuadraticMultiplication
import Mathlib.FieldTheory.Finite.Extension

open Module QuadraticMultiplication QuadraticMultiplication.Doubling

-- Choose the representatives independently, even when some factors coincide.
example {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [Finite F]
    (hd : finrank F K = 2) {t N : ℕ} {f : Fin N → Fin t → K →ₗ[F] F}
    (hf : ∀ j i, f j i ≠ 0) (u : Fin t → Fin N → K)
    (hu : ∀ i j, u i j ≠ 0) (hker : ∀ i j, f j i (u i j) = 0) :
    kernelLabels f = fun i j => -(u i j) / (u i j) ^ Nat.card F := by
  funext i j
  exact kernelLabels_eq hd (hf j i) _ (hu i j) (hker i j)

-- Four axes. The split and the two orthogonal spaces exist for an actual formula.
example {l : GaloisField 2 2 →ₗ[ZMod 2] ZMod 2} (hl : l ≠ 0) :
    ∃ f : Fin 6 → Fin 4 → GaloisField 2 2 →ₗ[ZMod 2] ZMod 2,
      (∀ x : Fin 4 → GaloisField 2 2, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i)) ∧
      ∃ w I, I.Nonempty ∧ I ≠ Finset.univ ∧
        Tight (kernelLabels f) w I ∧ Tight (kernelLabels f) w Iᶜ := by
  have hq : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card,ZMod.card]
  have hd : finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 (by decide)
  have he : rank l 4 = 6 := by simpa [hq] using rank_doubling hl hd
  have hf := rank_spec l 4
  rw [he] at hf
  obtain ⟨f,hf⟩ := hf
  obtain ⟨w,_,_,hs,_⟩ := doubling_structure hl hd (by omega) (by omega) hf
  exact ⟨f,hf,w,hs⟩

-- Five axes. Each length-eight formula has a three-axis set of dimension at most six.
example {l : GaloisField 3 2 →ₗ[ZMod 3] ZMod 3} (hl : l ≠ 0) :
    ∃ f : Fin 8 → Fin 5 → GaloisField 3 2 →ₗ[ZMod 3] ZMod 3,
      (∀ x : Fin 5 → GaloisField 3 2, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i)) ∧
      ∃ I : Finset (Fin 5), I.card = 3 ∧ partialDim (kernelLabels f) I ≤ 6 := by
  have hq : Nat.card (ZMod 3) = 3 := by rw [Nat.card_eq_fintype_card,ZMod.card]
  have hd : finrank (ZMod 3) (GaloisField 3 2) = 2 := GaloisField.finrank 3 (by decide)
  have he : rank l 5 = 8 := by simpa [hq] using rank_doubling hl hd
  have hf := rank_spec l 5
  rw [he] at hf
  obtain ⟨f,hf⟩ := hf
  obtain ⟨I,hi,hb,_⟩ := doubling_dependent_triple hl hd hq.ge (by omega) (by omega) hf
  exact ⟨f,hf,I,hi,hb⟩

-- The kernel labels run through the norm-one subgroup even in characteristic two.
example :
    Nat.card (Units.map (Algebra.norm (ZMod 2) (S := GaloisField 2 2))).ker = 3 := by
  have hd : finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 (by decide)
  rw [(kernel_label_equiv hd).1, Nat.card_eq_fintype_card, ZMod.card]

-- The minus sign sends the identity direction to minus one.
example :
    ∃ e : Ray (ZMod 3) (GaloisField 3 2) ≃
        (Units.map (Algebra.norm (ZMod 3) (S := GaloisField 3 2))).ker,
      ((e 1).val : GaloisField 3 2) = -1 := by
  have hd : finrank (ZMod 3) (GaloisField 3 2) = 2 := GaloisField.finrank 3 (by decide)
  obtain ⟨e, he⟩ := (kernel_label_equiv hd).2
  exact ⟨e, by simpa using he 1⟩

-- Count the scalar choices in Theorem 13.7 directly from the general formula quotient.
example {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [Finite F]
    {l : K →ₗ[F] F} (hl : l ≠ 0) (hd : finrank F K = 2) :
    Nat.card (Quotient (decompositionSetoid l (Nat.card F + 1))) =
      (Nat.card F + 1) ^ (Nat.card F - 1) := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  change Nat.card (Quotient (scalarClasses l (Nat.card F + 1) (Nat.card F + 1))) = _
  rw [← Nat.card_congr (Formula.dualClasses hl (Nat.card F) (Nat.card F + 1)),
    Formula.count_quadratic hq hd, Nat.choose_self, one_mul]

-- Start the two-element-field calculation in Corollary 14.4 with general doubling.
example {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [Finite F]
    {l : K →ₗ[F] F} (hl : l ≠ 0) (hd : finrank F K = 2) (hq : Nat.card F = 2) :
    rank l 5 = 9 := by
  have h4 : rank l 4 = 6 := by simpa [hq] using rank_doubling hl hd
  have lower := rank_direction_bound hl hd 3
  rw [hq, h4] at lower
  have upper := rank_submultiplicative hl 2 2
  rw [(rank_eq_arity_iff hl hd 2).mpr hq.ge] at upper
  change 3 * 6 ≤ 2 * rank l 5 at lower
  exact Nat.le_antisymm upper (by omega)
