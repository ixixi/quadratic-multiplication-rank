module

public import QuadraticMultiplication.Contraction
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Counting nonzero evaluations in a quadratic extension

Count pairs of a nonzero vector and a linear form that does not vanish on it.
This counts each projective direction with multiplicity `q - 1`.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [Finite F] [FiniteDimensional F K]

/-- If at least `r` forms survive evaluation at every nonzero vector, then
`(q + 1) r ≤ q s` for a family of `s` forms over the field of order `q`. -/
theorem card_mul_le_of_support (hd : finrank F K = 2) {r s : ℕ}
    (α : Fin s → (K →ₗ[F] F)) (h : ∀ a : K, a ≠ 0 → r ≤ {j | α j a ≠ 0}.ncard) :
    (Nat.card F + 1) * r ≤ Nat.card F * s := by
  classical
  let q := Nat.card F
  have : Finite K := Module.finite_of_finite F
  let := Fintype.ofFinite K
  have hK : Nat.card K = q ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := F), hd]
  -- Each kernel contains at least q vectors, including when the form is zero.
  have hker (j : Fin s) : q ≤ Nat.card (LinearMap.ker (α j)) := by
    have hdim : 1 ≤ finrank F (LinearMap.ker (α j)) :=
      Submodule.one_le_finrank_iff.mpr <|
        LinearMap.ker_ne_bot_of_finrank_lt (by rw [finrank_self, hd]; decide)
    rw [Module.natCard_eq_pow_finrank (K := F)]
    exact Nat.le_self_pow (Nat.ne_of_gt hdim) q
  have hcount : (Finset.univ.erase (0 : K)).card * r ≤
      (Finset.univ : Finset (Fin s)).card * (q ^ 2 - q) := by
    refine Finset.card_mul_le_card_mul (fun a j ↦ α j a ≠ 0) ?_ ?_
    · intro a ha
      rw [← Set.ncard_coe_finset, Finset.coe_bipartiteAbove]
      simpa only [Finset.mem_univ, true_and] using h a (Finset.mem_erase.mp ha).1
    · intro j _
      rw [← Set.ncard_coe_finset, Finset.coe_bipartiteBelow]
      refine le_trans (Set.ncard_le_ncard (t := (LinearMap.ker (α j) : Set K)ᶜ)
        (fun _ ha ↦ ha.2)) ?_
      rw [Set.ncard_compl, hK, ← Nat.card_coe_set_eq]
      exact Nat.sub_le_sub_left (hker j) _
  -- Cancel the common multiplicity of each direction.
  have hsq : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    rw [sq, Nat.sub_mul, one_mul, mul_add, mul_one, ← Nat.sub_sub, Nat.add_sub_cancel]
  have hdiff : q ^ 2 - q = (q - 1) * q := by rw [sq, Nat.sub_mul, one_mul]
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ← Nat.card_eq_fintype_card, hK, Finset.card_univ, Fintype.card_fin, hsq, hdiff,
    mul_assoc, mul_comm s, mul_assoc] at hcount
  exact Nat.le_of_mul_le_mul_left hcount (Nat.sub_pos_of_lt Finite.one_lt_card)

/-- Contract a shortest decomposition in all directions of the quadratic extension. -/
theorem rank_direction_bound {l : K →ₗ[F] F} (hl : l ≠ 0) (hd : finrank F K = 2) (t : ℕ) :
    (Nat.card F + 1) * rank l (t + 1) ≤ Nat.card F * rank l (t + 2) := by
  obtain ⟨f, hf⟩ := rank_spec l (t + 2)
  exact card_mul_le_of_support hd (fun j ↦ f j 0) fun _ ha ↦ rank_le_support hl f hf ha

end QuadraticMultiplication
