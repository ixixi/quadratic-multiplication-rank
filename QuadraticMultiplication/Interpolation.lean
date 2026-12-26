module

public import Mathlib.LinearAlgebra.Lagrange

/-!
# Interpolation at finite nodes and at infinity

For a product of `n` linear factors the coefficient of `X ^ n` gives the value
at infinity of the corresponding homogeneous product. The other `n` values
come from ordinary evaluation at distinct nodes.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Polynomial

/-- Recover a product of linear factors from its values at the nodes `u` and at infinity.
The reconstruction polynomials are independent of the factors. -/
theorem projective_interpolation {F : Type*} [Field F] {n : ℕ} (u : Fin n ↪ F) :
    ∃ (w : F[X]) (v : Fin n → F[X]), ∀ (a b : Fin n → F),
      (∏ i, (C (a i) + C (b i) * X)) =
        C (∏ i, b i) * w + ∑ j, C (∏ i, (a i + b i * u j)) * v j := by
  let I := Lagrange.interpolate Finset.univ u
  let U := fun j ↦ u j ^ n
  refine ⟨X ^ n - I U, Lagrange.basis Finset.univ u, ?_⟩
  intro a b
  let p := fun i ↦ C (a i) + C (b i) * X
  let B := ∏ i, b i
  let V := fun j ↦ ∏ i, (a i + b i * u j)
  have hp : ∀ i ∈ Finset.univ, (p i).natDegree ≤ 1 := by
    intro i _
    exact natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans_eq natDegree_X)
  have hdeg : (∏ i, p i).natDegree ≤ n := by
    apply (natDegree_prod_le Finset.univ p).trans
    simpa using Finset.sum_le_sum hp
  have htop : (∏ i, p i).coeff n = B := by
    simpa [p, B, coeff_C_mul_X] using coeff_prod_of_natDegree_le Finset.univ p 1 hp
  -- Using degree here also covers the zero remainder when n = 0.
  have hrem : ((∏ i, p i) - C B * X ^ n).degree < ↑(Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin, degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sub, coeff_C_mul_X_pow]
    rcases hm.eq_or_lt with rfl | hlt
    · rw [htop, ite_eq_left rfl, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hlt), ite_eq_right hlt.ne', sub_self]
  have h : (∏ i, p i) - C B * X ^ n = I (V - B • U) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ u.injective.injOn hrem ?_
    intro j _
    simp [p, U, V, eval_prod]
  rw [map_sub, map_smul, ← C_mul'] at h
  change (∏ i, p i) = C B * (X ^ n - I U) + I V
  rw [mul_sub, sub_add_eq_add_sub, add_comm _ (I V), ← sub_add_eq_add_sub]
  exact sub_eq_iff_eq_add.mp h

end QuadraticMultiplication
