module

public import QuadraticMultiplication.Threshold
public import Mathlib.Algebra.Order.Floor.Div

/-!
# Rank growth over infinite and finite fields

Over an infinite field the quadratic extension admits interpolation at all
arities. Over a finite field, counting nonzero evaluations gives a rounded
one-step lower bound and its exponential consequence. Multiplying the
outputs of two decompositions gives a block upper bound.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Concatenate the inputs and take all pairwise products of output vectors. -/
theorem MultDecomposes.combine {m n r s : ℕ}
    (hm : MultDecomposes F K m r) (hn : MultDecomposes F K n s) :
    MultDecomposes F K (m+n) (r*s) := by
  obtain ⟨u, f, hf⟩ := hm
  obtain ⟨v, g, hg⟩ := hn
  let w (p : Fin r × Fin s) := u p.1 * v p.2
  let a (p : Fin r × Fin s) := Fin.append (f p.1) (g p.2)
  refine ⟨fun j => w (finProdFinEquiv.symm j), fun j => a (finProdFinEquiv.symm j), fun x => ?_⟩
  rw [Fin.prod_univ_add, hf, hg, Finset.sum_mul_sum, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, a, w, Fin.prod_univ_add, Fin.append_left,
    Fin.append_right, smul_mul_smul_comm]

variable [FiniteDimensional F K] {l : K →ₗ[F] F}

/-- Submultiplicativity in the number of inputs, with one extra axis for the output. -/
theorem rank_submultiplicative (hl : l ≠ 0) (m n : ℕ) :
    rank l (m+n+1) ≤ rank l (m+1) * rank l (n+1) := by
  apply (rank_le_iff_multDecomposes hl _ _).mpr
  exact ((rank_le_iff_multDecomposes hl m _).mp le_rfl).combine
    ((rank_le_iff_multDecomposes hl n _).mp le_rfl)

/-- Use `k` blocks of size `m` and one block of size `r`. -/
theorem rank_blocks (hl : l ≠ 0) (k m r : ℕ) :
    rank l (k*m+r+1) ≤ rank l (m+1) ^ k * rank l (r+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm (k*m), Nat.add_assoc m, pow_succ', mul_assoc]
    exact (rank_submultiplicative hl _ _).trans (Nat.mul_le_mul_left _ ih)

/-- Every finite arity admits enough distinct finite interpolation nodes. -/
theorem rank_of_infinite [Infinite F] (hl : l ≠ 0) (hd : finrank F K = 2) (n : ℕ) :
    rank l (n+1) = n+1 :=
  rank_of_embedding hl hd (Fin.valEmbedding.trans (Infinite.natEmbedding F))

/-- The integral form of the incidence inequality. -/
theorem direction_iff_ceil {q r s : ℕ} (hq : 0 < q) :
    (q+1)*r ≤ q*s ↔ r + r ⌈/⌉ q ≤ s := by
  by_cases hrs : r ≤ s
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
    rw [Nat.succ_mul, Nat.mul_add, Nat.add_le_add_iff_left, Nat.add_le_add_iff_left,
      ceilDiv_le_iff_le_mul hq]
  · have h := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_le hrs) hq
    rw [Nat.succ_mul]
    omega

variable [Finite F]

theorem rank_ceil_lower (hl : l ≠ 0) (hd : finrank F K = 2) (n : ℕ) :
    rank l (n+1) + rank l (n+1) ⌈/⌉ Nat.card F ≤ rank l (n+2) :=
  (direction_iff_ceil (Nat.lt_trans Nat.zero_lt_one Finite.one_lt_card)).mp
    (rank_direction_bound hl hd n)

/-- Iterate the incidence bound from any starting arity. -/
theorem rank_iterate (hl : l ≠ 0) (hd : finrank F K = 2) (m k : ℕ) :
    (Nat.card F + 1)^k * rank l (m+1) ≤ Nat.card F ^ k * rank l (m+k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, pow_succ, mul_assoc]
    refine (Nat.mul_le_mul_left _ ih).trans ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (rank_direction_bound hl hd (m+k))

/-- Start the iteration at the last arity attaining the linear lower bound. -/
theorem rank_exponential_lower (hl : l ≠ 0) (hd : finrank F K = 2) (k : ℕ) :
    (Nat.card F + 1)^(k+1) ≤ Nat.card F ^ k * rank l (Nat.card F + k + 1) := by
  have h := rank_iterate hl hd (Nat.card F) k
  rw [(rank_eq_arity_iff hl hd _).mpr le_rfl, ← pow_succ] at h
  exact h

/-- Interpolate separately on each block of at most `q` inputs. -/
theorem rank_blocks_upper (hl : l ≠ 0) (hd : finrank F K = 2) (k r : ℕ)
    (hr : r ≤ Nat.card F) :
    rank l (k * Nat.card F + r + 1) ≤ (Nat.card F + 1)^k * (r+1) := by
  have h := rank_blocks hl k (Nat.card F) r
  rw [(rank_eq_arity_iff hl hd _).mpr le_rfl, (rank_eq_arity_iff hl hd _).mpr hr] at h
  exact h

end QuadraticMultiplication
