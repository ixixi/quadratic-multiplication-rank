module

public import QuadraticMultiplication.Output
public import QuadraticMultiplication.Directions
public import QuadraticMultiplication.Interpolation

/-!
# The interpolation threshold for a quadratic extension

Use one evaluation at infinity and n distinct finite evaluation points.
Double counting shows that the resulting rank cannot persist past the
projective line over a finite field.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module Polynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable {l : K →ₗ[F] F} {n : ℕ}

/-- Normalize the coordinates of a quadratic extension by its first basis vector. -/
private theorem basis_eval (b : Basis (Fin 2) F K) (x : K) :
    x = (algebraMap F K (b.coord 0 x) + algebraMap F K (b.coord 1 x) * (b 1 / b 0)) * b 0 := by
  have hb := b.sum_repr x
  rw [Fin.sum_univ_two, Algebra.smul_def, Algebra.smul_def] at hb
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ (b.ne_zero 0)]
  exact hb.symm

variable [FiniteDimensional F K]

/-- The evaluation at infinity is the second coordinate of each input. -/
theorem multDecomposes_of_embedding (hd : finrank F K = 2) (u : Fin n ↪ F) :
    MultDecomposes F K n (n+1) := by
  let b := finBasisOfFinrankEq F K hd
  let z := b 1 / b 0
  obtain ⟨w, v, h⟩ := projective_interpolation u
  let out (p : F[X]) := aeval z p * b 0 ^ n
  let a := b.coord 0
  let c := b.coord 1
  let factors (j : Fin n) (_ : Fin n) := a + u j • c
  refine ⟨Fin.cons (out w) (fun j => out (v j)), Fin.cons (fun _ => c) factors, fun x => ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hx : (∏ i, x i) =
      aeval z (∏ i, (C (a (x i)) + C (c (x i)) * X)) * b 0 ^ n := by
    simp only [map_prod, map_add, map_mul, aeval_C, aeval_X]
    conv_rhs => rhs; rw [← Fintype.card_fin n, ← Finset.card_univ, ← Finset.prod_const]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => basis_eval b (x i)
  rw [hx, h (fun i => a (x i)) (fun i => c (x i)), map_add, map_sum, add_mul, Finset.sum_mul]
  simp only [map_mul, aeval_C, mul_assoc, out, Algebra.smul_def, factors, LinearMap.add_apply,
    LinearMap.smul_apply, Algebra.algebraMap_self_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_comm (u j)]

theorem rank_of_embedding (hl : l ≠ 0) (hd : finrank F K = 2) (u : Fin n ↪ F) :
    rank l (n+1) = n+1 :=
  Nat.le_antisymm
    ((multDecomposes_iff hl n _).mp (multDecomposes_of_embedding hd u)).rank_le
    (arity_le_rank hl hd.ge n)

variable [Finite F]

/-- Past the projective line, the direction bound rules out rank equal to arity. -/
theorem rank_strict (hl : l ≠ 0) (hd : finrank F K = 2) (hn : Nat.card F < n) :
    n+1 < rank l (n+1) := by
  cases n with
  | zero => omega
  | succ m =>
    have h := (Nat.mul_le_mul_left (Nat.card F + 1) (arity_le_rank hl hd.ge m)).trans
      (rank_direction_bound hl hd m)
    apply Nat.lt_of_mul_lt_mul_left (a := Nat.card F)
    refine lt_of_lt_of_le ?_ h
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_succ (Nat.card F) (m+1)]
    exact Nat.add_lt_add_left hn _

/-- Exact criterion for the quadratic interpolation bound to be attained. -/
theorem rank_eq_arity_iff (hl : l ≠ 0) (hd : finrank F K = 2) (n : ℕ) :
    rank l (n+1) = n+1 ↔ n ≤ Nat.card F := by
  constructor
  · intro h
    by_contra! hn
    exact (rank_strict hl hd hn).ne h.symm
  · intro hn
    let := Fintype.ofFinite F
    obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := F)
      (by simpa [Nat.card_eq_fintype_card] using hn)
    exact rank_of_embedding hl hd u

theorem rank_next_bounds (hl : l ≠ 0) (hd : finrank F K = 2) :
    Nat.card F + 3 ≤ rank l (Nat.card F + 2) ∧
      rank l (Nat.card F + 2) ≤ 2 * (Nat.card F + 1) := by
  refine ⟨rank_strict hl hd (Nat.lt_succ_self _), ?_⟩
  have h := rank_succ_le l (Nat.card F)
  rw [hd, (rank_eq_arity_iff hl hd _).mpr le_rfl] at h
  exact h

/-- The threshold for multiplication itself, with no choice of output functional
in the statement. The first conjunct excludes any shorter expression. -/
theorem multiplication_threshold (hd : finrank F K = 2) (n : ℕ) :
    (∀ s, MultDecomposes F K n s → n+1 ≤ s) ∧
      (MultDecomposes F K n (n+1) ↔ n ≤ Nat.card F) := by
  let b := finBasisOfFinrankEq F K hd
  have hl : b.coord 0 ≠ 0 := by
    intro h
    have h0 := DFunLike.congr_fun h (b 0)
    simp at h0
  have lower := arity_le_rank hl hd.ge n
  refine ⟨fun s h => lower.trans ((rank_le_iff_multDecomposes hl n s).mpr h), ?_⟩
  rw [← rank_le_iff_multDecomposes hl, ← rank_eq_arity_iff hl hd]
  exact ⟨fun h => Nat.le_antisymm h lower, fun h => h.le⟩

end QuadraticMultiplication
