module

public import QuadraticMultiplication.Griesmer
public import QuadraticMultiplication.Output
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Attainment of the linear lower bound in higher degree

For a power basis of degree `d`, each input is represented by a polynomial of
degree at most `d - 1`. Interpolating their product uses `n * (d - 1)` finite
nodes and a coefficient at infinity. Over finite fields this leaves at most
one possible input count between sufficiency and the Griesmer obstruction.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module Polynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {n m : ℕ}

/-- Interpolate a product of `n` polynomials of degree at most `m`. The value at
infinity is the product of their coefficients at degree `m`, possibly zero. -/
theorem interpolate_product (u : Fin (n*m) ↪ F) :
    ∃ (w : F[X]) (v : Fin (n*m) → F[X]), ∀ p : Fin n → F[X],
      (∀ i, (p i).natDegree ≤ m) →
      (∏ i, p i) = C (∏ i, (p i).coeff m) * w +
        ∑ j, C (∏ i, eval (u j) (p i)) * v j := by
  let I := Lagrange.interpolate Finset.univ u
  let U := fun j ↦ u j ^ (n*m)
  refine ⟨X ^ (n*m) - I U, Lagrange.basis Finset.univ u, ?_⟩
  intro p hp
  let B := ∏ i, (p i).coeff m
  let V := fun j ↦ ∏ i, eval (u j) (p i)
  have hdeg : (∏ i, p i).natDegree ≤ n*m := by
    apply (natDegree_prod_le Finset.univ p).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hp i
  have htop : (∏ i, p i).coeff (n*m) = B := by
    simpa [B] using coeff_prod_of_natDegree_le Finset.univ p m fun i _ => hp i
  have hrem : ((∏ i, p i) - C B * X ^ (n*m)).degree <
      ↑(Finset.univ : Finset (Fin (n*m))).card := by
    rw [Finset.card_univ, Fintype.card_fin, degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_sub, coeff_C_mul_X_pow]
    rcases hk.eq_or_lt with rfl | hlt
    · rw [htop, ite_eq_left rfl, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hlt), ite_eq_right hlt.ne', sub_self]
  have h : (∏ i, p i) - C B * X ^ (n*m) = I (V - B • U) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ u.injective.injOn hrem ?_
    intro j _
    simp [U, V, eval_prod]
  rw [map_sub, map_smul, ← C_mul'] at h
  change (∏ i, p i) = C B * (X ^ (n*m) - I U) + I V
  rw [mul_sub, sub_add_eq_add_sub, add_comm _ (I V), ← sub_add_eq_add_sub]
  exact sub_eq_iff_eq_add.mp h

private theorem power_coordinates (b : PowerBasis F K) :
    ∃ P : K →ₗ[F] F[X], ∀ x, (P x).natDegree ≤ finrank F K - 1 ∧ aeval b.gen (P x) = x := by
  let P : K →ₗ[F] F[X] := b.basis.constr F (fun i => X ^ (i : ℕ))
  have he (x : K) : P x = ∑ i, b.basis.repr x i • (X : F[X]) ^ (i : ℕ) := by
    conv_lhs => rw [← b.basis.sum_repr x]
    simp only [P, map_sum, map_smul, Basis.constr_basis]
  refine ⟨P, fun x => ?_⟩
  rw [he]
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_smul_le _ _).trans
    rw [natDegree_X_pow, b.finrank]
    omega
  · simp only [map_sum, map_smul, map_pow, aeval_X, ← b.basis_eq_pow]
    exact b.basis.sum_repr x

/-- A power basis and enough distinct nodes suffice, including the empty product. -/
theorem multDecomposes_of_powerBasis (b : PowerBasis F K) (u : Fin (n*(finrank F K - 1)) ↪ F) :
    MultDecomposes F K n (1 + n*(finrank F K - 1)) := by
  rw [Nat.add_comm]
  obtain ⟨P, hP⟩ := power_coordinates b
  obtain ⟨w, v, hv⟩ := interpolate_product u
  let ev : F[X] →ₐ[F] K := aeval b.gen
  let z := (lcoeff F (finrank F K - 1)).comp P
  let a := fun j => (leval (u j)).comp P
  refine ⟨Fin.cons (ev w) (fun j => ev (v j)),
    Fin.cons (fun _ => z) (fun j _ => a j), fun x => ?_⟩
  have hx : (∏ i, x i) = ev (∏ i, P (x i)) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => (hP (x i)).2.symm
  rw [hx, hv (fun i => P (x i)) (fun i => (hP (x i)).1), Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, map_add, map_sum, map_mul, ev, aeval_C,
    Algebra.smul_def]
  rfl

variable [FiniteDimensional F K] {l : K →ₗ[F] F}

/-- Over a finite field, a power basis is available for every finite extension. -/
theorem rank_general_nodes [Finite F] (hl : l ≠ 0)
    (hn : n * (finrank F K - 1) ≤ Nat.card F) :
    rank l (n+1) = 1 + n * (finrank F K - 1) := by
  let := Fintype.ofFinite F
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (n * (finrank F K - 1))) (β := F)
    (by simpa [Nat.card_eq_fintype_card] using hn)
  refine Nat.le_antisymm ((rank_le_iff_multDecomposes hl n _).mpr ?_) (rank_lower hl n)
  exact multDecomposes_of_powerBasis (Field.powerBasisOfFiniteOfSeparable F K) u

variable [Finite F]

/-- The sufficient input count and the obstruction differ by at most one. -/
theorem rank_threshold_interval (hl : l ≠ 0) (hd : 2 ≤ finrank F K) (n : ℕ) :
    (n ≤ Nat.card F / (finrank F K - 1) →
      rank l (n+1) = 1 + n * (finrank F K - 1)) ∧
    (rank l (n+1) = 1 + n * (finrank F K - 1) →
      n ≤ Nat.card F ⌈/⌉ (finrank F K - 1)) ∧
    Nat.card F ⌈/⌉ (finrank F K - 1) ≤ Nat.card F / (finrank F K - 1) + 1 := by
  have hp : 0 < finrank F K - 1 := by omega
  refine ⟨fun h => rank_general_nodes hl ((Nat.le_div_iff_mul_le hp).mp h), ?_,
    (ceilDiv_le_iff_le_mul hp).mpr (Nat.lt_mul_div_succ _ hp).le⟩
  cases n with
  | zero => exact fun _ => Nat.zero_le _
  | succ m =>
    intro he
    have h1 := size_constraint_of_minimal_length hl hd m he
    have hq : 0 < Nat.card F := Nat.lt_trans Nat.zero_lt_one Finite.one_lt_card
    have h2 : Nat.card F ≤ (finrank F K - 1) * (Nat.card F ⌈/⌉ (finrank F K - 1)) :=
      (ceilDiv_le_iff_le_mul hp).mp le_rfl
    rw [Nat.mul_comm] at h1
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le (by omega) h2)

/-- The attainable input counts form an initial segment with one of two endpoints. -/
theorem rank_threshold_exists (hl : l ≠ 0) (hd : 2 ≤ finrank F K) :
    ∃ k : ℕ, (k = Nat.card F / (finrank F K - 1) ∨
      k = Nat.card F ⌈/⌉ (finrank F K - 1)) ∧
      ∀ n : ℕ, rank l (n+1) = 1 + n * (finrank F K - 1) ↔ n ≤ k := by
  let k := Nat.card F ⌈/⌉ (finrank F K - 1)
  by_cases h : rank l (k+1) = 1 + k * (finrank F K - 1)
  · refine ⟨k, Or.inr rfl, fun n => ⟨(rank_threshold_interval hl hd n).2.1, ?_⟩⟩
    intro hn
    obtain ⟨hsmall, _, hgap⟩ := rank_threshold_interval hl hd n
    rcases hn.eq_or_lt with rfl | hlt
    · exact h
    · exact hsmall (Nat.le_of_lt_succ (hlt.trans_le hgap))
  · refine ⟨Nat.card F / (finrank F K - 1), Or.inl rfl, fun n => ?_⟩
    obtain ⟨hsmall, hlarge, hgap⟩ := rank_threshold_interval hl hd n
    refine ⟨fun he => ?_, hsmall⟩
    have hne : n ≠ k := by rintro rfl; exact h he
    exact Nat.le_of_lt_succ (((hlarge he).lt_of_ne hne).trans_le hgap)

/-- If the degree minus one divides `q`, interpolation attains the bound
at precisely the input counts allowed by the Griesmer estimate. -/
theorem rank_threshold_of_dvd (hl : l ≠ 0) (hd : 2 ≤ finrank F K)
    (hdiv : finrank F K - 1 ∣ Nat.card F) (n : ℕ) :
    rank l (n+1) = 1 + n * (finrank F K - 1) ↔
      n * (finrank F K - 1) ≤ Nat.card F := by
  refine ⟨fun he => ?_, rank_general_nodes hl⟩
  have hp : 0 < finrank F K - 1 := by omega
  have h := (rank_threshold_interval hl hd n).2.1 he
  apply (Nat.le_div_iff_mul_le hp).mp
  refine h.trans ((ceilDiv_le_iff_le_mul hp).mpr ?_)
  rw [Nat.mul_comm, Nat.div_mul_cancel hdiv]

end QuadraticMultiplication
