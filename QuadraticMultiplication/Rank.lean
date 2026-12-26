module

public import QuadraticMultiplication.Pairing
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Ordinary rank of the scalar multiplication form

Each summand has its own linear form on each axis. The first axis can absorb a
change of output functional. Expanding a single input in a basis gives finite
decompositions before we take any minima.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- A length-s expression. Zero factors are allowed, and no symmetry is required. -/
def Decomposes (l : K →ₗ[F] F) (t s : ℕ) : Prop :=
  ∃ f : Fin s → Fin t → (K →ₗ[F] F), ∀ x : Fin t → K,
    l (∏ i, x i) = ∑ j, ∏ i, f j i (x i)

variable {l m : K →ₗ[F] F} {t s : ℕ}

/-- Absorb multiplication by a into the first factor of every summand. -/
theorem Decomposes.scale (h : Decomposes l (t + 1) s) (a : K) :
    Decomposes (pair l a) (t + 1) s := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun j => Fin.cons ((f j 0).comp (LinearMap.mul F K a))
    (fun i => f j i.succ), fun x => ?_⟩
  have hx := hf (Fin.cons (a * x 0) (fun i : Fin t => x i.succ))
  simpa only [pair_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    LinearMap.comp_apply, LinearMap.mul_apply', mul_assoc] using hx

theorem decomposes_one (l : K →ₗ[F] F) : Decomposes l 1 1 := by
  exact ⟨fun _ _ => l, fun x => by simp⟩

theorem Decomposes.pos (h : Decomposes l (t + 1) s) (hl : l ≠ 0) : 0 < s := by
  obtain ⟨f, hf⟩ := h
  by_contra! hs
  obtain rfl := Nat.eq_zero_of_le_zero hs
  apply hl
  ext y
  simpa [Fin.prod_univ_succ] using hf (Fin.cons y (fun _ : Fin t => (1 : K)))

/-- Pad an expression by zero rows. This uses the presence of at least one axis. -/
theorem Decomposes.mono {r : ℕ} (h : Decomposes l (t+1) s) (hs : s ≤ r) :
    Decomposes l (t+1) r := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  refine ⟨Fin.append f (fun _ : Fin k => 0), fun x => ?_⟩
  rw [Fin.sum_univ_add, hf]
  simp [Fin.prod_univ_succ]

variable [FiniteDimensional F K]

theorem decomposes_iff (hl : l ≠ 0) (hm : m ≠ 0) (t s : ℕ) :
    Decomposes l (t + 1) s ↔ Decomposes m (t + 1) s := by
  obtain ⟨a, ⟨_, ha⟩, _⟩ := existsUnique_multiplier hl hm
  obtain ⟨b, ⟨_, hb⟩, _⟩ := existsUnique_multiplier hm hl
  exact ⟨fun h => ha ▸ h.scale a, fun h => hb ▸ h.scale b⟩

/-- Expand the new input in a basis, reusing the decomposition for each basis vector. -/
theorem Decomposes.expand (h : Decomposes l (t + 1) s) :
    Decomposes l (t + 2) (finrank F K * s) := by
  let b := finBasis F K
  choose f hf using fun i => h.scale (b i)
  let g (p : Fin (finrank F K) × Fin s) : Fin (t + 2) → (K →ₗ[F] F) :=
    Fin.cons (b.coord p.1) (f p.1 p.2)
  refine ⟨fun j => g (finProdFinEquiv.symm j), fun x => ?_⟩
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, g, Fin.prod_univ_succ (n := t+1), Fin.cons_zero, Fin.cons_succ]
  conv_lhs => rw [← b.sum_repr (x 0)]
  rw [Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc, map_smul, smul_eq_mul, ← Finset.mul_sum]
  exact congrArg (b.repr (x 0) i * ·) (hf i fun k => x k.succ)

/-- Finiteness without an a priori rank or a minimizer. -/
theorem decomposes_pow (l : K →ₗ[F] F) (n : ℕ) :
    Decomposes l (n + 1) (finrank F K ^ n) := by
  induction n with
  | zero => simpa using decomposes_one l
  | succ n ih => rw [pow_succ']; exact ih.expand

theorem exists_length (l : K →ₗ[F] F) (t : ℕ) [NeZero t] : ∃ s, Decomposes l t s := by
  cases t with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact ⟨_, decomposes_pow l n⟩

open scoped Classical in
/-- The least length of an ordinary decomposition, only for positive arity. -/
def rank (l : K →ₗ[F] F) (t : ℕ) [NeZero t] : ℕ :=
  Nat.find (exists_length l t)

theorem rank_spec (l : K →ₗ[F] F) (t : ℕ) [NeZero t] : Decomposes l t (rank l t) := by
  classical
  exact Nat.find_spec (exists_length l t)

theorem Decomposes.rank_le [NeZero t] (h : Decomposes l t s) : rank l t ≤ s := by
  classical
  exact Nat.find_min' (exists_length l t) h

theorem rank_le_iff (l : K →ₗ[F] F) (t s : ℕ) :
    rank l (t+1) ≤ s ↔ Decomposes l (t+1) s :=
  ⟨fun h => (rank_spec l _).mono h, Decomposes.rank_le⟩

theorem rank_eq (hl : l ≠ 0) (hm : m ≠ 0) (t : ℕ) : rank l (t+1) = rank m (t+1) :=
  Nat.le_antisymm
    ((decomposes_iff hl hm t _).mpr (rank_spec m _)).rank_le
    ((decomposes_iff hl hm t _).mp (rank_spec l _)).rank_le

theorem rank_pos (hl : l ≠ 0) (t : ℕ) : 0 < rank l (t+1) :=
  (rank_spec l _).pos hl

theorem rank_one (hl : l ≠ 0) : rank l 1 = 1 :=
  Nat.le_antisymm (decomposes_one l).rank_le (rank_pos hl 0)

theorem rank_succ_le (l : K →ₗ[F] F) (t : ℕ) :
    rank l (t+2) ≤ finrank F K * rank l (t+1) :=
  (rank_spec l (t+1)).expand.rank_le

end QuadraticMultiplication
