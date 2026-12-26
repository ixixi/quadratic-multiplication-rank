module

public import QuadraticMultiplication.DoublingBlocks
public import QuadraticMultiplication.DoublingSelection
public import QuadraticMultiplication.Growth
public import QuadraticMultiplication.EndpointsSpan
public import QuadraticMultiplication.RigidityGrowth

/-!
# Rank doubling beyond interpolation and subsequent growth

A shortest expression gives partial product spaces in complementary sets
of axes. A suitable split makes the dimension on each side at least twice
the number of its axes, forcing the lower bound over the base field.
-/

@[expose] public section

namespace QuadraticMultiplication
open Finset Module

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [Finite F]
  {l : K →ₗ[F] F} {t : ℕ}

/-- Both sides of the split use the same decomposition and the same coordinate system. -/
theorem Doubling.bound_of_growth {N : ℕ} {z : Fin t → Fin N → K}
    {f : Fin N → Fin t → K →ₗ[F] F}
    (hl : l ≠ 0) (hd : finrank F K = 2) (ht : Nat.card F + 2 ≤ t)
    (hf : ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (hker : ∀ i j k, z i j = z i k ↔ kernelRay (f j i) = kernelRay (f k i))
    (hcap : ∀ I : Finset (Fin t), I.Nonempty → I ≠ univ →
      partialDim z I + partialDim z Iᶜ ≤ N + 2)
    (hsingle : ∀ i, 2 ≤ partialDim z {i})
    (hpair : ∀ i k, ¬axisProportional z i k → 4 ≤ partialDim z {i,k})
    (hstep : ∀ I : Finset (Fin t), I.Nonempty → #I + 3 ≤ t →
      ∀ i ∉ I, ∀ k ∉ I, ¬axisProportional z i k →
      partialDim z I + 2 ≤ partialDim z (insert i I) ∨
      partialDim z I + 2 ≤ partialDim z (insert k I)) :
    2 * t ≤ N + 2 := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  obtain ⟨I,hi,hp,ha,hb⟩ := split_axes (by omega) (proportional_equiv z)
    hsingle hpair hstep (companion hl hd hf hker ht)
  have hc := hcap I hi hp
  have he := card_compl I
  rw [Fintype.card_fin] at he
  omega

/-- After the interpolation threshold, every new arity has rank at least
twice its number of multiplication inputs. -/
theorem rank_after_threshold [NeZero t] (hl : l ≠ 0) (hd : finrank F K = 2) (ht : Nat.card F + 2 ≤ t) :
    2 * t - 2 ≤ rank l t := by
  obtain ⟨f,hf⟩ := rank_spec l t
  obtain ⟨z,w,hz,hker⟩ := endpoints_of_shortest hl hd hf le_rfl
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have h := Doubling.bound_of_growth hl hd ht hf hker hz.cap
    (hz.single_dim (by omega)) (hz.pair_dim (by omega)) hz.growth_step
  omega

/-- One input past the interpolation threshold doubles the rank. -/
theorem rank_doubling (hl : l ≠ 0) (hd : finrank F K = 2) :
    rank l (Nat.card F + 2) = 2 * (Nat.card F + 1) := by
  have h := rank_after_threshold hl hd (t := Nat.card F + 2) le_rfl
  exact Nat.le_antisymm (rank_next_bounds hl hd).2 (by omega)

/-- In terms of multiplication itself, exactly the lengths at or above
twice the input count are available at this arity. -/
theorem multiplication_doubling (hd : finrank F K = 2) (s : ℕ) :
    MultDecomposes F K (Nat.card F + 1) s ↔ 2 * (Nat.card F + 1) ≤ s := by
  let b := finBasisOfFinrankEq F K hd
  have hl : b.coord 0 ≠ 0 := by
    intro h
    have h0 := DFunLike.congr_fun h (b 0)
    simp at h0
  rw [← rank_le_iff_multDecomposes hl,rank_doubling hl hd]

/-- Starting at `t = q + 2`, the rounded direction bound adds at least
three terms per additional axis. -/
theorem rank_linear_after_doubling (hl : l ≠ 0) (hd : finrank F K = 2) (j : ℕ) :
    2 * (Nat.card F + 1) + 3*j ≤ rank l (Nat.card F + 2 + j) := by
  induction j with
  | zero => simp [rank_doubling hl hd]
  | succ j ih =>
    have hq : 1 < Nat.card F := Finite.one_lt_card
    have h := rank_ceil_lower hl hd (Nat.card F + 1 + j)
    simp only [show Nat.card F + 1 + j + 1 = Nat.card F + 2 + j by omega,
        show Nat.card F + 1 + j + 2 = Nat.card F + 2 + (j+1) by omega] at h
    have hc : 2 < rank l (Nat.card F + 2 + j) ⌈/⌉ Nat.card F := by
      by_contra! he
      have := (ceilDiv_le_iff_le_mul (show 0 < Nat.card F by omega)).mp he
      omega
    omega

/-- The twice-input-count bound is strict at every later arity. -/
theorem rank_strict_after_doubling [NeZero t] (hl : l ≠ 0) (hd : finrank F K = 2)
    (ht : Nat.card F + 2 < t) : 2*t - 2 < rank l t := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ht.le
  have h := rank_linear_after_doubling hl hd j
  subst t
  omega

/-- The incidence estimate can be restarted at twice the former rank. -/
theorem rank_exponential_after_doubling (hl : l ≠ 0) (hd : finrank F K = 2) (j : ℕ) :
    (Nat.card F + 1)^j * (2 * (Nat.card F + 1)) ≤
      Nat.card F ^ j * rank l (Nat.card F + 2 + j) := by
  have h := rank_iterate hl hd (Nat.card F + 1) j
  simp only [rank_doubling hl hd, show Nat.card F + 1 + j + 1 = Nat.card F + 2 + j by omega] at h
  exact h

end QuadraticMultiplication
