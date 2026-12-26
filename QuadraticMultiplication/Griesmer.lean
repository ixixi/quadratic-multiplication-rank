module

public import QuadraticMultiplication.Contraction
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.FieldTheory.Finiteness

/-!
# The Griesmer bound for a family of linear forms

A minimum-weight nonzero vector determines a smaller family on a hyperplane.
Averaging weights along a line gives the lower bound needed for induction.
Applying this bound to the factors of a shortest decomposition yields the
rank inequality in arbitrary finite degree.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module Finset

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]

private def weight (α : J → V →ₗ[F] F) (S : Finset J) (x : V) : ℕ := by
  classical
  exact #{j ∈ S | α j x ≠ 0}

section
variable [Fintype F]

open scoped Classical in
private theorem count_one_form (u v : F) :
    (∑ c : F, if u + c * v ≠ 0 then 1 else 0) + (if v ≠ 0 then 1 else 0) =
      Fintype.card F * ((if v = 0 then (if u ≠ 0 then 1 else 0) else 0) +
        (if v ≠ 0 then 1 else 0)) := by
  by_cases hv : v = 0
  · simp [hv]
  have he (c : F) : u + c * v ≠ 0 ↔ c ≠ -u / v := by
    rw [Ne, Ne, eq_div_iff hv, eq_neg_iff_add_eq_zero, add_comm]
  rw [ite_eq_left hv, ite_eq_right hv, zero_add, mul_one]
  simp_rw [he]
  rw [← Finset.card_filter, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Nat.sub_add_cancel Fintype.card_pos]

/- On a line parallel to `a`, a form that does not annihilate `a` vanishes exactly once.
The remaining forms have constant value. -/
open scoped Classical in
private theorem line_weight (α : J → V →ₗ[F] F) (S : Finset J) (a x : V) :
    (∑ c : F, weight α S (x + c • a)) + weight α S a =
      Fintype.card F * (weight α (S.filter fun j => α j a = 0) x + weight α S a) := by
  simp only [weight, card_filter, map_add, map_smul, smul_eq_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.sum_filter, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => count_one_form (α j x) (α j a)

open scoped Classical in
private theorem weight_restricted (α : J → V →ₗ[F] F) (S : Finset J) (a : V)
    (ha : ∀ y, y ≠ 0 → weight α S a ≤ weight α S y) (x : V)
    (hx : ∀ c : F, x + c • a ≠ 0) :
    weight α S a ⌈/⌉ Fintype.card F ≤ weight α (S.filter fun j => α j a = 0) x := by
  apply (ceilDiv_le_iff_le_mul Fintype.card_pos).mpr
  have hlow : Fintype.card F * weight α S a ≤ ∑ c : F, weight α S (x + c • a) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun c _ => ha _ (hx c)
  have he := line_weight α S a x
  rw [Nat.mul_add] at he
  omega

private theorem ceil_shift {q : ℕ} (hq : 0 < q) (r i : ℕ) :
    r ⌈/⌉ (q^(i+1)) = (r ⌈/⌉ q) ⌈/⌉ (q^i) := by
  apply eq_of_forall_ge_iff
  intro b
  rw [ceilDiv_le_iff_le_mul (pow_pos hq _), ceilDiv_le_iff_le_mul (pow_pos hq _),
    ceilDiv_le_iff_le_mul hq, pow_succ', Nat.mul_assoc]

private theorem weight_bound (d : ℕ)
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hd : finrank F V = d) (α : J → V →ₗ[F] F) (S : Finset J) (r : ℕ)
    (hw : ∀ x, x ≠ 0 → r ≤ weight α S x) :
    (∑ i ∈ range d, r ⌈/⌉ (Fintype.card F ^ i)) ≤ S.card := by
  classical
  induction d generalizing V S r with
  | zero => simp
  | succ d ih =>
    by_cases hr : r = 0
    · simp [hr]
    let : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hd]; exact Nat.succ_pos _)
    let : Finite V := Module.finite_of_finite F
    let := Fintype.ofFinite V
    have ht : (Finset.univ.erase (0 : V)).Nonempty := by
      obtain ⟨x, hx⟩ := exists_ne (0 : V)
      exact ⟨x, by simp [hx]⟩
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ (weight α S) ht
    have hm (x : V) (hx : x ≠ 0) : weight α S a ≤ weight α S x :=
      hmin x (by simp [hx])
    have hra := hw a (Finset.mem_erase.mp ha).1
    have hwpos : 0 < weight α S a := (Nat.pos_of_ne_zero hr).trans_le hra
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hwpos
    have hj0 : α j a ≠ 0 := (Finset.mem_filter.mp hj).2
    have hj' : α j ≠ 0 := by intro h; exact hj0 (by rw [h]; rfl)
    let H := LinearMap.ker (α j)
    have hdim : finrank F H = d := Nat.succ.inj
      ((Module.Dual.finrank_ker_add_one_of_ne_zero hj').trans hd)
    let β := fun k => (α k).comp H.subtype
    let T := S.filter fun k => α k a = 0
    have hT (x : H) (hx : x ≠ 0) : r ⌈/⌉ Fintype.card F ≤ weight β T x := by
      have hline (c : F) : x.val + c • a ≠ 0 := by
        intro he
        have hz := congrArg (α j) he
        rw [map_add, map_smul, LinearMap.mem_ker.mp x.property, zero_add, smul_eq_mul,
          map_zero] at hz
        have hc := (mul_eq_zero.mp hz).resolve_right hj0
        rw [hc, zero_smul, add_zero] at he
        exact hx (Subtype.ext he)
      have hsub := weight_restricted α S a hm x hline
      apply (ceilDiv_le_iff_le_mul Fintype.card_pos).mpr
      exact hra.trans ((ceilDiv_le_iff_le_mul Fintype.card_pos).mp hsub)
    have hi := ih hdim β T _ hT
    have hcard : T.card + weight α S a = S.card :=
      card_filter_add_card_filter_not (s := S) (fun k => α k a = 0)
    rw [sum_range_succ', pow_zero, ceilDiv_one, ← hcard]
    simp_rw [ceil_shift Fintype.card_pos r]
    exact Nat.add_le_add hi hra

end

/-- The Griesmer bound with a lower estimate on the number of nonzero evaluations.
Neither distinctness nor nonvanishing of the individual forms is required. -/
theorem griesmer_of_support [Finite F] [FiniteDimensional F V] {s r : ℕ}
    (α : Fin s → V →ₗ[F] F) (hw : ∀ x, x ≠ 0 → r ≤ {j | α j x ≠ 0}.ncard) :
    (∑ i ∈ range (finrank F V), r ⌈/⌉ (Nat.card F ^ i)) ≤ s := by
  classical
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  refine (weight_bound _ rfl α univ r ?_).trans (by simp)
  intro x hx
  rw [weight, ← Set.ncard_coe_finset]
  simpa using hw x hx

/-- The Griesmer recurrence applies to multiplication over any finite extension degree. -/
theorem rank_griesmer {K : Type*} [Field K] [Algebra F K] [Finite F] [FiniteDimensional F K]
    {l : K →ₗ[F] F} (hl : l ≠ 0) (n : ℕ) :
    (∑ i ∈ range (finrank F K), rank l (n+1) ⌈/⌉ (Nat.card F ^ i)) ≤ rank l (n+2) := by
  obtain ⟨f, hf⟩ := rank_spec l (n+2)
  exact griesmer_of_support (fun j => f j 0) fun _ ha => rank_le_support hl f hf ha

variable {K : Type*} [Field K] [Algebra F K] [Finite F] [FiniteDimensional F K]
    {l : K →ₗ[F] F}

/-- Equality in one step forces the preceding rank to fit in the base field. -/
theorem rank_le_card_of_minimal_step (hl : l ≠ 0) (hd : 2 ≤ finrank F K) (n : ℕ)
    (hs : rank l (n+2) ≤ rank l (n+1) + (finrank F K - 1)) :
    rank l (n+1) ≤ Nat.card F := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hd
  have h := (rank_griesmer hl n).trans hs
  rw [hk, sum_range_succ', sum_range_succ', pow_zero, ceilDiv_one, zero_add, pow_one] at h
  have hq : 0 < Nat.card F := Nat.lt_trans Nat.zero_lt_one Finite.one_lt_card
  have htail : k ≤ ∑ i ∈ range k, rank l (n+1) ⌈/⌉ (Nat.card F ^ (i+1+1)) := by
    have hlb : ∀ i : ℕ, 1 ≤ rank l (n+1) ⌈/⌉ (Nat.card F ^ (i+1+1)) := by
      intro i
      by_contra! hx
      have hz := (ceilDiv_le_iff_le_mul (pow_pos hq (i+1+1))).mp (Nat.le_of_lt_succ hx)
      rw [mul_zero] at hz
      exact (rank_pos hl n).not_ge hz
    simpa using Finset.sum_le_sum (s := range k) fun i _ => hlb i
  have h1 : rank l (n+1) ⌈/⌉ Nat.card F ≤ 1 := by omega
  simpa using (ceilDiv_le_iff_le_mul hq).mp h1

/-- A necessary field-size condition for attaining the iterated lower bound. -/
theorem size_constraint_of_minimal_length (hl : l ≠ 0) (hd : 2 ≤ finrank F K) (n : ℕ)
    (hs : rank l (n+2) = 1 + (n+1) * (finrank F K - 1)) :
    n * (finrank F K - 1) ≤ Nat.card F - 1 := by
  have hstep : rank l (n+2) ≤ rank l (n+1) + (finrank F K - 1) := by
    rw [hs, Nat.succ_mul, ← Nat.add_assoc]
    exact Nat.add_le_add_right (rank_lower hl n) _
  have h := (rank_lower hl n).trans (rank_le_card_of_minimal_step hl hd n hstep)
  omega

end QuadraticMultiplication
