module

public import QuadraticMultiplication.Kernel
public import Mathlib.FieldTheory.Finite.Trace

/-!
# Linear coordinates over a quadratic extension of finite fields
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module Finset

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [Finite F]

/-- Every linear endomorphism has unique coordinates on identity and Frobenius. -/
theorem frobenius_coordinates (hd : finrank F K = 2) (f : K →ₗ[F] K) :
    ∃! p : K × K, ∀ x : K, f x = p.1 * x + p.2 * x ^ Nat.card F := by
  let := Fintype.ofFinite F
  let : Finite K := Module.finite_of_finite F
  let σ := FiniteField.frobeniusAlgHom F K
  have hσ : σ ≠ 1 := by
    intro h
    have ho : orderOf σ = 2 := (FiniteField.orderOf_frobeniusAlgHom F K).trans hd
    rw [h, orderOf_one] at ho
    omega
  let L : K × K →ₗ[K] (K →ₗ[F] K) :=
    (LinearMap.id.smulRight (LinearMap.id : K →ₗ[F] K)).coprod
      (LinearMap.id.smulRight σ.toLinearMap)
  have hL (p : K × K) (x : K) : L p x = p.1 * x + p.2 * σ x := rfl
  have hi : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun ⟨a,b⟩ hab => ?_
    have h (x : K) : a * x + b * σ x = 0 := (hL _ _).symm.trans (DFunLike.congr_fun hab x)
    have h1 : a = -b := eq_neg_of_add_eq_zero_left (by simpa using h 1)
    have hb : b = 0 := by
      by_contra hn
      apply hσ
      ext x
      have he := h x
      rw [h1, neg_mul, neg_add_eq_zero] at he
      exact mul_left_cancel₀ hn he.symm
    simp [h1, hb]
  have hd' : finrank K (K × K) = finrank K (K →ₗ[F] K) := by
    rw [finrank_prod, finrank_linearMap, finrank_self, hd]
  obtain ⟨p, hp⟩ := (LinearEquiv.ofInjectiveOfFinrankEq L hi hd').surjective f
  change L p = f at hp
  have he (a : K × K) : (∀ x, f x = a.1 * x + a.2 * x ^ Nat.card F) ↔ L a = f := by
    rw [Nat.card_eq_fintype_card]
    exact ⟨fun h => LinearMap.ext fun x => (h x).symm, fun h x => (DFunLike.congr_fun h x).symm⟩
  exact ⟨p, (he p).mpr hp, fun a ha => hi (((he a).mp ha).trans hp.symm)⟩

/-- A nonzero form has two nonzero Frobenius coefficients. -/
theorem form_coordinates (hd : finrank F K = 2) {l : K →ₗ[F] F} (hl : l ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ ∀ x : K,
      algebraMap F K (l x) = a * x + a ^ Nat.card F * x ^ Nat.card F := by
  let : Finite K := Module.finite_of_finite F
  obtain ⟨a, ⟨ha, he⟩, _⟩ := existsUnique_multiplier (Algebra.trace_ne_zero F K) hl
  refine ⟨a, ha, fun x => ?_⟩
  rw [← he]
  change algebraMap F K (Algebra.trace F K (a * x)) = _
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hd, Finset.sum_range_succ,
    Finset.sum_range_succ]
  simp [mul_pow]

omit [Finite F] in
/-- Among nonzero forms, equal ratios of coefficients detect equal kernel directions. -/
theorem ratio_eq_iff (hd : finrank F K = 2) {l m : K →ₗ[F] F} (hm : m ≠ 0)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (ea : ∀ x, algebraMap F K (l x) = a * x + a ^ Nat.card F * x ^ Nat.card F)
    (eb : ∀ x, algebraMap F K (m x) = b * x + b ^ Nat.card F * x ^ Nat.card F) :
    a ^ Nat.card F / a = b ^ Nat.card F / b ↔ kernelRay l = kernelRay m := by
  let x := kernelRep l
  have xa : a ^ Nat.card F / a * (x : K) ^ Nat.card F = -(x : K) := by
    have h := ea x
    rw [kernelRep_mem hd l, map_zero] at h
    apply mul_left_cancel₀ ha
    rw [← mul_assoc, mul_div_cancel₀ _ ha, mul_neg]
    exact eq_neg_of_add_eq_zero_right h.symm
  rw [show kernelRay l = kernelRay m ↔ m x = 0 from (eval_eq_zero_iff hm hd x).symm]
  rw [← (algebraMap F K).injective.eq_iff, map_zero, eb]
  have hx := pow_ne_zero (Nat.card F) x.ne_zero
  rw [← mul_left_inj' hx, xa]
  constructor
  · intro h
    rw [← neg_eq_iff_add_eq_zero]
    rw [← mul_neg, h, ← mul_assoc, mul_div_cancel₀ _ hb]
  · intro h
    apply mul_left_cancel₀ hb
    rw [← mul_assoc, mul_div_cancel₀ _ hb, mul_neg]
    exact (eq_neg_of_add_eq_zero_right h).symm

end QuadraticMultiplication
