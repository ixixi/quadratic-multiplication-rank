module

public import QuadraticMultiplication.Threshold
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# The multiplicative group of directions

An element of a quadratic extension, up to multiplication by a nonzero scalar,
specifies a line over the base field. A nonzero linear form has a unique such
direction in its kernel.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module

/-- The group of nonzero elements modulo base-field scalars. -/
abbrev Ray (F K : Type*) [Field F] [Field K] [Algebra F K] :=
  Kˣ ⧸ (Units.map (algebraMap F K).toMonoidHom).range

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Project a nonzero vector to its direction. -/
abbrev ray (F : Type*) [Field F] [Algebra F K] : Kˣ →* Ray F K :=
  QuotientGroup.mk' _

theorem ray_surjective (F K : Type*) [Field F] [Field K] [Algebra F K] :
    Function.Surjective (ray F (K := K)) :=
  QuotientGroup.mk'_surjective _

theorem ray_eq_iff (F : Type*) [Field F] [Algebra F K] (x y : Kˣ) :
    ray F x = ray F y ↔ ∃ c : F, c • (x : K) = (y : K) := by
  rw [show ray F x = ray F y ↔ _ from QuotientGroup.eq]
  constructor
  · rintro ⟨c, hc⟩
    have h := congrArg (fun a : Kˣ => (a : K)) hc
    refine ⟨c, ?_⟩
    rw [Algebra.smul_def]
    change algebraMap F K c = ((x⁻¹ * y : Kˣ) : K) at h
    rw [h, mul_comm, ← Units.val_mul, mul_inv_cancel_left]
  · rintro ⟨c, hc⟩
    have h0 : c ≠ 0 := by
      rintro rfl
      exact y.ne_zero (by simpa using hc.symm)
    refine ⟨Units.mk0 c h0, ?_⟩
    apply (mul_left_cancel (a := x))
    rw [mul_inv_cancel_left]
    apply Units.ext
    rw [Units.val_mul, mul_comm]
    rw [Algebra.smul_def] at hc
    exact hc

/-- Choose a representative of the kernel direction. The fallback value
is immaterial in degree two, where every form vanishes somewhere off zero. -/
def kernelRep (l : K →ₗ[F] F) : Kˣ := by
  classical
  exact if h : ∃ x : Kˣ, l x = 0 then h.choose else 1

/-- The direction annihilated by a nonzero form in degree two. -/
def kernelRay (l : K →ₗ[F] F) : Ray F K := ray F (kernelRep l)

variable [FiniteDimensional F K]
variable {l m : K →ₗ[F] F}

theorem card_ray [Finite F] (hd : finrank F K = 2) :
    Nat.card (Ray F K) = Nat.card F + 1 := by
  have hi := Units.map_injective (f := (algebraMap F K).toMonoidHom)
    (algebraMap F K).injective
  have he := Nat.card_congr (MonoidHom.ofInjective hi).toEquiv
  have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Units.map (algebraMap F K).toMonoidHom).range
  rw [← he, Nat.card_units, Nat.card_units, Module.natCard_eq_pow_finrank (K := F), hd] at hc
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (Finite.one_lt_card (α := F)))
  rw [← hc, sq, mul_comm (Nat.card F + 1), Nat.sub_mul, one_mul, mul_add, mul_one,
    ← Nat.sub_sub, Nat.add_sub_cancel]

theorem kernelRep_mem (hd : finrank F K = 2) (l : K →ₗ[F] F) :
    l (kernelRep l) = 0 := by
  have hker : LinearMap.ker l ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [finrank_self, hd]; decide)
  obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have h : ∃ u : Kˣ, l u = 0 := ⟨Units.mk0 x hx', LinearMap.mem_ker.mp hx⟩
  rw [kernelRep, dite_eq_left h]
  exact h.choose_spec

theorem eval_eq_zero_iff (hl : l ≠ 0) (hd : finrank F K = 2) (x : Kˣ) :
    l x = 0 ↔ ray F x = kernelRay l := by
  let y := kernelRep l
  have hy : l y = 0 := kernelRep_mem hd l
  rw [kernelRay, eq_comm (a := ray F x), ray_eq_iff]
  constructor
  · intro hx
    have hdim : finrank F (LinearMap.ker l) = 1 := by
      have h := Module.Dual.finrank_ker_add_one_of_ne_zero hl
      omega
    let y' : LinearMap.ker l := ⟨y, LinearMap.mem_ker.mpr hy⟩
    have hy' : y' ≠ 0 := fun h => y.ne_zero (congrArg Subtype.val h)
    obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hdim hy'
      (⟨x, LinearMap.mem_ker.mpr hx⟩ : LinearMap.ker l)
    exact ⟨a, congrArg Subtype.val ha⟩
  · rintro ⟨a, ha⟩
    rw [← ha, map_smul, kernelRep_mem hd l, smul_zero]

theorem linear_eq_of_two_rays (hd : finrank F K = 2)
    {x y : Kˣ} (hxy : ray F x ≠ ray F y) (hx : l x = m x) (hy : l y = m y) :
    l = m := by
  by_contra h
  have hne := sub_ne_zero.mpr h
  exact hxy (((eval_eq_zero_iff hne hd x).mp (sub_eq_zero.mpr hx)).trans
    ((eval_eq_zero_iff hne hd y).mp (sub_eq_zero.mpr hy)).symm)

theorem kernelRay_eq_iff (hl : l ≠ 0) (hm : m ≠ 0) (hd : finrank F K = 2) :
    kernelRay l = kernelRay m ↔ ∃ a : Fˣ, m = (a : F) • l := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := LinearMap.surjective hl 1
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    let u := Units.mk0 x hx0
    have hu : ray F u ≠ kernelRay l := fun e =>
      one_ne_zero (hx.symm.trans ((eval_eq_zero_iff hl hd u).mpr e))
    have hm0 : m x ≠ 0 := fun e => hu (((eval_eq_zero_iff hm hd u).mp e).trans h.symm)
    refine ⟨Units.mk0 (m x) hm0, linear_eq_of_two_rays hd (x := u) (y := kernelRep l) hu ?_ ?_⟩
    · change m x = m x • l x
      rw [hx, smul_eq_mul, mul_one]
    · rw [LinearMap.smul_apply, kernelRep_mem hd l, smul_zero]
      exact (eval_eq_zero_iff hm hd _).mpr h
  · rintro ⟨a, ha⟩
    change ray F (kernelRep l) = _
    apply (eval_eq_zero_iff hm hd _).mp
    rw [ha, LinearMap.smul_apply, kernelRep_mem hd l, smul_zero]

end QuadraticMultiplication
