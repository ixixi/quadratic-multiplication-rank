module

public import QuadraticMultiplication.Frobenius

/-!
# Kernel directions and the norm-one subgroup

The factor of minus one in a kernel label is part of the coordinate.
We identify the two sets without asserting that the identification
respects multiplication.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [Finite F]

theorem norm_one_iff (hd : finrank F K = 2) (x : K) :
    Algebra.norm F x = 1 ↔ x * x ^ Nat.card F = 1 := by
  let : Finite K := Module.finite_of_finite F
  rw [← (algebraMap F K).injective.eq_iff, map_one,
    FiniteField.algebraMap_norm_eq_prod_pow, hd, Finset.prod_range_succ,
    Finset.prod_range_succ]
  simp

/-- Kernel coordinates biject the projective line with the norm-one subgroup. -/
theorem kernel_label_equiv (hd : finrank F K = 2) :
    Nat.card (Units.map (Algebra.norm F (S := K))).ker = Nat.card F + 1 ∧
      ∃ e : Ray F K ≃ (Units.map (Algebra.norm F (S := K))).ker,
        ∀ x : Kˣ, ((e (ray F x)).val : K) = -(x : K) / (x : K) ^ Nat.card F := by
  classical
  let : Finite K := Module.finite_of_finite F
  let U := (Units.map (Algebra.norm F (S := K))).ker
  have hcard : Nat.card U = Nat.card F + 1 := by
    have h := Subgroup.card_ker_mul_card_of_surjective
      (FiniteField.unitsMap_norm_surjective F K)
    rw [Nat.card_units, Nat.card_units, Module.natCard_eq_pow_finrank (K := F) (V := K), hd] at h
    apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (Finite.one_lt_card (α := F)))
    rw [h, sq, mul_comm (Nat.card F + 1), Nat.sub_mul, one_mul, mul_add, mul_one,
      ← Nat.sub_sub, Nat.add_sub_cancel]
  refine ⟨hcard, ?_⟩
  let := Fintype.ofFinite F
  let σ := FiniteField.frobeniusAlgHom F K
  have hs (x : K) : σ x = x ^ Nat.card F := by rw [Nat.card_eq_fintype_card]; rfl
  have hsq (x : K) : σ (σ x) = x := by
    let := Fintype.ofFinite K
    rw [hs, hs, ← pow_mul, ← sq, ← hd, ← Module.natCard_eq_pow_finrank,
      Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  have hu (z : Kˣ) : z ∈ U ↔ (z : K) * σ z = 1 := by
    rw [hs, ← norm_one_iff hd]
    exact Units.ext_iff
  let Z (x : Kˣ) : U := ⟨-x / x ^ Nat.card F, by
    rw [hu, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_neg, ← hs,
      map_div₀, map_neg, hsq, div_mul_div_comm, neg_mul_neg, mul_comm]
    exact div_self (mul_ne_zero ((map_ne_zero σ).mpr x.ne_zero) x.ne_zero)⟩
  obtain ⟨rep,hr⟩ := (ray_surjective F K).hasRightInverse
  let g (u : Ray F K) : U := Z (rep u)
  have hg (x : Kˣ) : ((g (ray F x)).val : K) = -(x : K) / σ x := by
    let y := rep (ray F x)
    obtain ⟨a, ha⟩ := (ray_eq_iff F x y).mp (hr (ray F x)).symm
    have hn : a ≠ 0 := by
      rintro rfl
      exact y.ne_zero (by simpa using ha.symm)
    change ((-y / y ^ Nat.card F : Kˣ) : K) = _
    rw [Units.val_div_eq_div_val, Units.val_neg, Units.val_pow_eq_pow_val, ← hs, ← ha,
      Algebra.smul_def, map_mul, σ.commutes, ← mul_neg,
      mul_div_mul_left _ _ ((map_ne_zero (algebraMap F K)).mpr hn)]
  have hsur : Function.Surjective g := by
    intro z
    let b : K := z.val
    have hz : b * σ b = 1 := (hu z.val).mp z.property
    have hy : ∃ y : K, y - b * σ y ≠ 0 := by
      by_contra! h
      obtain ⟨w, _, hw⟩ := frobenius_coordinates hd (LinearMap.id : K →ₗ[F] K)
      have h1 : (1, 0) = w := hw _ (by intro x; simp)
      have h2 : (0, b) = w := hw _ (by
        intro x
        simpa [hs] using sub_eq_zero.mp (h x))
      exact zero_ne_one (α := K) (congrArg Prod.fst (h2.trans h1.symm))
    obtain ⟨y, hy⟩ := hy
    let x := Units.mk0 (y - b * σ y) hy
    refine ⟨ray F x, Subtype.ext (Units.ext ?_)⟩
    rw [hg, div_eq_iff ((map_ne_zero σ).mpr x.ne_zero)]
    change -(y - b * σ y) = b * σ (y - b * σ y)
    rw [map_sub, map_mul, hsq, mul_sub, ← mul_assoc, hz, one_mul, neg_sub]
  let := Fintype.ofFinite (Ray F K)
  let := Fintype.ofFinite U
  have hb := (Fintype.bijective_iff_surjective_and_card g).mpr
    ⟨hsur, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_ray hd, hcard]⟩
  exact ⟨Equiv.ofBijective g hb, fun x => by rw [← hs]; exact hg x⟩

end QuadraticMultiplication
