module

public import QuadraticMultiplication.KernelInterpolation
public import QuadraticMultiplication.Rigidity

/-!
# Realizing a kernel array

Choose unit representatives for the distinct directions on the first axis
and for the axis multipliers. After a change of variables use the same
interpolation formula on every axis. The ordered kernel array determines
the summands up to rescaling by the theorem `same_kernels_iff`.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
variable {l : K →ₗ[F] F} {t : ℕ}

/-- Change the variables independently to realize translated kernel directions. -/
theorem realize_directions (hl : l ≠ 0) (hd : finrank F K = 2) (ht : 1 ≤ t)
    (b a : Fin t → Kˣ)
    (hb : Function.Injective fun j => ray F (b j))
    (hc : (∏ i, ray F (b i) * ray F (a i)) = kernelRay l) :
    ∃ f : Fin t → Fin t → (K →ₗ[F] F),
      (∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i)) ∧
      ∀ j i, kernelRay (f j i) = ray F (b j) * ray F (a i) := by
  let A : Kˣ := ∏ i, a i
  let μ := pair l A
  have hμ : μ ≠ 0 := pair_ne_zero hl A.ne_zero
  have hc' : (∏ j, ray F (b j)) = kernelRay μ := by
    rw [← map_prod, ← eval_eq_zero_iff hμ hd]
    rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod, ← map_mul, mul_comm (∏ x, b x),
      ← eval_eq_zero_iff hl hd] at hc
    exact hc
  let k : Fin t := ⟨0, ht⟩
  let d (j i : Fin t) := if k = i then nodeWeight μ b j else 1
  let f (j i : Fin t) := d j i •
    (nodeForm μ b j).comp (LinearMap.mul F K ((a i : K)⁻¹))
  have hd' (j : Fin t) : (∏ i, d j i) = nodeWeight μ b j := by
    simp [d]
  refine ⟨f, ?_, ?_⟩
  · intro x
    let y (i : Fin t) := (a i : K)⁻¹ * x i
    have he : μ (∏ i, y i) = l (∏ i, x i) := by
      change l (Units.coeHom K (∏ i, a i) * ∏ i, y i) = _
      rw [map_prod, ← Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_congr rfl fun i _ => mul_inv_cancel_left₀ (a i).ne_zero _
    rw [← he, kernel_interpolation hμ hd ht hb hc' y]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [f, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mul_apply',
      smul_eq_mul, Finset.prod_mul_distrib, hd']
    rfl
  · intro j i
    have hn : d j i ≠ 0 := Finset.prod_ne_zero_iff.mp
      (by rw [hd']; exact nodeWeight_ne_zero hμ hd hb hc' j) _ (Finset.mem_univ i)
    have hf : f j i ≠ 0 := by
      intro h
      apply nodeForm_ne_zero hμ b j
      ext z
      have he := DFunLike.congr_fun h ((a i : K) * z)
      simp only [f, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mul_apply',
        inv_mul_cancel_left₀ (a i).ne_zero, smul_eq_mul, LinearMap.zero_apply] at he
      exact (mul_eq_zero.mp he).resolve_left hn
    rw [← map_mul, mul_comm (b j), eq_comm, ← eval_eq_zero_iff hf hd, Units.val_mul]
    simp only [f, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mul_apply',
      inv_mul_cancel_left₀ (a i).ne_zero]
    rw [(eval_eq_zero_iff (nodeForm_ne_zero hμ b j) hd _).mpr (nodeForm_ray hμ hd hc' j).symm,
      smul_zero]

/-- The transversal product and distinctness conditions are necessary and
sufficient for realization by a decomposition with t terms on t axes. -/
theorem classify (hl : l ≠ 0) (hd : finrank F K = 2) (ht : 2 ≤ t)
    (M : Fin t → Fin t → Ray F K) :
    Pattern (kernelRay l) M ↔ ∃ f : Fin t → Fin t → (K →ₗ[F] F),
      (∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i)) ∧
      ∀ j i, kernelRay (f j i) = M j i := by
  constructor
  · intro h
    let k : Fin t := ⟨0, by omega⟩
    obtain ⟨g, _, hg⟩ := h.split k
    choose b hb using fun j => ray_surjective F K (M j k)
    choose a ha using fun i => ray_surjective F K (g i)
    have hm (j i) : M j i = ray F (b j) * ray F (a i) := by rw [hb, ha, ← hg]
    have hi : Function.Injective (fun j => ray F (b j)) := by
      intro j j' e
      exact h.1 k ((hb j).symm.trans (e.trans (hb j')))
    have hc : (∏ i, ray F (b i) * ray F (a i)) = kernelRay l := by
      simpa only [← hm, Equiv.refl_apply] using h.2 (Equiv.refl _)
    obtain ⟨f, hf, hM⟩ := realize_directions hl hd (by omega) b a hi hc
    exact ⟨f, hf, fun j i => (hM j i).trans (hm j i).symm⟩
  · rintro ⟨f, hf, hm⟩
    have h := kernel_pattern hl hd ht hf
    simpa only [hm] using h

end QuadraticMultiplication
