module

public import QuadraticMultiplication.Kernel
public import QuadraticMultiplication.Patterns

/-!
# Rigidity of shortest decompositions attaining the linear lower bound

The kernel of a factor is recorded by its direction. In an expression with
as many summands as axes, a nonzero substitution can kill at most one row.
Transversals of the kernel array then give a family of vanishing evaluations.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
variable {l : K →ₗ[F] F} {t : ℕ}
variable {f : Fin t → Fin t → (K →ₗ[F] F)}

/-- Two different rows cannot be killed by the same substitution in one axis. -/
theorem row_unique_of_vanish (hl : l ≠ 0) (hd : 2 ≤ finrank F K) (ht : 2 ≤ t)
    (hf : ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    {i j k : Fin t} {x : K} (hx : x ≠ 0)
    (hj : f j i x = 0) (hk : f k i x = 0) : j = k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  let σ := Equiv.swap (0 : Fin (n + 2)) i
  let h := fun j a => f j (σ a)
  have he : ∀ v : Fin (n + 2) → K, l (∏ a, v a) = ∑ j, ∏ a, h j a (v a) := by
    intro v
    have hv := hf (v ∘ σ.symm)
    rw [Function.comp_def, σ.symm.prod_comp v] at hv
    rw [hv]
    refine Finset.sum_congr rfl fun j' _ => ?_
    symm
    exact Fintype.prod_equiv σ _ _ fun a => by simp [h]
  have hmin := (arity_le_rank hl hd n).trans (rank_le_support hl h he hx)
  let S := {j | h j 0 x ≠ 0}
  have hcard := Set.ncard_add_ncard_compl S
  rw [Nat.card_fin] at hcard
  change n + 1 ≤ S.ncard at hmin
  have hle : Sᶜ.ncard ≤ 1 := by omega
  exact (Set.ncard_le_one_iff (Set.toFinite _)).mp hle (by simp [S, h, σ, hj]) (by simp [S, h, σ, hk])

/-- Every factor in such a decomposition is nonzero. -/
theorem factor_ne_zero (hl : l ≠ 0) (hd : finrank F K = 2) (ht : 2 ≤ t)
    (hf : ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (j i : Fin t) : f j i ≠ 0 := by
  let := Fin.nontrivial_iff_two_le.mpr ht
  obtain ⟨k, hk⟩ := exists_ne j
  intro hj
  exact hk (row_unique_of_vanish hl hd.ge ht hf (kernelRep (f k i)).ne_zero
    (kernelRep_mem hd _) (by rw [hj]; rfl))

/-- A direction occurs at most once in each column. The product of the directions
on any transversal equals the kernel direction of the output form. -/
theorem kernel_pattern (hl : l ≠ 0) (hd : finrank F K = 2) (ht : 2 ≤ t)
    (hf : ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i)) :
    Pattern (kernelRay l) (fun j i => kernelRay (f j i)) := by
  constructor
  · intro i j k he
    exact row_unique_of_vanish hl hd.ge ht hf (kernelRep (f j i)).ne_zero
      (kernelRep_mem hd _) ((eval_eq_zero_iff (factor_ne_zero hl hd ht hf k i) hd _).mpr he)
  · intro σ
    let b := fun i => kernelRep (f (σ i) i)
    change (∏ i, ray F (b i)) = _
    rw [← map_prod, ← eval_eq_zero_iff hl hd]
    change l (Units.coeHom K (∏ i, b i)) = 0
    rw [map_prod, hf]
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨i, rfl⟩ := σ.surjective j
    exact Finset.prod_eq_zero (Finset.mem_univ i) (kernelRep_mem hd _)

/-- For a prescribed row there is a tuple of inputs on which it is the sole
nonzero term. Use each other row's diagonal kernel to kill that row. -/
theorem isolate_row (hl : l ≠ 0) (hd : finrank F K = 2) (ht : 2 ≤ t)
    (hf : ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (j : Fin t) : ∃ x : Fin t → K, (∏ i, f j i (x i)) ≠ 0 ∧
      ∀ k, k ≠ j → f k k (x k) = 0 := by
  obtain ⟨z, hz⟩ := LinearMap.surjective (factor_ne_zero hl hd ht hf j j) 1
  let x := fun i => if i = j then z else (kernelRep (f i i) : K)
  refine ⟨x, Finset.prod_ne_zero_iff.mpr ?_, ?_⟩
  · intro i _
    by_cases h : i = j
    · subst i
      simp [x, hz]
    · simp only [x, ite_eq_right h]
      exact fun he => h (row_unique_of_vanish hl hd.ge ht hf
        (kernelRep (f i i)).ne_zero (kernelRep_mem hd _) he)
  · intro k hk
    simp only [x, ite_eq_right hk]
    exact kernelRep_mem hd _

/-- Equal ordered kernel arrays characterize row-wise rescaling with product one. -/
theorem same_kernels_iff (hl : l ≠ 0) (hd : finrank F K = 2) (ht : 2 ≤ t)
    {f g : Fin t → Fin t → (K →ₗ[F] F)}
    (hf : ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (hg : ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, g j i (x i)) :
    (∀ j i, kernelRay (f j i) = kernelRay (g j i)) ↔
    ∀ j, ∃ u : Fin t → Fˣ, (∏ i, u i) = 1 ∧ ∀ i, g j i = (u i : F) • f j i := by
  have hprop := fun j i => kernelRay_eq_iff (factor_ne_zero hl hd ht hf j i)
    (factor_ne_zero hl hd ht hg j i) hd
  constructor
  · intro h j
    choose u hu using fun k i => (hprop k i).mp (h k i)
    refine ⟨u j, ?_, hu j⟩
    obtain ⟨x, hx, hk⟩ := isolate_row hl hd ht hf j
    have h₁ : l (∏ i, x i) = ∏ i, f j i (x i) := by
      rw [hf]
      exact Finset.sum_eq_single j
        (fun k _ hkj => Finset.prod_eq_zero (Finset.mem_univ k) (hk k hkj)) (by simp)
    have h₂ : l (∏ i, x i) = ∏ i, g j i (x i) := by
      rw [hg]
      refine Finset.sum_eq_single j (fun k _ hkj => ?_) (by simp)
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [hu, LinearMap.smul_apply, hk k hkj, smul_zero]
    rw [h₁] at h₂
    simp only [hu, LinearMap.smul_apply, smul_eq_mul, Finset.prod_mul_distrib] at h₂
    apply Units.ext
    change Units.coeHom F (∏ i, u j i) = 1
    rw [map_prod]
    exact mul_right_cancel₀ hx (h₂.symm.trans (one_mul _).symm)
  · intro h j i
    obtain ⟨u, _, hu⟩ := h j
    exact (hprop j i).mpr ⟨u i, hu i⟩

end QuadraticMultiplication
