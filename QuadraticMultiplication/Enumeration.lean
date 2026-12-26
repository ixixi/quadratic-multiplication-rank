module

public import QuadraticMultiplication.Counts
public import QuadraticMultiplication.Classification

/-!
# Counting shortest decompositions by their kernel directions

For the scalar form on `t` variables, consider decompositions of length `t`.
We identify orderings and rescalings with product one within a summand,
but the variables themselves remain labelled.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Ordered decompositions of a `t`-variable form into exactly `t` products. -/
def SquareDecomposition (l : K →ₗ[F] F) (t : ℕ) :=
  { f : Fin t → Fin t → (K →ₗ[F] F) //
    ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i) }

/-- Reorder the summands and rescale each factor, preserving the product of each row. -/
def decompositionSetoid (l : K →ₗ[F] F) (t : ℕ) : Setoid (SquareDecomposition l t) where
  r f g := ∃ σ : Equiv.Perm (Fin t), ∀ j, ∃ u : Fin t → Fˣ,
    (∏ i, u i) = 1 ∧ ∀ i, g.val j i = (u i : F) • f.val (σ j) i
  iseqv := by
    constructor
    · exact fun _ => ⟨Equiv.refl _, fun _ => ⟨fun _ => 1, by simp, fun _ => by simp⟩⟩
    · rintro f g ⟨σ, h⟩
      refine ⟨σ.symm, fun j => ?_⟩
      obtain ⟨u, hu, he⟩ := h (σ.symm j)
      refine ⟨fun i => (u i)⁻¹, by rw [Finset.prod_inv_distrib, hu, inv_one], fun i => ?_⟩
      rw [he, σ.apply_symm_apply, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    · rintro f g p ⟨σ, h⟩ ⟨τ, k⟩
      refine ⟨τ.trans σ, fun j => ?_⟩
      obtain ⟨u, hu, he⟩ := h (τ j)
      obtain ⟨v, hv, hf⟩ := k j
      refine ⟨fun i => v i * u i, ?_, fun i => ?_⟩
      · rw [Finset.prod_mul_distrib, hu, hv, one_mul]
      · rw [hf, he, smul_smul, Units.val_mul, Equiv.trans_apply]

/-- The one-axis case has just one summand, namely the given functional. -/
theorem card_decompositions_one (l : K →ₗ[F] F) :
    Nat.card (Quotient (decompositionSetoid l 1)) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  have he (f : SquareDecomposition l 1) : f.val 0 0 = l := by
    ext x
    simpa only [Fin.prod_univ_one, Fin.sum_univ_one] using (f.property (fun _ => x)).symm
  constructor
  · constructor
    intro f g
    induction f, g using Quotient.inductionOn₂ with
    | _ a b =>
      have hab : a = b := by
        apply Subtype.ext
        funext j i
        rw [Subsingleton.elim j 0, Subsingleton.elim i 0, he, he]
      rw [hab]
  · exact ⟨Quotient.mk _ ⟨fun _ _ => l, fun _ => by simp⟩⟩

variable [FiniteDimensional F K] {l : K →ₗ[F] F} {t : ℕ}

/-- The kernel array remembers exactly the information left after the allowed identifications. -/
def kernelOrbitEquiv (hl : l ≠ 0) (hd : finrank F K = 2) (n : ℕ) :
    Quotient (decompositionSetoid l (n+2)) ≃ Quotient (Pattern.rowSetoid (kernelRay l) n) := by
  have ht : 2 ≤ n + 2 := Nat.le_add_left _ _
  let κ : SquareDecomposition l (n+2) →
      {M : Fin (n+2) → Fin (n+2) → Ray F K // Pattern (kernelRay l) M} := fun f =>
    ⟨fun j i => kernelRay (f.val j i), kernel_pattern hl hd ht f.property⟩
  let π := fun f => Quotient.mk (Pattern.rowSetoid (kernelRay l) n) (κ f)
  have hker : decompositionSetoid l (n+2) = Setoid.ker π := by
    ext f g
    change (∃ σ : Equiv.Perm (Fin (n+2)), ∀ j, ∃ u : Fin (n+2) → Fˣ,
      (∏ i, u i) = 1 ∧ ∀ i, g.val j i = (u i : F) • f.val (σ j) i) ↔
      Quotient.mk (Pattern.rowSetoid (kernelRay l) n) (κ f) =
        Quotient.mk (Pattern.rowSetoid (kernelRay l) n) (κ g)
    rw [Quotient.eq]
    apply exists_congr
    intro σ
    have hf (x : Fin (n+2) → K) :
        l (∏ i, x i) = ∑ j, ∏ i, f.val (σ j) i (x i) := by
      rw [f.property]
      exact (Equiv.sum_comp σ (fun j => ∏ i, f.val j i (x i))).symm
    exact (same_kernels_iff hl hd ht (f := fun j => f.val (σ j)) (g := g.val) hf g.property).symm
  rw [hker]
  apply Setoid.quotientKerEquivOfSurjective π
  intro q
  induction q using Quotient.inductionOn with
  | _ M =>
    obtain ⟨f, hf, he⟩ := (classify hl hd ht M.val).mp M.property
    have hM : κ ⟨f, hf⟩ = M := Subtype.ext (funext fun j => funext fun i => he j i)
    exact ⟨⟨f, hf⟩, congrArg (Quotient.mk _) hM⟩

/-- The first column gives an unordered subset. All but one of the remaining
translations can be chosen freely. This parameterization holds over any field. -/
def decompositionEquiv (hl : l ≠ 0) (hd : finrank F K = 2) (n : ℕ) :
    Quotient (decompositionSetoid l (n+2)) ≃
      Set.powersetCard (Ray F K) (n+2) × (Fin n → Ray F K) :=
  (kernelOrbitEquiv hl hd n).trans (Pattern.orbitEquiv (kernelRay l) n)

/-- The orbit space is finite over a finite base field. -/
theorem finite_decompositions [Finite F] (hl : l ≠ 0) (hd : finrank F K = 2) (ht : 2 ≤ t) :
    Finite (Quotient (decompositionSetoid l t)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  let : Finite K := Module.finite_of_finite F
  exact Finite.of_equiv _ (decompositionEquiv hl hd n).symm

/-- Count all length-`t` decompositions up to row permutation and internal rescaling.
The count is zero when the arity exceeds the interpolation threshold. -/
theorem card_decompositions [Finite F] (hl : l ≠ 0) (hd : finrank F K = 2) (ht : 2 ≤ t) :
    Nat.card (Quotient (decompositionSetoid l t)) =
      (Nat.card F + 1).choose t * (Nat.card F + 1) ^ (t-2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Nat.card_congr (kernelOrbitEquiv hl hd n), Pattern.card_orbits,
    card_ray hd, Nat.add_sub_cancel]

end QuadraticMultiplication
