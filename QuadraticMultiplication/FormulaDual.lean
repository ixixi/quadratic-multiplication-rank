module

public import QuadraticMultiplication.FormulaClasses
public import QuadraticMultiplication.Enumeration

/-!
# The same equivalence before and after pairing the output

For arbitrary numbers of inputs and terms, dualization carries
compensating output scalings to the product-one scalar convention.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module Finset

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {l : K →ₗ[F] F}

/-- Ordered scalar decompositions with an arbitrary number of terms. -/
def ScalarFormula (l : K →ₗ[F] F) (t s : ℕ) :=
  { f : Fin s → Fin t → (K →ₗ[F] F) //
    ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i) }

/-- Reorder the summands and rescale each factor, preserving the product of each row. -/
def scalarClasses (l : K →ₗ[F] F) (t s : ℕ) : Setoid (ScalarFormula l t s) where
  r f g := ∃ σ : Equiv.Perm (Fin s), ∀ j, ∃ u : Fin t → Fˣ,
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

theorem scalarClasses_square (l : K →ₗ[F] F) (t : ℕ) :
    scalarClasses l t t = decompositionSetoid l t := rfl

namespace Formula

variable {n s : ℕ} [FiniteDimensional F K] (hl : l ≠ 0)

/-- Pair each output vector with a new variable in position zero. -/
def dual (n s : ℕ) : Formula F K n s ≃ ScalarFormula l (n+1) s := by
  have pair_sum (v : Fin s → K) (c : Fin s → F) (y : K) :
      pair l (∑ j, c j • v j) y = ∑ j, pair l (v j) y * c j := by
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  let toS (D : Formula F K n s) : ScalarFormula l (n+1) s :=
    ⟨fun j ↦ Fin.cons (pair l (D.out j)) (D.form j), by
      intro x
      rw [Fin.prod_univ_succ, mul_comm, D.eval, ← pair_apply, pair_sum]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]⟩
  let fromS (f : ScalarFormula l (n+1) s) : Formula F K n s :=
    ⟨fun j ↦ (pairEquiv hl).symm (f.val j 0), fun j i ↦ f.val j i.succ, by
      intro x
      apply pair_injective hl
      refine LinearMap.ext fun y ↦ ?_
      have hv (j : Fin s) : pair l ((pairEquiv hl).symm (f.val j 0)) = f.val j 0 :=
        (pairEquiv hl).apply_symm_apply _
      rw [pair_sum, pair_apply, mul_comm _ y]
      simp only [hv]
      simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] using f.property (Fin.cons y x)⟩
  refine ⟨toS,fromS,?_,?_⟩
  · intro D
    have he (x : K) : (pairEquiv hl).symm (pair l x) = x := (pairEquiv hl).symm_apply_apply x
    simp only [fromS,toS,Fin.cons_zero,Fin.cons_succ,he]
  · intro f
    apply Subtype.ext
    funext j i
    cases i using Fin.cases with
    | zero => exact (pairEquiv hl).apply_symm_apply _
    | succ i => rfl

/-- Equivalence of the two quotient conventions, without minimality. -/
def dualClasses (n s : ℕ) : Quotient (classes F K n s) ≃
    Quotient (scalarClasses l (n+1) s) := by
  refine Quotient.congr (dual hl n s) ?_
  intro D E
  change D.Equivalent E ↔ ∃ σ : Equiv.Perm (Fin s), ∀ j, ∃ u : Fin (n+1) → Fˣ,
    (∏ i, u i) = 1 ∧ ∀ i, Fin.cons (α := fun _ => K →ₗ[F] F) (pair l (E.out j)) (E.form j) i =
      (u i : F) • Fin.cons (α := fun _ => K →ₗ[F] F) (pair l (D.out (σ j))) (D.form (σ j)) i
  constructor
  · rintro ⟨σ,h⟩
    refine ⟨σ,fun j => ?_⟩
    obtain ⟨c,hc,hv⟩ := h j
    refine ⟨Fin.cons (∏ i, c i)⁻¹ c, ?_, ?_⟩
    · simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,inv_mul_cancel]
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero,Fin.cons_zero,Fin.cons_zero,← hv,← Units.coe_prod,map_smul,
          smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]
      | succ i => exact hc i
  · rintro ⟨σ,h⟩
    refine ⟨σ,fun j => ?_⟩
    obtain ⟨u,hp,he⟩ := h j
    refine ⟨fun i => u i.succ,fun i => he i.succ,?_⟩
    apply pair_injective hl
    have ho : pair l (E.out j) = (u 0 : F) • pair l (D.out (σ j)) := he 0
    rw [Fin.prod_univ_succ,mul_comm] at hp
    rw [map_smul,ho,smul_smul,← Units.coe_prod,← Units.val_mul,hp,Units.val_one,one_smul]

/-- The generating-line classification also counts labelled scalar decompositions. -/
def dualClassification (hs : s = 1 + (n + 1) * (finrank F K - 1))
    (hn : 2 ≤ n+1) (hd : 2 ≤ finrank F K) :
    Quotient (scalarClasses l (n+2) s) ≃ Parameters F K n s :=
  (dualClasses hl (n+1) s).symm.trans (classification hs hn hd)

end Formula
end QuadraticMultiplication
