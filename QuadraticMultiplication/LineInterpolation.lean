module

public import QuadraticMultiplication.FormulaPlane
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Interpolation on a projective line

A polynomial of degree at most m represents a binary form of degree m.
At infinity we use its coefficient of degree m. This convention also
covers linear factors whose affine polynomial is constant.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication.Formula
open Module Polynomial Finset

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {s : ℕ}

/-- Evaluation in the chart with coordinates (1,−a/b), or (0,1) when b=0. -/
def chart (a b : F) (m : ℕ) : F[X] →ₗ[F] F := by
  classical
  exact if b = 0 then lcoeff F m else leval (-a / b)

/-- The degree bound on a product is the sum of the individual bounds. -/
theorem product_degree_le_sum {ι : Type*} (S : Finset ι) (P : ι → F[X]) (m : ι → ℕ)
    (h : ∀ i ∈ S, (P i).natDegree ≤ m i) :
    (∏ i ∈ S, P i).natDegree ≤ ∑ i ∈ S, m i :=
  (natDegree_prod_le S P).trans (Finset.sum_le_sum h)

/-- The bound at infinity can be prescribed separately for each factor. -/
theorem chart_prod_sum {ι : Type*} (a b : F) (S : Finset ι) (P : ι → F[X]) (m : ι → ℕ)
    (h : ∀ i ∈ S, (P i).natDegree ≤ m i) :
    chart a b (∑ i ∈ S, m i) (∏ i ∈ S, P i) = ∏ i ∈ S, chart a b (m i) (P i) := by
  classical
  by_cases hb : b = 0
  · simp only [chart, ite_eq_left hb, lcoeff_apply]
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      have hS : ∀ j ∈ S, (P j).natDegree ≤ m j := fun j hj => h j (mem_insert_of_mem hj)
      rw [sum_insert hi, prod_insert hi, prod_insert hi,
        coeff_mul_add_eq_of_natDegree_le (h i (mem_insert_self _ _))
          (product_degree_le_sum S P m hS), ih hS]
  simp only [chart, ite_eq_right hb, leval_apply, eval_prod]

/-- The product rule for the common degree bound used in reconstruction. -/
theorem chart_prod {ι : Type*} (a b : F) (S : Finset ι) (P : ι → F[X]) (m : ℕ)
    (h : ∀ i ∈ S, (P i).natDegree ≤ m) :
    chart a b (S.card * m) (∏ i ∈ S, P i) = ∏ i ∈ S, chart a b m (P i) := by
  simpa using chart_prod_sum a b S P (fun _ => m) h

theorem product_degree {ι : Type*} (S : Finset ι) (P : ι → F[X]) (m : ℕ)
    (h : ∀ i ∈ S, (P i).natDegree ≤ m) : (∏ i ∈ S, P i).natDegree ≤ S.card * m := by
  simpa using product_degree_le_sum S P (fun _ => m) h

private theorem in_degree {P : F[X]} {m : ℕ} (h : P.natDegree < m) : P ∈ degreeLT F m := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  exact fun _ hk => coeff_eq_zero_of_natDegree_lt (h.trans_le hk)

private theorem dim_lt (F : Type*) [Field F] (m : ℕ) : finrank F (degreeLT F m) = m := by
  rw [(degreeLTEquiv F m).finrank_eq, finrank_pi, Fintype.card_fin]

private theorem diagonal {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hs : finrank F V = s) (hp : 0 < s)
    (E : Fin s → V →ₗ[F] F) (P : Fin s → V)
    (h : ∀ j k, E j (P k) = 0 ↔ j ≠ k) (x : V) :
    x = ∑ j, (E j x / E j (P j)) • P j := by
  have : Nonempty (Fin s) := ⟨⟨0,hp⟩⟩
  have li : LinearIndependent F P := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have he := congrArg (E j) hg
    rw [map_sum, sum_eq_single j, map_smul, smul_eq_mul, map_zero] at he
    · exact (mul_eq_zero.mp he).resolve_right ((h j j).not.mpr (not_not.mpr rfl))
    · intro k _ hk
      rw [map_smul,(h j k).mpr hk.symm,smul_zero]
    · simp
  let B := basisOfLinearIndependentOfCardEqFinrank li ((Fintype.card_fin s).trans hs.symm)
  have hh : (∑ j, B.repr x j • P j) = x := by
    have hb : ⇑B = P := coe_basisOfLinearIndependentOfCardEqFinrank _ _
    simpa only [hb] using B.sum_repr x
  conv_lhs => rw [← hh]
  refine sum_congr rfl fun j _ => ?_
  have he := congrArg (E j) hh
  rw [map_sum, sum_eq_single j, map_smul, smul_eq_mul] at he
  · rw [← he, mul_div_cancel_right₀ _ ((h j j).not.mpr (not_not.mpr rfl))]
  · intro k _ hk
    rw [map_smul, (h j k).mpr hk.symm, smul_zero]
  · simp

/-- Projective Lagrange interpolation with s arbitrary distinct nodes
specified by their degree-one vanishing polynomials. -/
theorem interpolate (a b : Fin s → F) (L : Fin s → F[X])
    (hL : ∀ j, (L j).natDegree ≤ 1)
    (hδ : ∀ j k, chart (a j) (b j) 1 (L k) = 0 ↔ j = k) (hp : 0 < s)
    (P : F[X]) (hP : P.natDegree ≤ s - 1) :
    P = ∑ j, (chart (a j) (b j) (s-1) P /
      chart (a j) (b j) (s-1) (∏ k ∈ univ.erase j, L k)) • ∏ k ∈ univ.erase j, L k := by
  let Q (j : Fin s) : degreeLT F s := ⟨∏ k ∈ univ.erase j, L k, in_degree (by
    apply (product_degree _ L 1 fun k _ => hL k).trans_lt
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, mul_one]
    omega)⟩
  let E := fun j => (chart (a j) (b j) (s-1)).domRestrict (degreeLT F s)
  have h (j k) : E j (Q k) = 0 ↔ j ≠ k := by
    change chart (a j) (b j) (s-1) (∏ m ∈ univ.erase k, L m) = 0 ↔ _
    have e := chart_prod (a j) (b j) (univ.erase k) L 1 (fun l _ => hL l)
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,mul_one] at e
    rw [e, prod_eq_zero_iff]
    simp [hδ]
  let x : degreeLT F s := ⟨P,in_degree (by omega)⟩
  have : FiniteDimensional F (degreeLT F s) := Module.Finite.of_surjective
    (degreeLTEquiv F s).symm.toLinearMap (degreeLTEquiv F s).symm.surjective
  have e := congrArg (degreeLT F s).subtype (diagonal (dim_lt F s) hp E Q h x)
  rw [map_sum] at e
  simp only [map_smul] at e
  exact e

/-- The inverse chart of a generating ratio. -/
theorem coordinates [FiniteDimensional F K] {θ : K}
    (ht : IntermediateField.adjoin F ({θ} : Set K) = ⊤) :
    ∃ P : K →ₗ[F] F[X],
      (∀ x, (P x).natDegree ≤ finrank F K - 1 ∧ aeval θ (P x) = x) ∧
      ∀ p : F[X], p.natDegree ≤ finrank F K - 1 → P (aeval θ p) = p := by
  have hd : 0 < finrank F K := finrank_pos
  let A := (aeval θ : F[X] →ₐ[F] K).toLinearMap.domRestrict (degreeLT F (finrank F K))
  have hi : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    apply Subtype.ext
    change p.val = 0
    by_contra hne
    have h := natDegree_le_of_dvd (minpoly.dvd F θ (p := p.val) hp) hne
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite F θ), ht,
      IntermediateField.finrank_top'] at h
    exact (not_lt_of_ge h) ((natDegree_lt_iff_degree_lt hne).mpr (mem_degreeLT.mp p.property))
  let E := LinearEquiv.ofInjectiveOfFinrankEq A hi (dim_lt F _)
  refine ⟨(degreeLT F _).subtype.comp E.symm.toLinearMap, fun x => ⟨?_,E.apply_symm_apply x⟩,
    fun p hp => ?_⟩
  · let p := E.symm x
    change p.val.natDegree ≤ _
    by_cases h : p.val = 0
    · simp [h]
    have hh := (natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp p.property)
    omega
  · exact congrArg Subtype.val (E.symm_apply_apply ⟨p,in_degree (by omega)⟩)

end QuadraticMultiplication.Formula
