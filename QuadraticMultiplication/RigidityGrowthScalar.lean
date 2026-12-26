module

public import QuadraticMultiplication.EndpointsDim

/-!
# Rigidity of diagonals preserving both endpoint spaces

After removing the constant component, a nonzero diagonal would give a
nonzero scalar multiple of a coordinate mask. Repeated multiplication
and subtraction preserve the two endpoint spaces at each step.
Orthogonality and the endpoint conditions then rule out the mask.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Finset Module

namespace EndpointData

variable {t N : ℕ} {K : Type*} [Field K] {z : Fin t → Fin N → K} {w : Fin N → K}

private def Keeps (P : Submodule K (Fin N → K)) (u : Fin N → K) : Prop :=
  ∀ x ∈ P, u * x ∈ P

private theorem Keeps.shift {P : Submodule K (Fin N → K)} {u : Fin N → K}
    (hu : Keeps P u) (c : K) : Keeps P (u - c • (1 : Fin N → K)) := by
  intro x hx
  rw [sub_mul, smul_mul_assoc, one_mul]
  exact P.sub_mem (hu x hx) (P.smul_mem c hx)

private theorem Keeps.peel {P : Submodule K (Fin N → K)} {u : Fin N → K}
    (hu : Keeps P u) (c : K) : Keeps P (u * u - c • u) := by
  intro x hx
  rw [sub_mul, smul_mul_assoc, mul_assoc]
  exact P.sub_mem (hu _ (hu x hx)) (P.smul_mem c (hu x hx))

/-- Kill unwanted coordinate values one at a time. If `p j ≠ p a`, the
map `x ↦ x * (x - p j)` kills the former and preserves nonvanishing at `a`. -/
private theorem mask {P Q : Submodule K (Fin N → K)} {u : Fin N → K}
    (hp : Keeps P u) (hq : Keeps Q u) (hu : u ∈ Q) {a : Fin N} (ha : u a ≠ 0)
    (S : Finset (Fin N)) :
    ∃ p, Keeps P p ∧ Keeps Q p ∧ p ∈ Q ∧ p a ≠ 0 ∧ ∀ j ∈ S, p j = 0 ∨ p j = p a := by
  induction S using Finset.induction_on with
  | empty => exact ⟨u, hp, hq, hu, ha, by simp⟩
  | @insert j S hj ih =>
    obtain ⟨p, hP, hQ, hp', hpa, hs⟩ := ih
    by_cases he : p a = p j
    · refine ⟨p, hP, hQ, hp', hpa, fun k hk => ?_⟩
      rcases mem_insert.mp hk with rfl | hk
      · exact Or.inr he.symm
      · exact hs k hk
    refine ⟨p * p - p j • p, hP.peel _, hQ.peel _,
      Q.sub_mem (hQ p hp') (Q.smul_mem _ hp'), ?_, ?_⟩
    · simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr he) hpa
    · intro k hk
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      rcases mem_insert.mp hk with rfl | hk
      · exact Or.inl (sub_self _)
      rcases hs k hk with h | h
      · simp [h]
      · exact Or.inr (by rw [h])

private theorem proper_moment (h : EndpointData z w) (I : Finset (Fin t)) (hp : I ≠ univ)
    {p : Fin N → K} (ha : Keeps (lowerSpace z I) p) (hb : Keeps (upperSpace z I) p)
    (hpp : p ∈ upperSpace z I) (J : Finset (Fin t)) (hj : J ≠ univ) :
    ∑ j, p j * w j * (∏ i ∈ J, z i) j = 0 := by
  let A := J ∩ I
  let B := J ∩ Iᶜ
  have hA : A ⊆ I := inter_subset_right
  have hB : B ⊆ Iᶜ := inter_subset_right
  have hu : J = A ∪ B := by
    ext i
    simp only [A, B, mem_union, mem_inter, mem_compl]
    tauto
  have hd : Disjoint A B := (subset_compl_iff_disjoint_left.mp hB).mono_left hA
  have hab : weightedPair w (p * ∏ i ∈ A, z i) (∏ i ∈ B, z i) = 0 := by
    by_cases he : B = Iᶜ
    · have ha' : A ⊂ I := by
        apply ssubset_iff_subset_ne.mpr
        refine ⟨hA, fun he' => hj ?_⟩
        rw [hu, he', he, union_compl]
      apply h.lower_orthogonal I (ha _ (Submodule.subset_span ⟨A, ha', rfl⟩))
      exact Submodule.subset_span ⟨B, ⟨hB, by rw [he, nonempty_iff_ne_empty]; simpa using hp⟩, rfl⟩
    · rw [weightedPair_comm]
      apply h.lower_orthogonal Iᶜ
      · exact Submodule.subset_span ⟨B, Finset.ssubset_iff_subset_ne.mpr ⟨hB, he⟩, rfl⟩
      rw [compl_compl]
      by_cases h₀ : A = ∅
      · simpa [h₀] using hpp
      exact hb _ (Submodule.subset_span ⟨A, ⟨hA, nonempty_iff_ne_empty.mpr h₀⟩, rfl⟩)
  rw [hu, prod_union hd]
  rw [weightedPair_apply] at hab
  refine Eq.trans (sum_congr rfl fun j _ => ?_) hab
  simp only [Pi.mul_apply]
  ac_rfl

private theorem impossible_mask (h : EndpointData z w) (I : Finset (Fin t)) (hp : I ≠ univ)
    {p : Fin N → K} (ha : Keeps (lowerSpace z I) p) (hb : Keeps (upperSpace z I) p)
    (hpp : p ∈ upperSpace z I) {a : Fin N} (hne : p a ≠ 0)
    (hval : ∀ j ∈ univ, p j = 0 ∨ p j = p a) : False := by
  classical
  let S := univ.filter (fun j => p j ≠ 0)
  have eval (v : Fin N → K) : ∑ j, p j * v j = p a * ∑ j ∈ S, v j := by
    unfold S
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h₀ : p j = 0
    · simp [h₀]
    · rw [ite_eq_left h₀, (hval j (mem_univ j)).resolve_left h₀]
  have hempty : ∑ j ∈ S, w j = 0 := by
    have hh := h.upper_sum I hp hpp
    have eq := eval w
    rw [show ∑ j, p j * w j = 0 by simpa only [mul_comm] using hh] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left hne
  have hz := h.separate (p * w) (by
    intro J
    by_cases he : J = univ
    · subst J
      simp only [Pi.mul_apply, mul_assoc]
      rw [eval (fun j => w j * (∏ i, z i) j), h.masks S hempty, mul_zero]
    exact h.proper_moment I hp ha hb hpp J he)
  exact mul_ne_zero hne (h.hw a) (congrFun hz a)

/-- A diagonal preserving the lower and upper spaces on a nonempty proper
set of axes must be scalar. -/
theorem diagonal_scalar (h : EndpointData z w) (I : Finset (Fin t))
    (hi : I.Nonempty) (hp : I ≠ univ) (D : Fin N → K)
    (ha : ∀ x ∈ lowerSpace z I, D * x ∈ lowerSpace z I)
    (hb : ∀ x ∈ upperSpace z I, D * x ∈ upperSpace z I) :
    ∃ c : K, D = c • (1 : Fin N → K) := by
  let c := (∑ j, w j * D j) / (∑ j, w j)
  have h₁ : (1 : Fin N → K) ∈ lowerSpace z I :=
    Submodule.subset_span ⟨∅, empty_ssubset.mpr hi, prod_empty⟩
  have hD : D ∈ lowerSpace z I := by simpa using ha 1 h₁
  have E : D - c • (1 : Fin N → K) ∈ upperSpace z I := by
    apply h.mem_upper I hp (lower_le_partial z I
      ((lowerSpace z I).sub_mem hD ((lowerSpace z I).smul_mem c h₁)))
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      mul_sub, sum_sub_distrib, ← sum_mul]
    rw [sub_eq_zero, mul_div_cancel₀ _ h.empty]
  refine ⟨c, sub_eq_zero.mp ?_⟩
  funext a
  change (D - c • (1 : Fin N → K)) a = 0
  by_contra hne
  obtain ⟨_, hA, hB, hp', hpa, hval⟩ :=
    mask (Keeps.shift ha c) (Keeps.shift hb c) E hne univ
  exact h.impossible_mask I hp hA hB hp' hpa hval

end EndpointData
end QuadraticMultiplication
