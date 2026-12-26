module

public import QuadraticMultiplication.Kernel
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Simultaneous substitutions

A label on a row is a choice of direction annihilating its factor. If a
partial assignment eliminates too many rows, eliminate the others one by
one on unused axes. A final free axis then contradicts nondegeneracy.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Finset Module

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable {l : K →ₗ[F] F} {t s : ℕ}

/-- Fix nonzero inputs on all axes except one. The final input can be chosen
to give any prescribed product. -/
private theorem free_input (y : Fin t → K) (hy : ∀ i, y i ≠ 0) (a : Fin t) (w : K) :
    ∃ x : Fin t → K, (∏ i, x i) = w ∧ ∀ i, i ≠ a → x i = y i := by
  let p := ∏ i ∈ univ.erase a, y i
  have hp : p ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ hy i
  let x := fun i => if i = a then w / p else y i
  have hx : ∀ i, i ≠ a → x i = y i := fun i hi => ite_eq_right hi
  refine ⟨x, ?_, hx⟩
  rw [← mul_prod_erase univ x (mem_univ a)]
  have : (∏ i ∈ univ.erase a, x i) = p :=
    prod_congr rfl (fun i hi => hx i (mem_erase.mp hi).1)
  rw [this]
  simpa [x] using div_mul_cancel₀ w hp

/-- Choosing one kernel direction on each of fewer than t axes eliminates
at most s - t more rows than the number of axes fixed. The label of a zero
factor can be chosen arbitrarily. -/
theorem cover_bound [FiniteDimensional F K] (hl : l ≠ 0) (hd : finrank F K = 2)
    (f : Fin s → Fin t → K →ₗ[F] F)
    (hf : ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (A : Finset (Fin t)) (hA : #A < t) (c : Fin t → Ray F K)
    (R : Finset (Fin s)) (hR : ∀ j ∈ R, ∃ i ∈ A, kernelRay (f j i) = c i) :
    #R + t ≤ s + #A := by
  classical
  choose v hv using ray_surjective F K
  let g := fun i j => kernelRay (f j i)
  by_contra! hlt
  have hn : Fintype.card ↥(Rᶜ : Finset (Fin s)) < Fintype.card ↥(Aᶜ : Finset (Fin t)) := by
    simp only [Fintype.card_coe, card_compl, Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hn.le
  have he : ¬ Function.Surjective e := fun hs =>
    hn.not_ge (Fintype.card_le_of_surjective _ hs)
  unfold Function.Surjective at he
  push Not at he
  obtain ⟨a, ha⟩ := he
  let u := fun j : ↥(Rᶜ : Finset (Fin s)) => (e j).val
  have hu : Function.Injective u := Subtype.val_injective.comp e.injective
  let d := Function.extend u (fun j => g (u j) j.val) c
  have hdA (i : Fin t) (hi : i ∈ A) : d i = c i := by
    have : ¬ ∃ j, u j = i := by
      rintro ⟨j, rfl⟩
      exact (mem_compl.mp (e j).property) hi
    exact Function.extend_apply' _ _ _ this
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.mp hl
  obtain ⟨x, hx, hy⟩ := free_input (fun i => (v (d i) : K)) (fun i => (v _).ne_zero) a.val w
  apply hw
  change l w = 0
  rw [← hx, hf]
  apply sum_eq_zero
  intro j _
  have hkill : ∃ i, i ≠ a.val ∧ g i j = d i := by
    by_cases hj : j ∈ R
    · obtain ⟨i, hi, hi'⟩ := hR j hj
      exact ⟨i, fun h => (mem_compl.mp a.property) (h ▸ hi), hi'.trans (hdA i hi).symm⟩
    · let r : ↥(Rᶜ : Finset (Fin s)) := ⟨j, mem_compl.mpr hj⟩
      exact ⟨u r, fun hh => ha r (Subtype.ext hh), (hu.extend_apply (fun j => g (u j) j.val) c r).symm⟩
  obtain ⟨i, hi, hi'⟩ := hkill
  apply prod_eq_zero (mem_univ i)
  rw [hy i hi, ← hi']
  by_cases hz : f j i = 0
  · rw [hz]
    rfl
  · exact (eval_eq_zero_iff hz hd _).mpr (hv _)

end QuadraticMultiplication
