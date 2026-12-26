module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Multiplicative arrays with constant permutation product

Each row indexes a summand and each column indexes an axis. Comparing two
permutation products that differ by one transposition forces the columns to
be translates of each other.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication

variable {G : Type*} [CommGroup G] {t : ℕ}

/-- The entries of each column are distinct. Every transversal has product `c`. -/
def Pattern (c : G) (M : Fin t → Fin t → G) : Prop :=
  (∀ i, Function.Injective (fun j => M j i)) ∧
    (∀ σ : Equiv.Perm (Fin t), (∏ i, M (σ i) i) = c)

variable {c : G} {M : Fin t → Fin t → G}

private theorem exists_perm_pair {j k i l : Fin t} (hjk : j ≠ k) (hil : i ≠ l) :
    ∃ σ : Equiv.Perm (Fin t), σ i = j ∧ σ l = k := by
  let σ := Equiv.swap i j
  have h : σ i = j := Equiv.swap_apply_left _ _
  have h' : j ≠ σ l := h ▸ σ.injective.ne hil
  refine ⟨σ.trans (Equiv.swap (σ l) k), ?_, ?_⟩
  · rw [Equiv.trans_apply, h, Equiv.swap_apply_of_ne_of_ne h' hjk]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

private theorem prod_omit_pair (f : Fin t → G) {i l : Fin t} (hil : i ≠ l) :
    (∏ x, f x) = (f i * f l) * ∏ x ∈ (Finset.univ.erase i).erase l, f x := by
  rw [mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hil.symm, Finset.mem_univ l⟩),
    Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

/-- Swapping two assignments in a transversal gives the rectangle relation. -/
theorem Pattern.rigid (h : Pattern c M) (j k i l : Fin t) :
    M j i * M k l = M j l * M k i := by
  by_cases hjk : j = k
  · subst k
    exact mul_comm _ _
  by_cases hil : i = l
  · subst l
    rfl
  obtain ⟨σ, hi, hl⟩ := exists_perm_pair hjk hil
  have he := (h.2 σ).trans (h.2 ((Equiv.swap i l).trans σ)).symm
  rw [prod_omit_pair _ hil, prod_omit_pair (fun x => M (((Equiv.swap i l).trans σ) x) x) hil] at he
  have hrest : (∏ x ∈ (Finset.univ.erase i).erase l, M (((Equiv.swap i l).trans σ) x) x) =
      ∏ x ∈ (Finset.univ.erase i).erase l, M (σ x) x := by
    refine Finset.prod_congr rfl fun x hx => ?_
    obtain ⟨hxl, hxi⟩ := Finset.mem_erase.mp hx
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hxi).1 hxl]
  rw [hrest, Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    hi, hl] at he
  rw [mul_comm (M j l)]
  exact mul_right_cancel he

/-- Normalize any chosen column to recover all the other columns by translation. -/
theorem Pattern.split (h : Pattern c M) (i : Fin t) :
    ∃ g : Fin t → G, g i = 1 ∧ ∀ j k, M j k = M j i * g k := by
  refine ⟨fun k => M i k / M i i, div_self' _, fun j k => ?_⟩
  rw [← mul_div_assoc, eq_div_iff_mul_eq']
  exact h.rigid j i k i

end QuadraticMultiplication
