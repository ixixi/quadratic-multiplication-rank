module

public import QuadraticMultiplication.Kernel

/-!
# Interpolation at prescribed kernel directions

For each node use the linear form obtained by fixing all the other nodes
in the product. The formula with one free input determines its weight.
With two or more inputs free, use two of the unused nodes as a basis.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module
open Finset

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
variable {l : K →ₗ[F] F} {t : ℕ}

/-- The factor obtained by inserting all the other representatives. -/
def nodeForm (l : K →ₗ[F] F) (b : Fin t → Kˣ) (j : Fin t) : K →ₗ[F] F :=
  pair l (∏ k ∈ univ.erase j, (b k : K))

omit [FiniteDimensional F K] in
theorem nodeForm_ne_zero (hl : l ≠ 0) (b : Fin t → Kˣ) (j : Fin t) :
    nodeForm l b j ≠ 0 :=
  pair_ne_zero hl (prod_ne_zero_iff.mpr fun k _ => (b k).ne_zero)

theorem nodeForm_ray (hl : l ≠ 0) (hd : finrank F K = 2) {b : Fin t → Kˣ}
    (hc : (∏ j, ray F (b j)) = kernelRay l) (j : Fin t) :
    kernelRay (nodeForm l b j) = ray F (b j) := by
  symm
  rw [← eval_eq_zero_iff (nodeForm_ne_zero hl b j) hd, nodeForm, pair_apply,
    prod_erase_mul _ _ (mem_univ j)]
  rw [← map_prod, ← eval_eq_zero_iff hl hd] at hc
  change l (Units.coeHom K (∏ i, b i)) = 0 at hc
  rw [map_prod] at hc
  exact hc

/-- Reciprocal of the product of the off-diagonal evaluations in one row. -/
def nodeWeight (l : K →ₗ[F] F) (b : Fin t → Kˣ) (j : Fin t) : F :=
  (∏ k ∈ univ.erase j, nodeForm l b j (b k))⁻¹

theorem nodeWeight_ne_zero (hl : l ≠ 0) (hd : finrank F K = 2) {b : Fin t → Kˣ}
    (hb : Function.Injective fun j => ray F (b j))
    (hc : (∏ j, ray F (b j)) = kernelRay l) (j : Fin t) :
    nodeWeight l b j ≠ 0 := by
  refine inv_ne_zero (prod_ne_zero_iff.mpr fun k hk h => ?_)
  exact (mem_erase.mp hk).1
    (hb (((eval_eq_zero_iff (nodeForm_ne_zero hl b j) hd _).mp h).trans (nodeForm_ray hl hd hc j)))

private theorem interpolation_one_free (hl : l ≠ 0) (hd : finrank F K = 2) {b : Fin t → Kˣ}
    (hb : Function.Injective fun j => ray F (b j))
    (hc : (∏ j, ray F (b j)) = kernelRay l) (j : Fin t) (x : K) :
    l ((∏ k ∈ univ.erase j, (b k : K)) * x) =
      ∑ m, nodeWeight l b m *
        (∏ k ∈ univ.erase j, nodeForm l b m (b k)) * nodeForm l b m x := by
  rw [sum_eq_single j]
  · have hn : (∏ k ∈ univ.erase j, nodeForm l b j (b k)) ≠ 0 :=
      fun h => nodeWeight_ne_zero hl hd hb hc j (by rw [nodeWeight, h, inv_zero])
    rw [nodeWeight, inv_mul_cancel₀ hn, one_mul]
    rfl
  · intro m _ hm
    have hz : nodeForm l b m (b m) = 0 :=
      (eval_eq_zero_iff (nodeForm_ne_zero hl b m) hd _).mpr (nodeForm_ray hl hd hc m).symm
    rw [prod_eq_zero (mem_erase.mpr ⟨hm, mem_univ _⟩) hz, mul_zero, zero_mul]
  · simp

private theorem interpolation_free (hl : l ≠ 0) (hd : finrank F K = 2) {b : Fin t → Kˣ}
    (hb : Function.Injective fun j => ray F (b j))
    (hc : (∏ j, ray F (b j)) = kernelRay l) (n : ℕ)
    (S : Finset (Fin t)) (hs : S.card + (n+1) = t) (x : Fin (n+1) → K) :
    l ((∏ k ∈ S, (b k : K)) * ∏ i, x i) =
      ∑ j, nodeWeight l b j * (∏ k ∈ S, nodeForm l b j (b k)) *
        ∏ i, nodeForm l b j (x i) := by
  induction n generalizing S with
  | zero =>
    obtain ⟨j, hj⟩ := Finset.card_pos.mp
      (show 0 < Sᶜ.card by rw [card_compl, Fintype.card_fin]; omega)
    have he : S = univ.erase j := by
      apply eq_of_subset_of_card_le
      · intro i hi
        exact mem_erase.mpr ⟨fun h => (mem_compl.mp hj) (h ▸ hi), mem_univ i⟩
      · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        omega
    subst S
    simpa using interpolation_one_free hl hd hb hc j (x 0)
  | succ n ih =>
    let P := (∏ k ∈ S, (b k : K)) * ∏ i : Fin (n+1), x i.succ
    let D := fun j => nodeWeight l b j * (∏ k ∈ S, nodeForm l b j (b k)) *
      ∏ i : Fin (n+1), nodeForm l b j (x i.succ)
    let L := pair l P
    let M := ∑ j, D j • nodeForm l b j
    have test (j : Fin t) (hj : j ∈ Sᶜ) : L (b j) = M (b j) := by
      have hj' := mem_compl.mp hj
      have e := ih (insert j S) (by rw [card_insert_of_notMem hj']; omega) (fun i => x i.succ)
      simp only [L, M, P, D, pair_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      simp only [prod_insert hj'] at e
      convert e using 1
      · congr 1
        ac_rfl
      · refine sum_congr rfl fun m _ => ?_
        ac_rfl
    obtain ⟨j, hj, k, hk, hjk⟩ := one_lt_card.mp
      (show 1 < Sᶜ.card by rw [card_compl, Fintype.card_fin]; omega)
    have he := linear_eq_of_two_rays hd (x := b j) (y := b k) (hb.ne hjk) (test j hj) (test k hk)
    have e := DFunLike.congr_fun he (x 0)
    simp only [L, M, P, D, pair_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at e
    simp only [Fin.prod_univ_succ (n := n+1)]
    convert e using 1
    · congr 1
      ac_rfl
    · refine sum_congr rfl fun m _ => ?_
      ac_rfl

/-- Inserting all but one of the nodes fixes each summand's coefficient.
Two unused directions suffice to free the next input by linearity. -/
theorem kernel_interpolation (hl : l ≠ 0) (hd : finrank F K = 2) (ht : 1 ≤ t)
    {b : Fin t → Kˣ} (hb : Function.Injective fun j => ray F (b j))
    (hc : (∏ j, ray F (b j)) = kernelRay l) (x : Fin t → K) :
    l (∏ i, x i) = ∑ j, nodeWeight l b j * ∏ i, nodeForm l b j (x i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simpa using interpolation_free hl hd hb hc n ∅ (by simp) x

end QuadraticMultiplication
