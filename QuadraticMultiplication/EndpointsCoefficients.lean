module

public import QuadraticMultiplication.Frobenius
public import QuadraticMultiplication.Endpoints

/-!
# Extracting the two endpoint moments from a decomposition
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module Finset

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [Finite F] {t N : ℕ}

private theorem split_variable (hd : finrank F K = 2) {a b : K} {d u : Fin N → K}
    (he : ∀ x : K, a * x + b * x ^ Nat.card F =
      ∑ j, d j * (x + u j * x ^ Nat.card F)) (x y : K) :
    a * x + b * y = ∑ j, d j * (x + u j * y) := by
  have h (r s : K) : ∑ j, d j * (r + u j * s) =
      (∑ j, d j) * r + (∑ j, d j * u j) * s := by
    simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_mul]
  have hz : ∀ r : K, (0 : K →ₗ[F] K) r =
      (a - ∑ j, d j) * r + (b - ∑ j, d j * u j) * r ^ Nat.card F := by
    intro r
    have hh := (he r).trans (h r _)
    rw [sub_mul, sub_mul, sub_add_sub_comm, hh, sub_self, LinearMap.zero_apply]
  have hc := (frobenius_coordinates hd 0).unique
    (y₁ := (a - ∑ j, d j, b - ∑ j, d j * u j)) (y₂ := (0,0))
    hz (by simp)
  obtain ⟨ha, hb⟩ := Prod.mk.inj hc
  rw [h, sub_eq_zero.mp ha, sub_eq_zero.mp hb]

private theorem extend_identity (hd : finrank F K = 2) {a b : K}
    {z : Fin t → Fin N → K} {w : Fin N → K}
    (he : ∀ x : Fin t → K,
      a * (∏ i, x i) + b * (∏ i, x i ^ Nat.card F) =
        ∑ j, w j * ∏ i, (x i + z i j * x i ^ Nat.card F))
    (I : Finset (Fin t)) (x y : Fin t → K) (hxy : ∀ i ∉ I, y i = x i ^ Nat.card F) :
    a * (∏ i, x i) + b * (∏ i, y i) =
      ∑ j, w j * ∏ i, (x i + z i j * y i) := by
  induction I using Finset.induction_on generalizing x y with
  | empty =>
    have h : y = fun i => x i ^ Nat.card F := funext fun i => hxy i (notMem_empty _)
    rw [h]
    exact he x
  | @insert k I hk ih =>
    let S := (univ : Finset (Fin t)).erase k
    have expand (r : Fin t → K) : ∏ i, r i = (∏ i ∈ S, r i) * r k :=
      (prod_erase_mul _ _ (mem_univ k)).symm
    have hs (r : Fin t → K) (v : K) : ∏ i ∈ S, Function.update r k v i = ∏ i ∈ S, r i :=
      prod_congr rfl fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _
    have hsu (u : Fin t → K) (v d : K) :
        ∏ i ∈ S, (Function.update x k v i + u i * Function.update y k d i) =
          ∏ i ∈ S, (x i + u i * y i) := by
      refine prod_congr rfl fun i hi => ?_
      simp [Function.update_of_ne (mem_erase.mp hi).1]
    have hspl : ∀ v : K, (a * ∏ i ∈ S, x i) * v +
        (b * ∏ i ∈ S, y i) * v ^ Nat.card F =
        ∑ j, (w j * ∏ i ∈ S, (x i + z i j * y i)) * (v + z k j * v ^ Nat.card F) := by
      intro v
      have hv := ih (Function.update x k v) (Function.update y k (v ^ Nat.card F)) (by
        intro i hi
        by_cases him : i = k
        · simp [him]
        · simp [Function.update_of_ne him, hxy i (by simp [hi, him])])
      simp only [expand, hs, hsu, Function.update_self] at hv
      simpa only [mul_assoc] using hv
    have hm := split_variable hd (u := z k) hspl (x k) (y k)
    simpa only [expand, mul_assoc] using hm

/-- Evaluating the extended identity at complementary indicators singles
out one subset of axes. With zero axes the two endpoint contributions add. -/
theorem extract_moments (hd : finrank F K = 2) {a : K}
    {z : Fin t → Fin N → K} {w : Fin N → K}
    (he : ∀ x : Fin t → K,
      a * (∏ i, x i) + a ^ Nat.card F * (∏ i, x i ^ Nat.card F) =
        ∑ j, w j * ∏ i, (x i + z i j * x i ^ Nat.card F)) (J : Finset (Fin t)) :
    ∑ j, w j * (∏ i ∈ J, z i) j =
      (if J = ∅ then a else 0) + (if J = univ then a ^ Nat.card F else 0) := by
  let x : Fin t → K := fun i => if i ∈ J then 0 else 1
  let y : Fin t → K := fun i => if i ∈ J then 1 else 0
  have hx : ∏ i, x i = if J = ∅ then 1 else 0 := by
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · simp [x]
    · obtain ⟨i, hi⟩ := hJ
      rw [ite_eq_right (ne_empty_of_mem hi), prod_eq_zero (mem_univ i) (by simp [x, hi])]
  have hy : ∏ i, y i = if J = univ then 1 else 0 := by
    by_cases hJ : J = univ
    · simp [y, hJ]
    · obtain ⟨i, _, hi⟩ := (ssubset_iff_of_subset (subset_univ J)).mp
        (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ J, hJ⟩)
      rw [ite_eq_right hJ, prod_eq_zero (mem_univ i) (by simp [y, hi])]
  have hz (j) : ∏ i, (x i + z i j * y i) = (∏ i ∈ J, z i) j := by
    rw [Finset.prod_apply, ← prod_subset (subset_univ J)
      (f := fun i => x i + z i j * y i) (fun i _ hi => by simp [x, y, hi])]
    exact prod_congr rfl fun i hi => by simp [x, y, hi]
  have h := extend_identity hd he univ x y (by simp)
  simpa only [hx, hy, hz, mul_ite, mul_one, mul_zero] using h.symm

/-- Normalize each factor by its identity coefficient. -/
theorem normalized_form (hd : finrank F K = 2) {l : K →ₗ[F] F} (hl : l ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ ∀ x : K,
      algebraMap F K (l x) = a * (x + (a ^ Nat.card F / a) * x ^ Nat.card F) := by
  obtain ⟨a, ha, he⟩ := form_coordinates hd hl
  refine ⟨a, ha, fun x => ?_⟩
  rw [he, mul_add, ← mul_assoc, mul_div_cancel₀ _ ha]

/-- After normalization, multiplying all the labels conjugates the weight. -/
theorem conjugate_weight (c : Fin t → K) (hc : ∀ i, c i ≠ 0) (q : ℕ) :
    (∏ i, c i) * ∏ i, (c i ^ q / c i) = (∏ i, c i) ^ q := by
  rw [← prod_mul_distrib, ← prod_pow]
  exact prod_congr rfl fun i _ => mul_div_cancel₀ _ (hc i)

end QuadraticMultiplication
