module

public import QuadraticMultiplication.EndpointsCoefficients
public import QuadraticMultiplication.EndpointsDim
public import QuadraticMultiplication.GapTriple

/-!
# From a shortest decomposition to a spanning family of partial products
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module Finset

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    {t N : ℕ} {l : K →ₗ[F] F} {f : Fin N → Fin t → (K →ₗ[F] F)}

/-- A nontrivial linear relation among the summands of a shortest
formula would let us delete a row by rescaling the other rows. -/
theorem shortest_rows_independent [NeZero t]
    (hf : ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (hmin : N ≤ rank l t) :
    LinearIndependent F (fun j (x : Fin t → K) => ∏ i, f j i (x i)) := by
  cases t with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ t =>
    cases N with
    | zero => exact linearIndependent_empty_type
    | succ N =>
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      by_contra hk
      let a (j) := 1 - (g k)⁻¹ * g j
      have hn : Decomposes l (t+1) N := by
        refine ⟨fun j => Fin.cons (a (k.succAbove j) • f (k.succAbove j) 0)
          (fun i => f (k.succAbove j) i.succ), fun x => ?_⟩
        have hx : ∑ j, g j * ∏ i, f j i (x i) = 0 := by
          simpa [Finset.sum_apply] using congrFun hg x
        have he : ∑ j, a j * (∏ i, f j i (x i)) = l (∏ i, x i) := by
          simp only [a, sub_mul, one_mul, mul_assoc, Finset.sum_sub_distrib,
            ← Finset.mul_sum, hx, mul_zero, sub_zero, hf]
        rw [← he, Fin.sum_univ_succAbove _ k]
        simp only [a, inv_mul_cancel₀ hk, sub_self, zero_mul, zero_add, Fin.prod_univ_succ,
          Fin.cons_succ, Fin.cons_zero, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
      exact Nat.not_succ_le_self _ (hmin.trans hn.rank_le)

/-- A relation over K among the same rows can be tested with F-linear
functionals on K, one nonzero coefficient at a time. -/
theorem shortest_rows_extended [NeZero t] (hl : l ≠ 0)
    (hf : ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (hmin : N ≤ rank l t) (g : Fin N → K)
    (hg : ∀ x : Fin t → K, ∑ j, g j * algebraMap F K (∏ i, f j i (x i)) = 0) :
    g = 0 := by
  ext k
  by_contra hn
  obtain ⟨r, hr⟩ := DFunLike.ne_iff.mp (pair_ne_zero hl (a := g k) hn)
  let φ := pair l r
  have h : ∑ j, φ (g j) • (fun x : Fin t → K => ∏ i, f j i (x i)) = 0 := by
    funext x
    have he := congrArg φ (hg x)
    rw [map_sum, map_zero] at he
    have H (j) (s : F) : φ (g j * algebraMap F K s) = φ (g j) * s := by
      rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    simpa only [H, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using he
  have hlin := shortest_rows_independent hf hmin
  rw [Fintype.linearIndependent_iff] at hlin
  have hz := hlin (fun j => φ (g j)) h k
  apply hr
  change l (g k * r) = 0
  rw [mul_comm]
  exact hz

/-- Expanding the product converts a relation on all partial products
into a relation on the normalized rows. -/
theorem partial_products_annihilate {z : Fin t → Fin N → K} {v : Fin N → K}
    (h : ∀ J : Finset (Fin t), ∑ j, v j * (∏ i ∈ J, z i) j = 0)
    (x y : Fin t → K) :
    ∑ j, v j * ∏ i, (x i + z i j * y i) = 0 := by
  have expand (j) : ∏ i, (x i + z i j * y i) =
      ∑ J ∈ (univ : Finset (Fin t)).powerset, (∏ i ∈ J, z i) j *
        ((∏ i ∈ J, y i) * ∏ i ∈ univ \ J, x i) := by
    simp_rw [add_comm (x _) _, prod_add]
    simp only [Finset.prod_apply, prod_mul_distrib, mul_assoc]
  simp_rw [expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_eq_zero fun J _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul, h, zero_mul]

/-- Separation by all partial products implies they span the whole row space. -/
theorem EndpointData.span_top {z : Fin t → Fin N → K} {w : Fin N → K}
    (h : EndpointData z w) : partialSpace z univ = ⊤ := by
  by_contra hn
  obtain ⟨φ, hφ, he⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  let b := Pi.basisFun K (Fin N)
  have expand (x : Fin N → K) : ∑ j, φ (b j) * x j = φ x := by
    have hh := congrArg φ (b.sum_repr x)
    rw [map_sum] at hh
    simpa only [b, map_smul, Pi.basisFun_repr, smul_eq_mul, mul_comm] using hh
  have hz : (fun j => φ (b j)) = 0 := by
    apply h.separate
    intro J
    rw [expand]
    exact he (Submodule.subset_span ⟨J, subset_univ _, rfl⟩)
  apply hφ
  apply LinearMap.ext
  intro x
  have hp (j) : φ (b j) = 0 := congrFun hz j
  rw [← expand]
  simp [hp]

/-- The Frobenius label is computed directly from a kernel representative. -/
def kernelLabels (f : Fin N → Fin t → K →ₗ[F] F) (i : Fin t) (j : Fin N) : K :=
  -(kernelRep (f j i) : K) / (kernelRep (f j i) : K) ^ Nat.card F

variable [Finite F]

omit [Finite F] [FiniteDimensional F K] in
private theorem label_ratio {φ : K →ₗ[F] F} {c : K} (hc : c ≠ 0)
    (he : ∀ x : K, algebraMap F K (φ x) = c * x + c ^ Nat.card F * x ^ Nat.card F)
    (u : K) (hu : u ≠ 0) (hφ : φ u = 0) :
    -u / u ^ Nat.card F = c ^ Nat.card F / c := by
  have h := he u
  rw [hφ, map_zero] at h
  apply (div_eq_iff (pow_ne_zero _ hu)).mpr
  apply mul_left_cancel₀ hc
  rw [← mul_assoc c, mul_div_cancel₀ _ hc, mul_neg]
  exact (eq_neg_of_add_eq_zero_right h.symm).symm

/-- Any nonzero vector in the kernel gives the same label at this entry.
The choices at different entries can be made independently. -/
theorem kernelLabels_eq (hd : finrank F K = 2) {i : Fin t} {j : Fin N}
    (hf : f j i ≠ 0) (u : K) (hu : u ≠ 0) (hker : f j i u = 0) :
    kernelLabels f i j = -u / u ^ Nat.card F := by
  obtain ⟨c, hc, he⟩ := form_coordinates hd hf
  exact (label_ratio hc he (kernelRep (f j i)) (kernelRep (f j i)).ne_zero
    (kernelRep_mem hd _)).trans (label_ratio hc he u hu hker).symm

/-- Keep the actual kernel labels of the given formula. No reordering or
replacement by a formula with the same kernel multiplicities is needed. -/
theorem endpoints_kernelLabels [NeZero t] (hl : l ≠ 0) (hd : finrank F K = 2)
    (hf : ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (hmin : N ≤ rank l t) :
    ∃ (w : Fin N → K), EndpointData (kernelLabels f) w ∧
      (∀ i j k, kernelLabels f i j = kernelLabels f i k ↔
        kernelRay (f j i) = kernelRay (f k i)) ∧
      ∀ (j : Fin N) (x : Fin t → K), algebraMap F K (∏ i, f j i (x i)) =
        w j * ∏ i, (x i + kernelLabels f i j * x i ^ Nat.card F) := by
  have hne (j) (i) : f j i ≠ 0 := by
    cases t with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ t =>
      cases N with
      | zero => exact Fin.elim0 j
      | succ N => exact Gap.shortest_nonzero f hf hmin j i
  choose c hc he using fun i j => form_coordinates hd (hne j i)
  have label (i j) : kernelLabels f i j = c i j ^ Nat.card F / c i j :=
    label_ratio (hc i j) (he i j) (kernelRep (f j i)) (kernelRep (f j i)).ne_zero
      (kernelRep_mem hd _)
  let w := fun j => ∏ i, c i j
  have hw (j) : w j ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hc i j)
  have hconj (j) : w j * (∏ i, kernelLabels f i) j = w j ^ Nat.card F := by
    simp only [prod_apply,label]
    exact conjugate_weight (fun i => c i j) (fun i => hc i j) _
  have hrow (j : Fin N) (x : Fin t → K) :
      algebraMap F K (∏ i, f j i (x i)) =
        w j * ∏ i, (x i + kernelLabels f i j * x i ^ Nat.card F) := by
    rw [map_prod, show w j = ∏ i, c i j from rfl, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [he, mul_add, ← mul_assoc, label, mul_div_cancel₀ _ (hc i j)]
  obtain ⟨a, ha, hl'⟩ := form_coordinates hd hl
  have hmain (x : Fin t → K) :
      a * (∏ i, x i) + a ^ Nat.card F * (∏ i, x i ^ Nat.card F) =
        ∑ j, w j * ∏ i, (x i + kernelLabels f i j * x i ^ Nat.card F) := by
    rw [prod_pow, ← hl', hf, map_sum]
    exact sum_congr rfl fun j _ => hrow j x
  have hm := extract_moments hd hmain
  have hn : (univ : Finset (Fin t)) ≠ ∅ := univ_nonempty.ne_empty
  refine ⟨w, ⟨?_, hw, ?_, ?_, ?_, ?_, ?_⟩, ?_, hrow⟩
  · intro i j
    rw [label]
    exact div_ne_zero (pow_ne_zero _ (hc i j)) (hc i j)
  · have he' : ∑ j, w j = a := by simpa [Ne.symm hn] using hm ∅
    exact he' ▸ ha
  · have he' : ∑ j, w j * (∏ i, kernelLabels f i) j = a ^ Nat.card F := by
      simpa [hn] using hm univ
    rw [he']
    exact pow_ne_zero _ ha
  · intro J hJ hJ'
    simpa [hJ.ne_empty, hJ'] using hm J
  · intro S hS
    let := Fintype.ofFinite F
    have h := congrArg (FiniteField.frobeniusAlgHom F K) hS
    rw [map_zero, map_sum] at h
    simp only [hconj, Nat.card_eq_fintype_card]
    exact h
  · intro v hv
    have e : (fun j => v j / w j) = 0 := by
      apply shortest_rows_extended hl hf hmin
      intro x
      refine Eq.trans (sum_congr rfl fun j _ => ?_)
        (partial_products_annihilate hv x (fun i => x i ^ Nat.card F))
      rw [hrow, ← mul_assoc, div_mul_cancel₀ _ (hw j)]
    funext j
    exact (div_eq_zero_iff.mp (congrFun e j)).resolve_right (hw j)
  · intro i j k
    rw [label,label]
    exact ratio_eq_iff hd (hne k i) (hc i j) (hc i k) (he i j) (he i k)

/-- A shortest formula gives a weighted system of partial products.
Equality of labels in a column is exactly equality of kernel directions. -/
theorem endpoints_of_shortest [NeZero t] (hl : l ≠ 0) (hd : finrank F K = 2)
    (hf : ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (hmin : N ≤ rank l t) :
    ∃ (z : Fin t → Fin N → K) (w : Fin N → K), EndpointData z w ∧
      ∀ i j k, z i j = z i k ↔ kernelRay (f j i) = kernelRay (f k i) := by
  obtain ⟨w, h, hker, _⟩ := endpoints_kernelLabels hl hd hf hmin
  exact ⟨kernelLabels f, w, h, hker⟩

end QuadraticMultiplication
