module

public import QuadraticMultiplication.Endpoints

/-!
# Orthogonality between partial product spaces
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module Finset

variable {t N : ℕ} {K : Type*} [Field K] {z : Fin t → Fin N → K} {w : Fin N → K}

/-- Weighted bilinear pairing, without conjugation. -/
def weightedPair (w : Fin N → K) : (Fin N → K) →ₗ[K] (Fin N → K) →ₗ[K] K :=
  ∑ j, w j • ((LinearMap.proj j).smulRight (LinearMap.proj j))

theorem weightedPair_apply (w x y : Fin N → K) :
    weightedPair w x y = ∑ j, w j * (x j * y j) := by
  simp [weightedPair, LinearMap.sum_apply]

theorem weightedPair_comm (w x y : Fin N → K) :
    weightedPair w x y = weightedPair w y x := by
  simp only [weightedPair_apply, mul_comm (x _) (y _)]

theorem weightedPair_injective (hw : ∀ j, w j ≠ 0) :
    Function.Injective (weightedPair w) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  ext j
  have h := DFunLike.congr_fun hx (Pi.single j 1)
  simpa [weightedPair_apply, Pi.single_apply, hw] using h

theorem lower_le_partial (z : Fin t → Fin N → K) (I : Finset (Fin t)) :
    lowerSpace z I ≤ partialSpace z I := by
  apply Submodule.span_mono
  rintro _ ⟨J, hJ, rfl⟩
  exact ⟨J, hJ.1, rfl⟩

theorem upper_le_partial (z : Fin t → Fin N → K) (I : Finset (Fin t)) :
    upperSpace z I ≤ partialSpace z I := by
  apply Submodule.span_mono
  rintro _ ⟨J, hJ, rfl⟩
  exact ⟨J, hJ.1, rfl⟩

theorem EndpointData.lower_orthogonal (h : EndpointData z w) (I : Finset (Fin t))
    {x y : Fin N → K} (hx : x ∈ lowerSpace z I) (hy : y ∈ upperSpace z Iᶜ) :
    weightedPair w x y = 0 := by
  rw [weightedPair_comm]
  refine (show lowerSpace z I ≤ LinearMap.ker (weightedPair w y) from ?_) hx
  apply Submodule.span_le.mpr
  rintro _ ⟨J, hJ, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, weightedPair_comm]
  refine (show upperSpace z Iᶜ ≤ LinearMap.ker (weightedPair w (∏ i ∈ J, z i)) from ?_) hy
  apply Submodule.span_le.mpr
  rintro _ ⟨L, hL, rfl⟩
  have hd : Disjoint J L := (subset_compl_iff_disjoint_left.mp hL.1).mono_left hJ.1
  have hp : J ∪ L ≠ univ := by
    obtain ⟨i, hi, hi'⟩ := (ssubset_iff_of_subset hJ.1).mp hJ
    intro he
    have hm : i ∈ J ∪ L := he.symm ▸ mem_univ i
    exact mem_compl.mp (hL.1 ((mem_union.mp hm).resolve_left hi')) hi
  have hh := h.vanish (J ∪ L) (hL.2.mono (subset_union_right ..)) hp
  rw [prod_union hd] at hh
  rw [SetLike.mem_coe, LinearMap.mem_ker, weightedPair_apply]
  exact hh

private theorem dimension_step {A V : Submodule K (Fin N → K)} {x : Fin N → K}
    (h : A ≤ V) (hx : x ∈ V) (hn : x ∉ A) (hs : V ≤ A ⊔ Submodule.span K {x}) :
    finrank K A + 1 = finrank K V := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hn A.zero_mem
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge h (fun h' => hn (h' hx)))
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span K {x})
  rw [finrank_span_singleton hx0] at hsup
  have hu := Submodule.finrank_mono hs
  omega

theorem EndpointData.full_not_lower (h : EndpointData z w) (I : Finset (Fin t))
    (hp : I ≠ univ) : (∏ i ∈ I, z i) ∉ lowerSpace z I := by
  intro hx
  have hy : (∏ i ∈ Iᶜ, z i) ∈ upperSpace z Iᶜ :=
    Submodule.subset_span ⟨Iᶜ, ⟨Subset.rfl, by simpa [Finset.nonempty_iff_ne_empty] using hp⟩, rfl⟩
  have he := h.lower_orthogonal I hx hy
  apply h.full
  have hu : (∏ i, z i) = (∏ i ∈ I, z i) * ∏ i ∈ Iᶜ, z i :=
    (congrArg (fun J => ∏ i ∈ J, z i) (union_compl I).symm).trans
      (prod_union (subset_compl_iff_disjoint_left.mp (Subset.rfl : Iᶜ ⊆ Iᶜ)))
  rw [hu]
  rw [weightedPair_apply] at he
  exact he

theorem EndpointData.one_not_upper (h : EndpointData z w) (I : Finset (Fin t))
    (hp : I ≠ univ) : (1 : Fin N → K) ∉ upperSpace z I := by
  intro hx
  have hy : (1 : Fin N → K) ∈ lowerSpace z Iᶜ :=
    Submodule.subset_span ⟨∅, by simpa [Finset.nonempty_iff_ne_empty] using hp, prod_empty⟩
  rw [← compl_compl I] at hx
  have he := h.lower_orthogonal Iᶜ hy hx
  exact h.empty (by simpa [weightedPair_apply] using he)

theorem EndpointData.lower_dim (h : EndpointData z w) (I : Finset (Fin t))
    (_hi : I.Nonempty) (hp : I ≠ univ) :
    finrank K (lowerSpace z I) + 1 = partialDim z I := by
  refine dimension_step (lower_le_partial z I) ?_ (h.full_not_lower I hp) ?_
  · exact Submodule.subset_span ⟨I, Subset.rfl, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨J, hJ, rfl⟩
    by_cases e : J = I
    · subst J
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    exact Submodule.mem_sup_left
      (Submodule.subset_span ⟨J, Finset.ssubset_iff_subset_ne.mpr ⟨hJ, e⟩, rfl⟩)

theorem partial_le_upper_sup_one (z : Fin t → Fin N → K) (I : Finset (Fin t)) :
    partialSpace z I ≤ upperSpace z I ⊔ Submodule.span K {(1 : Fin N → K)} := by
  apply Submodule.span_le.mpr
  rintro _ ⟨J, hJ, rfl⟩
  rcases J.eq_empty_or_nonempty with rfl | hj
  · simp only [prod_empty]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  exact Submodule.mem_sup_left (Submodule.subset_span ⟨J, ⟨hJ, hj⟩, rfl⟩)

theorem EndpointData.upper_dim (h : EndpointData z w) (I : Finset (Fin t))
    (_hi : I.Nonempty) (hp : I ≠ univ) :
    finrank K (upperSpace z I) + 1 = partialDim z I := by
  refine dimension_step (upper_le_partial z I) ?_ (h.one_not_upper I hp)
    (partial_le_upper_sup_one z I)
  exact Submodule.subset_span ⟨∅, empty_subset _, prod_empty⟩

theorem EndpointData.upper_sum (h : EndpointData z w) (I : Finset (Fin t))
    (hp : I ≠ univ) {v : Fin N → K} (hv : v ∈ upperSpace z I) :
    ∑ j, w j * v j = 0 := by
  have hy : (1 : Fin N → K) ∈ lowerSpace z Iᶜ :=
    Submodule.subset_span ⟨∅, by simpa [Finset.nonempty_iff_ne_empty] using hp, prod_empty⟩
  rw [← compl_compl I] at hv
  simpa [weightedPair_apply] using h.lower_orthogonal Iᶜ hy hv

theorem EndpointData.mem_upper (h : EndpointData z w) (I : Finset (Fin t))
    (hp : I ≠ univ) {v : Fin N → K} (hv : v ∈ partialSpace z I)
    (he : ∑ j, w j * v j = 0) : v ∈ upperSpace z I := by
  obtain ⟨a, ha, x, hx, rfl⟩ := Submodule.mem_sup.mp (partial_le_upper_sup_one z I hv)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, mul_add,
    Finset.sum_add_distrib, h.upper_sum I hp ha, zero_add, ← Finset.sum_mul] at he
  have hc := (mul_eq_zero.mp he).resolve_left h.empty
  simpa [hc] using ha

/-- The lower-product space for I is orthogonal to the upper-product
space for its complement. Each loses just one dimension. -/
theorem EndpointData.cap (h : EndpointData z w) (I : Finset (Fin t))
    (hi : I.Nonempty) (hp : I ≠ univ) :
    partialDim z I + partialDim z Iᶜ ≤ N + 2 := by
  have hinc : (lowerSpace z I).map (weightedPair w) ≤ (upperSpace z Iᶜ).dualAnnihilator := by
    rintro _ ⟨x, hx, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr fun _ hy => h.lower_orthogonal I hx hy
  have hm := Submodule.finrank_mono hinc
  let e := LinearEquiv.ofInjectiveOfFinrankEq (weightedPair w)
    (weightedPair_injective h.hw) (by rw [Subspace.dual_finrank_eq])
  have hd := e.finrank_map_eq (lowerSpace z I)
  have hu := Subspace.finrank_add_finrank_dualAnnihilator_eq (upperSpace z Iᶜ)
  rw [finrank_pi, Fintype.card_fin] at hu
  have hl := h.lower_dim I hi hp
  have hr := h.upper_dim Iᶜ (by simpa [Finset.nonempty_iff_ne_empty] using hp)
    (by simpa [Finset.nonempty_iff_ne_empty] using hi)
  change finrank K ((lowerSpace z I).map (weightedPair w)) = finrank K (lowerSpace z I) at hd
  rw [hd] at hm
  have hsum : finrank K (upperSpace z Iᶜ) + finrank K (lowerSpace z I) ≤ N :=
    (Nat.add_le_add_left hm _).trans_eq hu
  omega

end QuadraticMultiplication
