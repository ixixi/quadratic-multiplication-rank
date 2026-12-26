module

public import QuadraticMultiplication.RigidityGrowthScalar

/-!
# Which axes can add only one dimension?

For a proper extension of an axis set by one new axis, the old partial
products lie in the new lower space. At equality the two spaces coincide,
and multiplication by the new column identifies the old lower and upper
spaces. Two columns doing this have a ratio preserving both spaces.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Finset Module

namespace EndpointData

variable {t N : ℕ} {K : Type*} [Field K] {z : Fin t → Fin N → K} {w : Fin N → K}
    {I : Finset (Fin t)} {i k : Fin t}

private theorem partial_le_lower (z : Fin t → Fin N → K) (hi : i ∉ I) :
    partialSpace z I ≤ lowerSpace z (insert i I) := by
  apply Submodule.span_mono
  rintro _ ⟨J, hJ, rfl⟩
  exact ⟨J, lt_of_le_of_lt (show J ⊆ I from hJ) (ssubset_insert hi), rfl⟩

/-- A new axis adds at least one dimension while the enlarged set is proper. -/
theorem growth_one (h : EndpointData z w) (hi : i ∉ I) (hp : insert i I ≠ univ) :
    partialDim z I + 1 ≤ partialDim z (insert i I) := by
  rw [← h.lower_dim _ (by simp) hp]
  exact Nat.add_le_add_right (Submodule.finrank_mono (partial_le_lower z hi)) 1

private theorem mul_lower (z : Fin t → Fin N → K) (hi : i ∉ I)
    {x : Fin N → K} (hx : x ∈ lowerSpace z I) :
    z i * x ∈ lowerSpace z (insert i I) ⊓ upperSpace z (insert i I) := by
  let U := lowerSpace z (insert i I) ⊓ upperSpace z (insert i I)
  refine (show lowerSpace z I ≤ U.comap (LinearMap.mulLeft K (z i)) from ?_) hx
  apply Submodule.span_le.mpr
  rintro _ ⟨J, hJ, rfl⟩
  have hJ' : J ⊂ I := hJ
  have hsub := insert_subset_insert i hJ'.1
  have hstrict : insert i J ⊂ insert i I :=
    ⟨hsub, fun hb => hJ'.2 ((insert_subset_insert_iff hi).mp hb)⟩
  have he : ∏ k ∈ insert i J, z k = z i * ∏ k ∈ J, z k :=
    prod_insert (fun hj => hi (hJ'.1 hj))
  exact ⟨Submodule.subset_span ⟨insert i J, hstrict, he⟩,
    Submodule.subset_span ⟨insert i J, ⟨hsub, by simp⟩, he⟩⟩

private theorem mul_injective (h : EndpointData z w) (i : Fin t) :
    Function.Injective (LinearMap.mulLeft K (z i)) := by
  intro x y he
  funext j
  exact mul_left_cancel₀ (h.hz i j) (congrFun he j)

/-- At unit growth, multiplication by the new column takes the lower
space onto the upper space of the original set. -/
theorem map_lower_eq_upper (h : EndpointData z w) (hI : I.Nonempty)
    (hi : i ∉ I) (hp : insert i I ≠ univ)
    (he : partialDim z (insert i I) = partialDim z I + 1) :
    (lowerSpace z I).map (LinearMap.mulLeft K (z i)) = upperSpace z I := by
  have hpI : I ≠ univ := fun hh => hi (hh.symm ▸ mem_univ i)
  have hv : partialSpace z I = lowerSpace z (insert i I) := by
    apply Submodule.eq_of_le_of_finrank_eq (partial_le_lower z hi)
    exact Nat.add_right_cancel (he.symm.trans (h.lower_dim _ (by simp) hp).symm)
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, hx, rfl⟩
    have hx' := mul_lower z hi hx
    apply h.mem_upper I hpI
    · rw [hv]
      exact hx'.1
    · exact h.upper_sum _ hp hx'.2
  · rw [← (Submodule.equivMapOfInjective _ (h.mul_injective i) (lowerSpace z I)).finrank_eq]
    exact Nat.add_right_cancel ((h.lower_dim I hI hpI).trans (h.upper_dim I hI hpI).symm)

/-- A single axis spans at least two dimensions together with the constant. -/
theorem single_dim (h : EndpointData z w) (ht : 2 ≤ t) (i : Fin t) :
    2 ≤ partialDim z {i} := by
  have hp : ({i} : Finset (Fin t)) ≠ univ := by
    intro he
    have hc := congrArg Finset.card he
    simp at hc
    omega
  have hdim : 0 < partialDim z ∅ := by
    have h₁ : (1 : Fin N → K) ∈ partialSpace z (∅ : Finset (Fin t)) :=
      Submodule.subset_span ⟨∅, Subset.rfl, prod_empty⟩
    refine finrank_pos_iff_exists_ne_zero.mpr ⟨⟨1, h₁⟩, ?_⟩
    intro he
    apply h.one_not_upper _ hp
    have he' := congrArg Subtype.val he
    exact (show (1 : Fin N → K) = 0 from he').symm ▸ (upperSpace z {i}).zero_mem
  exact le_trans (Nat.add_le_add_right hdim 1)
    (h.growth_one (I := ∅) (i := i) (by simp) hp)

private theorem proportional_of_eq (h : EndpointData z w) {c : K} (he : z i = c • z k) :
    axisProportional z i k := by
  refine ⟨c, ?_, he⟩
  intro hc
  rw [hc, zero_smul] at he
  apply h.empty
  apply sum_eq_zero
  intro j _
  exact (h.hz i j (congrFun he j)).elim

/-- Two nonproportional axes give a space of dimension at least four. -/
theorem pair_dim (h : EndpointData z w) (ht : 3 ≤ t) (i k : Fin t)
    (hn : ¬axisProportional z i k) : 4 ≤ partialDim z {i,k} := by
  have hik : i ≠ k := by
    rintro rfl
    exact hn ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have hp : ({i,k} : Finset (Fin t)) ≠ univ := by
    intro he
    have hc := congrArg Finset.card he
    rw [card_pair hik, card_univ, Fintype.card_fin] at hc
    omega
  have hi : i ∉ ({k} : Finset (Fin t)) := by simp [hik]
  have hdim := h.single_dim (by omega) k
  have hg := h.growth_one hi hp
  by_contra hh
  have he : partialDim z {i,k} = partialDim z {k} + 1 := by omega
  have hmem : z i ∈ upperSpace z {k} := by
    rw [← h.map_lower_eq_upper (by simp) hi hp he]
    exact Submodule.mem_map.mpr
      ⟨1, Submodule.subset_span ⟨∅, empty_ssubset.mpr (by simp), prod_empty⟩, mul_one (z i)⟩
  have hle : upperSpace z {k} ≤ Submodule.span K {z k} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨J, hJ, rfl⟩
    have heJ := hJ.2.subset_singleton_iff.mp hJ.1
    simp only [heJ, prod_singleton]
    exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨_, hc⟩ := Submodule.mem_span_singleton.mp (hle hmem)
  exact hn (h.proportional_of_eq hc.symm)

/-- Unit growth for two admissible extensions forces proportional columns. -/
theorem proportional_of_unit_growth (h : EndpointData z w) (hI : I.Nonempty)
    (hi : i ∉ I) (hk : k ∉ I) (hpi : insert i I ≠ univ) (hpk : insert k I ≠ univ)
    (hi' : partialDim z (insert i I) = partialDim z I + 1)
    (hk' : partialDim z (insert k I) = partialDim z I + 1) : axisProportional z i k := by
  have ei := h.map_lower_eq_upper hI hi hpi hi'
  have ek := h.map_lower_eq_upper hI hk hpk hk'
  let D := z i / z k
  have e : D * z k = z i := by
    ext j
    exact div_mul_cancel₀ _ (h.hz k j)
  have hmem (x : Fin N → K) (hx : x ∈ lowerSpace z I) : z i * x ∈ upperSpace z I := by
    rw [← ei]
    exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  have hA (x : Fin N → K) (hx : x ∈ lowerSpace z I) : D * x ∈ lowerSpace z I := by
    have hm := hmem x hx
    rw [← ek] at hm
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp hm
    have hey : y = D * x := by
      apply h.mul_injective k
      rw [he, LinearMap.mulLeft_apply, ← mul_assoc, mul_comm (z k), e]
    exact hey ▸ hy
  have hB (x : Fin N → K) (hx : x ∈ upperSpace z I) : D * x ∈ upperSpace z I := by
    rw [← ek] at hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    rw [LinearMap.mulLeft_apply, ← mul_assoc, e]
    exact hmem y hy
  obtain ⟨c, hc⟩ := h.diagonal_scalar I hI (fun hh => hi (hh.symm ▸ mem_univ i)) D hA hB
  apply h.proportional_of_eq (c := c)
  rw [← e, hc, smul_mul_assoc, one_mul]

/-- With three axes available outside a nonempty set, at least one of
any two nonproportional candidates adds two or more dimensions. -/
theorem growth_step (h : EndpointData z w) (I : Finset (Fin t)) (hI : I.Nonempty)
    (hsize : I.card + 3 ≤ t) (i : Fin t) (hi : i ∉ I) (k : Fin t) (hk : k ∉ I)
    (hn : ¬axisProportional z i k) :
    partialDim z I + 2 ≤ partialDim z (insert i I) ∨
    partialDim z I + 2 ≤ partialDim z (insert k I) := by
  have proper (j : Fin t) : insert j I ≠ univ := by
    intro he
    have hcard := card_insert_le j I
    rw [he, card_univ, Fintype.card_fin] at hcard
    omega
  have hgi := h.growth_one hi (proper i)
  have hgk := h.growth_one hk (proper k)
  by_contra hh
  exact hn (h.proportional_of_unit_growth hI hi hk (proper i) (proper k) (by omega) (by omega))

end EndpointData
end QuadraticMultiplication
