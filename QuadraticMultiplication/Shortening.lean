module

public import QuadraticMultiplication.Arcs

/-!
# Four surviving rows at equality

A formula attaining the linear lower bound on at least four axes has
enough spare axes to kill all but four rows after shortening two columns.
Exchanging a factor between two other axes then gives a relation on the
four surviving products. The base field need not be finite.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    {l : K →ₗ[F] F} {s n : ℕ} {f : Fin s → Fin (n+4) → (K →ₗ[F] F)}

/-- No nonzero input can kill a full degree's worth of rows in any column. -/
theorem no_common_zero (hl : l ≠ 0)
    (hf : ∀ x : Fin (n+4) → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (hs : s = 1 + (n+3) * (finrank F K - 1)) (i : Fin (n+4))
    (x : K) (hx : x ≠ 0) (S : Finset (Fin s)) (hS : S.card = finrank F K)
    (hz : ∀ j ∈ S, f j i x = 0) : False := by
  let A := {j | f j i x ≠ 0}
  have hw : 1 + (n+2) * (finrank F K - 1) ≤ A.ncard :=
    (rank_lower hl (n+2)).trans (rank_le_axis_support hl hf i hx)
  have hsub : (S : Set (Fin s)) ⊆ Aᶜ := fun j hj h => h (hz j hj)
  have hb := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset, hS] at hb
  have hc := Set.ncard_add_ncard_compl A
  rw [Nat.card_fin] at hc
  have hd : 0 < finrank F K := finrank_pos
  rw [Nat.succ_mul] at hs
  omega

/-- One can prescribe exactly which `d - 1` rows vanish in one column. -/
theorem exists_exact_zeros (hl : l ≠ 0)
    (hf : ∀ x : Fin (n+4) → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (hs : s = 1 + (n+3) * (finrank F K - 1)) (i : Fin (n+4))
    (B : Finset (Fin s)) (hB : B.card = finrank F K - 1) :
    ∃ x : K, x ≠ 0 ∧ ∀ j, f j i x = 0 ↔ j ∈ B := by
  let A : K →ₗ[F] (B → F) := LinearMap.pi fun j => f j.val i
  have hd : 0 < finrank F K := finrank_pos
  have hdim : finrank F (B → F) < finrank F K := by
    rw [finrank_pi, Fintype.card_coe, hB]
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A) hdim)
  have hz (j) (hj : j ∈ B) : f j i x = 0 := congrFun (LinearMap.mem_ker.mp hx) ⟨j, hj⟩
  refine ⟨x, hx0, fun j => ⟨fun hj => ?_, hz j⟩⟩
  by_contra hn
  refine no_common_zero hl hf hs i x hx0 (insert j B) ?_ ?_
  · rw [Finset.card_insert_of_notMem hn, hB]
    omega
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hj
    · exact hz k hk

private theorem partition_rows {d : ℕ} (R : Finset (Fin s))
    (hR : R.card = (d - 2) + n * (d - 1)) :
    ∃ (C : Finset (Fin s)) (B : Fin n → Finset (Fin s)),
      C.card = d - 2 ∧ (∀ i, (B i).card = d - 1) ∧ C ⊆ R ∧
      (∀ i, B i ⊆ R) ∧ ∀ j ∈ R, j ∈ C ∨ ∃ i, j ∈ B i := by
  let e : (Fin (d-2) ⊕ (Fin n × Fin (d-1))) ≃ R :=
    Fintype.equivOfCardEq (by simp [hR])
  let g := fun x => (e x).val
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  refine ⟨Finset.univ.image (fun u => g (.inl u)),
    fun i => Finset.univ.image (fun v => g (.inr (i, v))), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (hg h))]
    simp
  · intro i
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inr.inj (hg h))).2)]
    simp
  · intro j hj
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hj
    exact (e (.inl u)).property
  · intro i j hj
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hj
    exact (e (.inr (i, v))).property
  · intro j hj
    obtain ⟨u, hu⟩ := e.surjective ⟨j, hj⟩
    rcases u with u | ⟨i, v⟩
    · exact .inl (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, congrArg Subtype.val hu⟩)
    · exact .inr ⟨i, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, congrArg Subtype.val hu⟩⟩

private theorem relation_full_support (hl : l ≠ 0)
    (hf : ∀ x : Fin (n+4) → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (hs : s = 1 + (n+3) * (finrank F K - 1)) (hd : 3 ≤ finrank F K)
    {W S T : Finset (Fin s)} (hW : W.card = 4)
    (hS : S.card = finrank F K - 2) (hT : T.card = finrank F K - 2)
    (hWS : Disjoint W S) (hWT : Disjoint W T)
    (w : Fin s → F) {a : Fin s} (ha : a ∈ W) (hwa : w a ≠ 0)
    (hrel : ∀ x y : K, (∀ j ∈ S, f j 0 x = 0) → (∀ j ∈ T, f j 1 y = 0) →
      ∑ j ∈ W, w j * f j 0 x * f j 1 y = 0) :
    ∀ j ∈ W, w j ≠ 0 := by
  intro b hb hwb
  have hba : b ≠ a := by rintro rfl; exact hwa hwb
  have htwo : ((W.erase a).erase b).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, hb⟩),
      Finset.card_erase_of_mem ha, hW]
  obtain ⟨c, d, _, hcd⟩ := Finset.card_eq_two.mp htwo
  have hc : c ∈ (W.erase a).erase b := by rw [hcd]; simp
  have he : d ∈ (W.erase a).erase b := by rw [hcd]; simp
  obtain ⟨hca, hcW⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp hc).2
  obtain ⟨hda, hdW⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp he).2
  obtain ⟨u, _, hu⟩ := exists_exact_zeros hl hf hs 0 (insert c S) (by
    rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp hWS hcW), hS]
    omega)
  obtain ⟨v, _, hv⟩ := exists_exact_zeros hl hf hs 1 (insert d T) (by
    rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp hWT hdW), hT]
    omega)
  have hz := hrel u v (fun j hj => (hu j).mpr (Finset.mem_insert_of_mem hj))
    (fun j hj => (hv j).mpr (Finset.mem_insert_of_mem hj))
  rw [Finset.sum_eq_single a] at hz
  · have h₁ : f a 0 u ≠ 0 := by
      simp [hu, Ne.symm hca, Finset.disjoint_left.mp hWS ha]
    have h₂ : f a 1 v ≠ 0 := by
      simp [hv, Ne.symm hda, Finset.disjoint_left.mp hWT ha]
    exact mul_ne_zero (mul_ne_zero hwa h₁) h₂ hz
  · intro j hj hja
    by_cases hjb : j = b
    · simp [hjb, hwb]
    have hm : j ∈ (W.erase a).erase b :=
      Finset.mem_erase.mpr ⟨hjb, Finset.mem_erase.mpr ⟨hja, hj⟩⟩
    rw [hcd, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · simp [(hu j).mpr (Finset.mem_insert_self ..)]
    · simp [(hv j).mpr (Finset.mem_insert_self ..)]
  · exact fun h => (h ha).elim

omit [FiniteDimensional F K] in
private theorem exchange_sum
    (hf : ∀ x : Fin (n+4) → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (u v x y z : K) (p : Fin n → K) :
    ∑ j, (f j 2 y * f j 3 (x*z) - f j 2 x * f j 3 (y*z)) *
      (∏ i, f j i.succ.succ.succ.succ (p i)) * f j 0 u * f j 1 v = 0 := by
  let inputs (a b : K) : Fin (n+4) → K :=
    Fin.cons u (Fin.cons v (Fin.cons a (Fin.cons b p)))
  have he (a b : K) : l (u * (v * (a * (b * ∏ i, p i)))) =
      ∑ j, f j 0 u * (f j 1 v * (f j 2 a * (f j 3 b *
        ∏ i, f j i.succ.succ.succ.succ (p i)))) := by
    have h := hf (inputs a b)
    simp only [inputs, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at h
    exact h
  have h := sub_eq_zero.mpr ((he y (x*z)).symm.trans
    ((by ac_rfl : l (u * (v * (y * (x*z * ∏ i, p i)))) =
      l (u * (v * (x * (y*z * ∏ i, p i))))).trans (he x (y*z))))
  rw [← Finset.sum_sub_distrib] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
  simp only [sub_mul]
  ac_rfl

/-- After shortening columns zero and one on disjoint sets of `d-2` rows,
any four other rows obey a relation with all four coefficients nonzero.
Here `n` counts the axes remaining after the first four. -/
theorem shortened_relation (hl : l ≠ 0)
    (hf : ∀ x : Fin (n+4) → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (hs : s = 1 + (n+3) * (finrank F K - 1)) (hd : 3 ≤ finrank F K)
    (W S T : Finset (Fin s)) (hW : W.card = 4)
    (hS : S.card = finrank F K - 2) (hT : T.card = finrank F K - 2)
    (hWS : Disjoint W S) (hWT : Disjoint W T) (hST : Disjoint S T) :
    ∃ w : Fin s → F, (∀ j ∈ W, w j ≠ 0) ∧
      ∀ u v : K, (∀ j ∈ S, f j 0 u = 0) → (∀ j ∈ T, f j 1 v = 0) →
        ∑ j ∈ W, w j * f j 0 u * f j 1 v = 0 := by
  -- The leftover rows supply n full blocks and one short block.
  let R := (W ∪ S ∪ T)ᶜ
  have hR : R.card = (finrank F K - 2) + n * (finrank F K - 1) := by
    unfold R
    rw [Finset.card_compl, Fintype.card_fin,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hWT, hST⟩),
      Finset.card_union_of_disjoint hWS, hW, hS, hT, hs, Nat.add_mul]
    omega
  obtain ⟨C, B, hc, hb, hcR, hbR, hcover⟩ := partition_rows R hR
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  obtain ⟨b, hbW, hba⟩ := Finset.exists_mem_ne (show 1 < W.card by omega) a
  have hWR (j) (hj : j ∈ W) : j ∉ R :=
    fun h => Finset.mem_compl.mp h (Finset.mem_union_left _ (Finset.mem_union_left _ hj))
  have haC : a ∉ C := fun h => hWR a ha (hcR h)
  have hbC : b ∉ C := fun h => hWR b hbW (hcR h)
  have hbc : (insert b C).card = finrank F K - 1 := by
    rw [Finset.card_insert_of_notMem hbC, hc]
    omega
  -- The two inputs kill C in column two. Only x kills a as well.
  obtain ⟨x, hx0, hx⟩ := exists_exact_zeros hl hf hs 2 (insert a C) (by
    rw [Finset.card_insert_of_notMem haC, hc]
    omega)
  obtain ⟨y, _, hy⟩ := exists_exact_zeros hl hf hs 2 (insert b C) hbc
  obtain ⟨r, _, hr⟩ := exists_exact_zeros hl hf hs 3 (insert b C) hbc
  let z := x⁻¹ * r
  choose p _ hp using fun i => exists_exact_zeros hl hf hs i.succ.succ.succ.succ (B i) (hb i)
  let w := fun j => (f j 2 y * f j 3 (x*z) - f j 2 x * f j 3 (y*z)) *
    ∏ i, f j i.succ.succ.succ.succ (p i)
  have hwa : w a ≠ 0 := by
    have han : a ∉ insert b C := by simp [Ne.symm hba, haC]
    dsimp only [w]
    rw [(hx a).mpr (Finset.mem_insert_self ..), zero_mul, sub_zero,
      show x * z = r from mul_inv_cancel_left₀ hx0 r]
    refine mul_ne_zero (mul_ne_zero (mt (hy a).mp han) (mt (hr a).mp han))
      (Finset.prod_ne_zero_iff.mpr fun i _ h => ?_)
    exact hWR a ha (hbR i ((hp i a).mp h))

  have hrel (u v : K) (hu : ∀ j ∈ S, f j 0 u = 0) (hv : ∀ j ∈ T, f j 1 v = 0) :
      ∑ j ∈ W, w j * f j 0 u * f j 1 v = 0 := by
    refine (Finset.sum_subset (Finset.subset_univ W) ?_).trans (exchange_sum hf u v x y z p)
    intro j _ hj
    by_cases hjS : j ∈ S
    · rw [hu j hjS, mul_zero, zero_mul]
    by_cases hjT : j ∈ T
    · rw [hv j hjT, mul_zero]
    have hjR : j ∈ R := by simp [R, hj, hjS, hjT]
    have hw : w j = 0 := by
      dsimp only [w]
      rcases hcover j hjR with hjC | ⟨i, hi⟩
      · rw [(hx j).mpr (Finset.mem_insert_of_mem hjC),
          (hy j).mpr (Finset.mem_insert_of_mem hjC), zero_mul, zero_mul, sub_self, zero_mul]
      · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ((hp i j).mpr hi))
    rw [hw, zero_mul, zero_mul]
  exact ⟨w, relation_full_support hl hf hs hd hW hS hT hWS hWT w ha hwa hrel, hrel⟩

end QuadraticMultiplication
