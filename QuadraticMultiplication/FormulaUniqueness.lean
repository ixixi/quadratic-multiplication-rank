module

public import QuadraticMultiplication.FormulaPlane

/-!
# Uniqueness up to rescaling

Recover a linear factor up to scalar from d suitably chosen evaluations.
One term at a time, the formula itself then forces the output rescaling.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication.Formula
open Module Finset

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {n s : ℕ}

/-- After row permutation, the output compensates exactly for the
product of the input scalings. No change of variables is allowed. -/
def Equivalent (D E : Formula F K n s) : Prop :=
  ∃ σ : Equiv.Perm (Fin s), ∀ j, ∃ c : Fin n → Fˣ,
    (∀ i, E.form j i = (c i : F) • D.form (σ j) i) ∧
      (∏ i, (c i : F)) • E.out j = D.out (σ j)

/-- The quotient relation on actual multiplication formulas. -/
def classes (F K : Type*) [Field F] [Field K] [Algebra F K] (n s : ℕ) :
    Setoid (Formula F K n s) where
  r := Equivalent
  iseqv := by
    constructor
    · exact fun _ => ⟨Equiv.refl _, fun _ => ⟨fun _ => 1, by simp⟩⟩
    · rintro D E ⟨σ,h⟩
      refine ⟨σ.symm,fun j => ?_⟩
      obtain ⟨c,hf,ho⟩ := h (σ.symm j)
      rw [σ.apply_symm_apply] at ho
      refine ⟨fun i => (c i)⁻¹,fun i => ?_,?_⟩
      · rw [hf,σ.apply_symm_apply,smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]
      rw [← ho,smul_smul,← prod_mul_distrib]
      simp
    · rintro D E M ⟨σ,h⟩ ⟨τ,k⟩
      refine ⟨τ.trans σ,fun j => ?_⟩
      obtain ⟨c,hf,ho⟩ := h (τ j)
      obtain ⟨d,hg,hp⟩ := k j
      refine ⟨fun i => d i * c i, fun i => ?_, ?_⟩
      · rw [hg,hf,smul_smul,Units.val_mul,Equiv.trans_apply]
      simp only [Units.val_mul,prod_mul_distrib,Equiv.trans_apply]
      rw [mul_comm,mul_smul,hp,ho]

variable [FiniteDimensional F K] {D E : Formula F K n s}
    {b : Fin s → Ray F K} {g : Fin n → Ray F K}
    (hs : s = 1 + n * (finrank F K - 1))

include hs

private theorem proportional (h : D.Matches b g) (k : E.Matches b g)
    (j : Fin s) (i : Fin n) : ∃ c : Fˣ, E.form j i = (c : F) • D.form j i := by
  have hd : 0 < finrank F K := finrank_pos
  have hl := Nat.mul_le_mul_right (finrank F K - 1) (show 1 ≤ n by have := i.isLt; omega)
  obtain ⟨T,hT,ht⟩ := exists_superset_card_eq
    (show ({j} : Finset (Fin s)).card ≤ finrank F K by simpa)
    (show finrank F K ≤ Fintype.card (Fin s) by rw [Fintype.card_fin]; rw [one_mul] at hl; omega)
  have hj : j ∈ T := hT (mem_singleton_self _)
  choose z hz using fun a => ray_surjective F K (g i * ∏ k ∈ T.erase a, b k)
  have hd' (a) (ha : a ∈ T) : (T.erase a).card = finrank F K - 1 := by
    rw [card_erase_of_mem ha,ht]
  have hu (a) (ha : a ∈ T) := (h i _ (hd' a ha) (z a)).mpr (hz a)
  have hv (a) (ha : a ∈ T) := (k i _ (hd' a ha) (z a)).mpr (hz a)
  have h₁ : D.form j i (z j) ≠ 0 :=
    (D.exact_zeros hs i (hd' j hj) (hu j hj) j).not.mpr (notMem_erase _ _)
  have h₂ : E.form j i (z j) ≠ 0 :=
    (E.exact_zeros hs i (hd' j hj) (hv j hj) j).not.mpr (notMem_erase _ _)
  refine ⟨Units.mk0 _ (div_ne_zero h₂ h₁), LinearMap.ext fun x => ?_⟩
  rw [LinearMap.smul_apply, Units.val_mk0, smul_eq_mul]
  conv_lhs => rw [D.expansion hs i ht z hu x]
  rw [map_sum,sum_eq_single_of_mem j hj]
  · rw [map_smul,smul_eq_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm]
  · intro a ha haj
    rw [map_smul,hv a ha j (mem_erase.mpr ⟨haj.symm,hj⟩),smul_zero]

private theorem forces_output (c : Fin s → Fin n → Fˣ)
    (hf : ∀ j i, E.form j i = (c j i : F) • D.form j i) (j : Fin s) :
    (∏ i, (c j i : F)) • E.out j = D.out j := by
  have hx : ∃ x : Fin n → Kˣ, ∀ a ≠ j, ∃ i, D.form a i (x i) = 0 := by
    obtain ⟨B,hB,hr,_⟩ := blocks.{0} (m := finrank F K - 1)
      (univ : Finset (Fin n)) (univ.erase j) (by
        rw [card_erase_of_mem (mem_univ _),card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
        omega)
    choose x hx using fun i => D.kill i (B i) (hB _ (mem_univ _))
    refine ⟨x, fun a ha => ?_⟩
    obtain ⟨i,_,hi⟩ := hr a (mem_erase.mpr ⟨ha,mem_univ _⟩)
    exact ⟨i, hx i _ hi⟩
  obtain ⟨x,hx⟩ := hx
  have h := D.eval (fun i => x i)
  have k := E.eval (fun i => x i)
  rw [sum_eq_single_of_mem j (mem_univ _)] at h k
  · apply smul_right_injective K (show (∏ i, D.form j i (x i)) ≠ 0 from fun he =>
      (show (∏ i, (x i : K)) ≠ 0 from prod_ne_zero_iff.mpr (fun i _ => (x i).ne_zero)) (h.trans (by rw [he,zero_smul])))
    dsimp only
    rw [← mul_smul,mul_comm, ← prod_mul_distrib,← h]
    simpa only [hf, LinearMap.smul_apply, smul_eq_mul] using k.symm
  all_goals
    intro a _ ha
    obtain ⟨i,hi⟩ := hx a ha
    first
    | rw [prod_eq_zero (mem_univ i) hi,zero_smul]
    | rw [prod_eq_zero (mem_univ i) (by rw [hf,LinearMap.smul_apply,hi,smul_zero]),zero_smul]

omit hs [FiniteDimensional F K] in
private theorem reindex (D : Formula F K n s) (σ : Equiv.Perm (Fin s)) :
    ∃ M : Formula F K n s,
      (∀ j, M.out j = D.out (σ j)) ∧ (∀ j i, M.form j i = D.form (σ j) i) := by
  refine ⟨⟨D.out ∘ σ,D.form ∘ σ, fun x => ?_⟩,fun _ => rfl,fun _ _ => rfl⟩
  rw [D.eval]
  exact (Equiv.sum_comp σ (fun j => (∏ i, D.form j i (x i)) • D.out j)).symm

omit hs [FiniteDimensional F K] in
theorem Matches.transport (h : D.Matches b g) (σ : Equiv.Perm (Fin s))
    (hz : ∀ j i x, E.form j i x = 0 ↔ D.form (σ j) i x = 0) :
    E.Matches (fun j => b (σ j)) g := by
  intro i S hS x
  have he := h i (S.map σ.toEmbedding) (by rw [card_map,hS]) x
  rw [prod_map] at he
  simp only [hz,Equiv.toEmbedding_apply] at *
  simpa only [Finset.forall_mem_map,Equiv.toEmbedding_apply] using he

/-- Recover the row scalings for the prescribed permutation of nodes. -/
theorem Matches.rescale (h : D.Matches b g) (σ : Equiv.Perm (Fin s))
    (k : E.Matches (fun j => b (σ j)) g) :
    ∀ j, ∃ c : Fin n → Fˣ, (∀ i, E.form j i = (c i : F) • D.form (σ j) i) ∧
      (∏ i, (c i : F)) • E.out j = D.out (σ j) := by
  obtain ⟨M,ho,hf⟩ := reindex D σ
  have hm := h.transport (E := M) σ (by simp [hf])
  choose c hc using fun j i => proportional hs hm k j i
  exact fun j => ⟨c j, fun i => by rw [hc,hf], (forces_output hs c hc j).trans (ho j)⟩

/-- Matching the same nodes up to permutation and the same shifts
identifies one class of actual formulas. -/
theorem Matches.equivalent (h : D.Matches b g) (σ : Equiv.Perm (Fin s))
    (k : E.Matches (fun j => b (σ j)) g) : D.Equivalent E :=
  ⟨σ, h.rescale hs σ k⟩

/-- An allowed identification sends the reciprocal output directions to
one another and carries the same shifts along the row permutation. -/
theorem Equivalent.transport (he : D.Equivalent E)
    (h : D.Matches (fun j => ray F (D.node hs j)) g) :
    ∃ σ : Equiv.Perm (Fin s), (∀ j, ray F (E.node hs j) = ray F (D.node hs (σ j))) ∧
      E.Matches (fun j => ray F (D.node hs (σ j))) g := by
  obtain ⟨σ,hσ⟩ := he
  refine ⟨σ,fun j => ?_,h.transport σ (fun j i x => ?_)⟩
  · obtain ⟨c,_,ho⟩ := hσ j
    rw [node,node,map_inv,map_inv]
    exact congrArg Inv.inv ((ray_eq_iff F _ _).mpr ⟨_,ho⟩)
  · obtain ⟨c,hf,_⟩ := hσ j
    rw [hf,LinearMap.smul_apply,smul_eq_mul,mul_eq_zero,or_iff_right (c i).ne_zero]

end QuadraticMultiplication.Formula
