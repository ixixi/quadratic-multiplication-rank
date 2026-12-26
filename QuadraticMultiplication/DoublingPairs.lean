module

public import QuadraticMultiplication.PartialProducts

/-!
# Paired evaluations in the partial product space

If an extra axis separates two rows in each of b+1 blocks of a repeated
axis, the two evaluations per block detect 2(b+1) independent products.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication.Doubling
open Finset Module

variable {K : Type*} [Field K] {t N : ℕ} {z : Fin t → Fin N → K}

/-- An affine function of a fresh axis may multiply any earlier product. -/
private theorem affine_mul_mem {I : Finset (Fin t)} {i : Fin t} (hi : i ∉ I)
    {v : Fin N → K} (hv : v ∈ partialSpace z I) {x : Fin t} (hp : axisProportional z x i)
    (d : K) : (z x - fun _ => d) * v ∈ partialSpace z (insert i I) := by
  have hm : partialSpace z I ≤ partialSpace z (insert i I) :=
    Submodule.span_mono <| Set.image_mono (show {J | J ⊆ I} ⊆ {J | J ⊆ insert i I} from
      fun _ h => Finset.Subset.trans h (subset_insert _ _))
  have hz : z i * v ∈ partialSpace z (insert i I) := by
    unfold partialSpace at hv
    induction hv using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨J,hJ,rfl⟩ := hu
      change J ⊆ I at hJ
      exact Submodule.subset_span
        ⟨insert i J,insert_subset_insert i hJ,prod_insert (fun h => hi (hJ h))⟩
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
    | smul c _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ c a
  obtain ⟨c,_,e⟩ := hp
  rw [sub_mul,e,smul_mul_assoc]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ c hz) (Submodule.smul_mem _ d (hm hv))

private theorem prod_mem {α : Type*} {x : Fin t} (u : α → K)
    (L : Finset α) (B : Finset (Fin t)) (hc : #L = #B)
    (hp : ∀ i ∈ B, axisProportional z x i) :
    ∏ a ∈ L, (z x - fun _ => u a) ∈ partialSpace z B := by
  classical
  induction L using Finset.induction_on generalizing B with
  | empty =>
    rw [prod_empty]
    exact Submodule.subset_span ⟨∅,empty_subset _,prod_empty⟩
  | @insert a L ha ih =>
    rw [card_insert_of_notMem ha] at hc
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #B by omega)
    have hr := ih (B.erase i) (by rw [card_erase_of_mem hi]; omega)
      fun k hk => hp k (mem_of_mem_erase hk)
    have hf := affine_mul_mem (notMem_erase i B) hr (hp i hi) (u a)
    rw [insert_erase hi] at hf
    rw [prod_insert ha]
    exact hf

private theorem diagonal_bound {α : Type*} [Fintype α] (V : Submodule K (Fin N → K))
    (e : α → Fin N) (v : α → V) (diag : ∀ a, (v a).val (e a) ≠ 0)
    (off : ∀ a b, a ≠ b → (v a).val (e b) = 0) :
    Fintype.card α ≤ finrank K V := by
  classical
  apply LinearIndependent.fintype_card_le_finrank (b := v)
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have h := congrArg (fun w : V => w.val (e a)) hg
  simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Submodule.coe_zero, Pi.zero_apply] at h
  rw [sum_eq_single a] at h
  · exact (mul_eq_zero.mp h).resolve_right (diag a)
  · intro b _ hb
    rw [off b a hb,mul_zero]
  · simp

/-- Isolate each of the two chosen rows per block. The factors in the
repeated axis annihilate all other blocks, and the last factor annihilates
the other chosen row of this block. -/
theorem paired_dimension {α : Type*} [Fintype α] {x y : Fin t}
    {B : Finset (Fin t)} (hy : y ∉ B) (hp : ∀ i ∈ B, axisProportional z x i)
    (hc : Fintype.card α = #B + 1) (e : α → Bool → Fin N)
    (same : ∀ a b, z x (e a b) = z x (e a false))
    (diff : ∀ a b, a ≠ b → z x (e a false) ≠ z x (e b false))
    (sep : ∀ a, z y (e a false) ≠ z y (e a true)) :
    2 * (#B + 1) ≤ partialDim z (insert y B) := by
  classical
  let u := fun a => z x (e a false)
  let v := fun a => ∏ b ∈ univ.erase a, (z x - fun _ => u b)
  have hv (a) : v a ∈ partialSpace z B :=
    prod_mem u (univ.erase a) B (by simp [hc]) hp
  have nz (a b) : v a (e a b) ≠ 0 := by
    unfold v
    rw [prod_apply]
    apply prod_ne_zero_iff.mpr
    intro c hc'
    rw [Pi.sub_apply,same]
    exact sub_ne_zero.mpr (diff a c (mem_erase.mp hc').1.symm)
  have vz (a c b) (ne : a ≠ c) : v a (e c b) = 0 := by
    unfold v
    rw [prod_apply]
    apply prod_eq_zero (mem_erase.mpr ⟨ne.symm,mem_univ c⟩)
    rw [Pi.sub_apply,same]
    exact sub_self _
  let V := partialSpace z (insert y B)
  let w : α × Bool → V := fun (a,b) =>
    ⟨(z y - fun _ => z y (e a (!b))) * v a,
     affine_mul_mem hy (hv a) (x := y) ⟨1,one_ne_zero,(one_smul _ _).symm⟩ _⟩
  have card : 2 * (#B + 1) = Fintype.card (α × Bool) := by simp [hc,Nat.mul_comm]
  rw [card]
  apply diagonal_bound V (fun p => e p.1 p.2) w
  · rintro ⟨a,b⟩
    change (z y (e a b) - z y (e a (!b))) * v a (e a b) ≠ 0
    refine mul_ne_zero (sub_ne_zero.mpr ?_) (nz a b)
    cases b
    · exact sep a
    · exact (sep a).symm
  rintro ⟨a,b⟩ ⟨c,d⟩ ne
  change (z y (e c d) - z y (e a (!b))) * v a (e c d) = 0
  by_cases h : a = c
  · subst c
    have h' : d = !b := by cases b <;> cases d <;> simp_all only [ne_eq, not_true_eq_false,
      Bool.not_true, Bool.not_false]
    rw [h',sub_self,zero_mul]
  rw [vz a c d h,mul_zero]

end QuadraticMultiplication.Doubling
