module

public import QuadraticMultiplication.DoublingPairs
public import QuadraticMultiplication.GapCover
public import Mathlib.Combinatorics.Hall.Finite

/-!
# A companion for each proportionality class

Hall's theorem produces a set of blocks with fewer available axes than
blocks. Every axis outside that neighbourhood separates two rows in
each block. The same holds for all axes proportional to it.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication.Doubling
open Finset Module

variable {t N : ℕ} {K : Type*} [Field K] {z : Fin t → Fin N → K}

theorem proportional_equiv (z : Fin t → Fin N → K) :
    Equivalence (axisProportional z) := by
  constructor
  · exact fun i => ⟨1,one_ne_zero,(one_smul _ _).symm⟩
  · rintro i k ⟨a,ha,he⟩
    exact ⟨a⁻¹,inv_ne_zero ha,by rw [he,inv_smul_smul₀ ha]⟩
  · rintro i k r ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    exact ⟨a*b,mul_ne_zero ha hb,by rw [ea,eb,mul_smul]⟩

private theorem proportional_eq {x y : Fin t} (h : axisProportional z x y)
    {j k : Fin N} (e : z y j = z y k) : z x j = z x k := by
  obtain ⟨c,_,hc⟩ := h
  rw [hc,Pi.smul_apply,Pi.smul_apply,e]

variable {F : Type*} [Field F] [Algebra F K] [FiniteDimensional F K] [Finite F]
  {l : K →ₗ[F] F} {f : Fin N → Fin t → K →ₗ[F] F}

/-- Index all blocks by the kernel directions of the chosen axis, allowing
empty blocks. A matching would eliminate every row with fewer than t axes.
The deficient blocks necessarily contain at least two rows each. -/
theorem deficient_blocks (hl : l ≠ 0) (hd : finrank F K = 2)
    (hf : ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (hker : ∀ i j k, z i j = z i k ↔ kernelRay (f j i) = kernelRay (f k i))
    (ht : Nat.card F + 2 ≤ t) (x : Fin t) :
    ∃ (S : Finset (Ray F K)) (U : Finset (Fin t)),
      #U < #S ∧ #S ≤ Nat.card F + 1 ∧
      (∀ i, axisProportional z x i → i ∈ U) ∧
      ∀ w ∉ U, ∀ b ∈ S, ∃ j k, kernelRay (f j x) = b ∧
        kernelRay (f k x) = b ∧ z w j ≠ z w k := by
  classical
  have hr := card_ray hd
  let : Finite (Ray F K) := Nat.finite_of_card_ne_zero (hr ▸ by omega)
  let := Fintype.ofFinite (Ray F K)
  let T := fun b : Ray F K => univ.filter fun i : Fin t =>
    ∀ j k, kernelRay (f j x) = b → kernelRay (f k x) = b → z i j = z i k
  have hT (b i) : i ∈ T b ↔
      ∀ j k, kernelRay (f j x) = b → kernelRay (f k x) = b → z i j = z i k := by
    simp [T]
  have fail : ¬∀ S : Finset (Ray F K), #S ≤ #(S.biUnion T) := by
    intro he
    obtain ⟨e,hinj,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp he
    have const (b) : ∃ d : Ray F K, ∀ j, kernelRay (f j x) = b →
        kernelRay (f j (e b)) = d := by
      by_cases ex : ∃ k, kernelRay (f k x) = b
      · obtain ⟨k,hk⟩ := ex
        exact ⟨_,fun j hj => (hker (e b) j k).mp ((hT b _).mp (hm b) j k hj hk)⟩
      exact ⟨1,fun j hj => (ex ⟨j,hj⟩).elim⟩
    choose d hd' using const
    have hc : #(univ.image e) < t := by
      apply lt_of_le_of_lt card_image_le
      rw [card_univ,← Nat.card_eq_fintype_card,hr]
      omega
    let c := Function.extend e d (fun _ => 1)
    have hkill (j : Fin N) (_ : j ∈ univ) : ∃ i ∈ univ.image e, kernelRay (f j i) = c i := by
      let b := kernelRay (f j x)
      exact ⟨e b,mem_image_of_mem _ (mem_univ b),
        (hd' b j rfl).trans (hinj.extend_apply d (fun _ => 1) b).symm⟩
    have h := cover_bound hl hd f hf _ hc c univ hkill
    rw [card_univ,Fintype.card_fin] at h
    omega
  push Not at fail
  obtain ⟨S,hS⟩ := fail
  have hc := card_le_univ S
  rw [← Nat.card_eq_fintype_card,hr] at hc
  refine ⟨S,S.biUnion T,hS,hc,?_,?_⟩
  · intro i hi
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #S by omega)
    refine mem_biUnion.mpr ⟨b,hb,(hT _ _).mpr ?_⟩
    intro j k hj hk
    exact proportional_eq ((proportional_equiv z).symm hi)
      ((hker x j k).mpr (hj.trans hk.symm))
  intro w hw b hb
  have h : w ∉ T b := fun e => hw (mem_biUnion.mpr ⟨b,hb,e⟩)
  rw [hT] at h
  push Not at h
  exact h

/-- For every class, choose an axis that separates enough blocks to give
twice the size of the chosen set after adjoining that axis. Any proportional
replacement works as well. -/
theorem companion (hl : l ≠ 0) (hd : finrank F K = 2)
    (hf : ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (hker : ∀ i j k, z i j = z i k ↔ kernelRay (f j i) = kernelRay (f k i))
    (ht : Nat.card F + 2 ≤ t) (x : Fin t) :
    ∃ w, ¬axisProportional z x w ∧ ∀ y, axisProportional z w y →
      ∀ B : Finset (Fin t), (∀ j ∈ B, axisProportional z x j) →
        #B + 2 ≤ t ∧ 2 * (#B + 1) ≤ partialDim z (insert y B) := by
  classical
  obtain ⟨S,U,hlt,hS,hu,hs⟩ := deficient_blocks hl hd hf hker ht x
  have hU : #U < #(univ : Finset (Fin t)) := by simp only [card_univ,Fintype.card_fin]; omega
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card hU
  have hno : ¬axisProportional z x w := fun e => hw (hu w e)
  refine ⟨w,hno,?_⟩
  intro y hp B hB
  have hy : y ∉ B := fun hy => hno ((proportional_equiv z).trans (hB _ hy)
    ((proportional_equiv z).symm hp))
  have hb : #B ≤ #U := card_le_card fun i hi => hu i (hB i hi)
  refine ⟨by omega,?_⟩
  obtain ⟨L,hL,hc⟩ := exists_subset_card_eq (show #B + 1 ≤ #S by omega)
  have rows (b : ↥L) := hs w hw b.val (hL b.property)
  choose p r hpr hrr hn using rows
  let e := fun b d => cond d (r b) (p b)
  have he (b : ↥L) (d : Bool) : kernelRay (f (e b d) x) = b.val := by
    cases d
    · exact hpr b
    · exact hrr b
  apply paired_dimension hy hB (by rw [Fintype.card_coe,hc]) e
  · intro b d
    exact (hker x _ _).mpr ((he b d).trans (he b false).symm)
  · intro b c hbc heq
    exact hbc (Subtype.ext ((he b false).symm.trans
      (((hker x _ _).mp heq).trans (he c false))))
  exact fun b h => hn b (proportional_eq hp h)

end QuadraticMultiplication.Doubling
