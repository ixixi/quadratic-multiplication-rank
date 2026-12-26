module

public import QuadraticMultiplication.FormulaCount
public import QuadraticMultiplication.Doubling
public import Mathlib.Tactic.LinearCombination

/-!
# An optimal binary formula with three directions on every axis

In the basis 1, z over the two-element field, write A and B for the
coordinates and C for their sum. The six rows use each of A, B, C twice
on every input. They also use each of 1, z, 1+z twice on the output.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module

variable {K : Type*} [Field K] [Algebra (ZMod 2) K]

omit [Algebra (ZMod 2) K] in
private theorem six {z : K} (h2 : (2 : K) = 0) (hz : z^2 = z + 1) (ht : z^3 = 1)
    (a b c d e f : K) :
    (a + b*z) * (c + d*z) * (e + f*z) =
      a*c*e + a*d*(e+f) + b*c*(e+f)*z + (a+b)*(c+d)*f*z +
      b*(c+d)*f*(1+z) + (a+b)*d*e*(1+z) := by
  linear_combination (b*d*e+b*c*f+a*d*f)*hz + b*d*f*ht - (a*d*e+b*c*f*z+b*d*f*z)*h2

/-- The six displayed summands, using the two coordinates A and B. -/
theorem binary_rows (A B : K →ₗ[ZMod 2] ZMod 2) (z : K)
    (hx : ∀ x : K, x = A x • (1 : K) + B x • z) (hz : z^2 = z+1) (ht : z^3 = 1) :
    let C := A + B
    let v : Fin 6 → K := ![1,1,z,z,1+z,1+z]
    let f : Fin 6 → Fin 3 → K →ₗ[ZMod 2] ZMod 2 :=
      ![![A,A,A],![A,B,C],![B,A,C],![C,C,B],![B,C,B],![C,B,A]]
    ∀ x : Fin 3 → K, (∏ i, x i) = ∑ j, (∏ i, f j i (x i)) • v j := by
  intro C v f x
  let φ := algebraMap (ZMod 2) K
  have h2 : (2 : K) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg φ (show (2 : ZMod 2) = 0 by decide)
  have hh := six h2 hz ht (φ (A (x 0))) (φ (B (x 0))) (φ (A (x 1))) (φ (B (x 1)))
    (φ (A (x 2))) (φ (B (x 2)))
  rw [Fin.prod_univ_three]
  conv_lhs => rw [hx (x 0),hx (x 1),hx (x 2)]
  have tail (a b : K →ₗ[ZMod 2] ZMod 2) : Matrix.vecHead (Matrix.vecTail ![a,b]) = b := rfl
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.prod_univ_three,f,v,C,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,tail,
    LinearMap.add_apply,Algebra.smul_def,map_mul,map_add,mul_one,add_zero]
  simpa only [φ,add_assoc] using hh

/-- Three pairwise distinct nonzero values occur among six labels. -/
def threeValues {V : Type*} [Zero V] (f : Fin 6 → V) : Prop :=
  ∃ a b c, f a ≠ 0 ∧ f b ≠ 0 ∧ f c ≠ 0 ∧ f a ≠ f b ∧ f a ≠ f c ∧ f b ≠ f c

/-- A column using three labels cannot come from two basis coordinates,
even after permuting the rows. -/
theorem threeValues.excludes_pair {V : Type*} [Zero V] {f : Fin 6 → V}
    (hf : threeValues f) (σ : Equiv.Perm (Fin 6)) (x y : V) :
    ¬∀ j, f (σ j) = x ∨ f (σ j) = y := by
  intro h
  have h' (i : Fin 6) : f i = x ∨ f i = y := by simpa only [σ.apply_symm_apply] using h (σ.symm i)
  obtain ⟨a,b,c,_,_,_,hab,hac,hbc⟩ := hf
  rcases h' a with ha|ha <;> rcases h' b with hb|hb <;> rcases h' c with hc|hc <;>
    first | exact hab (ha.trans hb.symm) | exact hac (ha.trans hc.symm) | exact hbc (hb.trans hc.symm)

private theorem three_aux {V : Type*} [AddCommGroup V] {a b : V}
    (ha : a ≠ 0) (hb : b ≠ 0) (hn : a ≠ b) (hp : a+b ≠ 0)
    (f : Fin 6 → V) (i j k : Fin 6)
    (hi : f i = a) (hj : f j = b) (hk : f k = a+b) : threeValues f := by
  refine ⟨i,j,k,?_,?_,?_,?_,?_,?_⟩ <;> simp only [hi,hj,hk]
  · exact ha
  · exact hb
  · exact hp
  · exact hn
  · exact fun h => hb (add_left_cancel ((h.symm).trans (add_zero _).symm))
  · exact fun h => ha (add_right_cancel ((h.symm).trans (zero_add _).symm))

/-- Every degree-two extension of the binary field admits an optimal
formula with three different nonzero vectors or forms on all four axes. -/
theorem binary_three_values [FiniteDimensional (ZMod 2) K] (hd : finrank (ZMod 2) K = 2) :
    (∃ D : Formula (ZMod 2) K 3 6, threeValues D.out ∧
      ∀ i, threeValues (fun j => D.form j i)) ∧
    ∀ m, MultDecomposes (ZMod 2) K 3 m → 6 ≤ m := by
  have hq : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card,ZMod.card]
  refine ⟨?_, fun m => (show MultDecomposes (ZMod 2) K 3 m ↔ 6 ≤ m by
    simpa only [hq] using multiplication_doubling hd m).mp⟩
  obtain ⟨z,hz⟩ := Field.exists_primitive_element (ZMod 2) K
  have hn : z ∉ (⊥ : IntermediateField (ZMod 2) K) := by
    intro he
    have h := IntermediateField.finrank_adjoin_simple_eq_one_iff.mpr he
    rw [hz,IntermediateField.finrank_top',hd] at h
    contradiction
  have hz0 : z ≠ 0 := fun h => hn (h.symm ▸ zero_mem _)
  have hz1 : z ≠ 1 := fun h => hn (h.symm ▸ one_mem _)
  have h2 : (2 : K) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (algebraMap (ZMod 2) K) (show (2 : ZMod 2) = 0 by decide)
  have : Finite K := Module.finite_of_finite (ZMod 2)
  let := Fintype.ofFinite K
  have hc : Fintype.card K = 4 := by
    rw [← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K := ZMod 2),hd,hq]
    decide
  have ht : z^3 = 1 := by simpa only [hc] using FiniteField.pow_card_sub_one_eq_one z hz0
  have hs : z^2 = z + 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hz1)
    linear_combination ht - (z^2 - 1)*h2
  let v : Fin 2 → K := ![1,z]
  have hv : LinearIndependent (ZMod 2) v := by
    rw [linearIndependent_fin2]
    refine ⟨hz0,fun a h => ?_⟩
    change a • z = (1 : K) at h
    have ha : a ≠ 0 := by intro e; rw [e, zero_smul] at h; exact zero_ne_one h
    have he : a = 1 := by exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) a ha
    rw [he,one_smul] at h
    exact hz1 h
  let H := basisOfLinearIndependentOfCardEqFinrank hv ((Fintype.card_fin 2).trans hd.symm)
  have he : ⇑H = v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let A := H.coord 0
  let B := H.coord 1
  let C := A+B
  have hx (x : K) : x = A x • (1 : K) + B x • z := by
    have e := (H.sum_repr x).symm
    rw [Fin.sum_univ_two,he] at e
    exact e
  have hA : A ≠ 0 := by intro h; have := DFunLike.congr_fun h (H 0); simp [A] at this
  have hB : B ≠ 0 := by intro h; have := DFunLike.congr_fun h (H 1); simp [B] at this
  have hAB : A ≠ B := by intro h; have := DFunLike.congr_fun h (H 0); simp [A,B] at this
  have hC : A+B ≠ 0 := by intro h; have := DFunLike.congr_fun h (H 0); simp [A,B] at this
  let w : Fin 6 → K := ![1,1,z,z,1+z,1+z]
  let f : Fin 6 → Fin 3 → K →ₗ[ZMod 2] ZMod 2 :=
    ![![A,A,A],![A,B,C],![B,A,C],![C,C,B],![B,C,B],![C,B,A]]
  have hp : 1+z ≠ 0 := by rw [add_comm,← hs]; exact pow_ne_zero _ hz0
  refine ⟨⟨w,f,binary_rows A B z hx hs ht⟩,three_aux one_ne_zero hz0 hz1.symm hp w 0 2 4
    rfl rfl rfl,fun i => ?_⟩
  fin_cases i
  · exact three_aux hA hB hAB hC (fun j => f j 0) 0 2 3 rfl rfl rfl
  · exact three_aux hA hB hAB hC (fun j => f j 1) 0 1 3 rfl rfl rfl
  · exact three_aux hA hB hAB hC (fun j => f j 2) 0 3 1 rfl rfl rfl

end QuadraticMultiplication
