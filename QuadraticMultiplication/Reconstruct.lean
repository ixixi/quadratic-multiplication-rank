module

public import QuadraticMultiplication.LineInterpolation

/-!
# From an arbitrary generating line to a multiplication formula

Choose coordinates on the line and representatives for the points and
shifts. The chart at a node gives the corresponding factor on every input.
The product of the prescribed shifts can be arbitrary here. Its
normalization is needed only to identify the reciprocal outputs.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication.Formula
open Module Polynomial Finset

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {n s : ℕ}

open scoped Classical in
private theorem test_factor (a b r t : F) :
    chart a b 1 (C r + C t * X) = 0 ↔ if b = 0 then t = 0 else r = t * (a / b) := by
  classical
  by_cases h : b = 0
  · simp [chart,h,coeff_add,coeff_C]
  simp only [chart,ite_eq_right h,leval_apply,eval_add,eval_C,eval_mul,eval_X,neg_div,mul_neg,
    ← sub_eq_add_neg,sub_eq_zero]

private theorem factors (e f : Kˣ) (u : Fin s → Kˣ)
    (hu : ∀ j, (u j : K) ∈ Submodule.span F ({(e : K), (f : K)} : Set K))
    (hi : Function.Injective (fun j => ray F (u j))) :
    ∃ (a b : Fin s → F) (L : Fin s → F[X]),
      (∀ j, (L j).natDegree ≤ 1) ∧
      (∀ j, aeval ((f : K) / (e : K)) (L j) = (u j : K) / (e : K)) ∧
      ∀ j k, chart (a j) (b j) 1 (L k) = 0 ↔ j = k := by
  choose a b h using fun j => Submodule.mem_span_pair.mp (hu j)
  refine ⟨a,b,fun j => C (a j) + C (b j) * X, fun j => ?_, fun j => ?_, fun j k => ?_⟩
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    · exact natDegree_mul_le.trans (by simp)
  · rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, ← h j, add_div, smul_div_assoc,
      smul_div_assoc, div_self e.ne_zero, Algebra.smul_def, mul_one, Algebra.smul_def]
  · rw [test_factor]
    constructor
    · intro hh
      apply hi
      apply (ray_eq_iff F _ _).mpr
      by_cases hb : b j = 0
      · rw [ite_eq_left hb] at hh
        have ha : a j ≠ 0 := by
          intro ha
          exact (u j).ne_zero (by rw [← h j, ha,hb,zero_smul,zero_smul,add_zero])
        exact ⟨a k / a j, by rw [← h j, ← h k,hb,hh,zero_smul,add_zero,add_zero,smul_smul,
          div_mul_cancel₀ _ ha]⟩
      rw [ite_eq_right hb] at hh
      refine ⟨b k / b j, ?_⟩
      rw [← h j,← h k,smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ hb,hh,
        div_mul_eq_mul_div,mul_div_assoc]
    · rintro rfl
      split
      · assumption
      · exact (mul_div_cancel₀ _ ‹b j ≠ 0›).symm

variable [FiniteDimensional F K]

private theorem cancel {G : Type*} [CommGroup G] {a b c : G} (hc : a * c = b * c) :
    a = b := mul_right_cancel hc

private theorem matches_of_inputs (D : Formula F K n s)
    (hs : s = 1 + n * (finrank F K - 1)) (hn : 2 ≤ n)
    (u : Fin s → Kˣ) (c : Fin n → Kˣ)
    (hz : ∀ i (S : Finset (Fin s)), S.card = finrank F K - 1 →
      ∀ j ∈ S, D.form j i ((c i : K) * ∏ k ∈ S, (u k : K)) = 0) :
    D.Matches (fun j => ray F (u j)) (fun i => ray F (c i)) := by
  intro i S hS x
  let y := c i * ∏ k ∈ S, u k
  have hy (j) (hj : j ∈ S) : D.form j i y = 0 := by
    change D.form j i (Units.coeHom K (c i * ∏ k ∈ S, u k)) = _
    rw [map_mul,map_prod]
    exact hz i S hS _ hj
  rw [← map_prod, ← map_mul]
  constructor
  · intro hx
    have hd : 0 < finrank F K := finrank_pos
    have hl := Nat.mul_le_mul_right (finrank F K - 1) hn
    obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < (univ : Finset (Fin s)).card by rw [card_univ,Fintype.card_fin]; omega)
    obtain ⟨r,hr⟩ := D.reserve hs i (T := insert j S) (by
      rw [card_insert_of_notMem hj]; omega)
    have h := hr j (mem_insert_self _ _)
    rw [erase_insert hj] at h
    have eq := (h x hx).trans (h y hy).symm
    exact cancel eq
  · intro he j hj
    obtain ⟨a,ha⟩ := (ray_eq_iff F y x).mp he.symm
    rw [← ha, map_smul, hy j hj, smul_zero]

private theorem construct (hs : s = 1 + n * (finrank F K - 1)) (hn : 2 ≤ n)
    (u : Fin s → Kˣ) (c : Fin n → Kˣ) (θ : K) (e : Kˣ)
    (ht : IntermediateField.adjoin F ({θ} : Set K) = ⊤)
    (a b : Fin s → F) (L : Fin s → F[X])
    (hL : ∀ j, (L j).natDegree ≤ 1) (he : ∀ j, aeval θ (L j) = (u j : K) / (e : K))
    (hδ : ∀ j k, chart (a j) (b j) 1 (L k) = 0 ↔ j = k) :
    ∃ D : Formula F K n s, D.Matches (fun j => ray F (u j)) (fun i => ray F (c i)) := by
  let m := finrank F K - 1
  have hm : s - 1 = n*m := by unfold m; omega
  obtain ⟨P,hP,hP'⟩ := coordinates ht
  let r := fun i => (c i : K) * (e : K)^m
  have hr (i) : r i ≠ 0 := mul_ne_zero (c i).ne_zero (pow_ne_zero _ e.ne_zero)
  let A := fun i => P.comp (LinearMap.mul F K (r i)⁻¹)
  let E := fun j => chart (a j) (b j)
  let f := fun j i => (E j m).comp (A i)
  let Q := fun j => ∏ k ∈ univ.erase j, L k
  let v := fun j => (E j (s-1) (Q j))⁻¹ • ((∏ i, r i) * aeval θ (Q j))
  have h (x : Fin n → K) : (∏ i, x i) = ∑ j, (∏ i, f j i (x i)) • v j := by
    let Y := fun i => A i (x i)
    have hy (i) : (Y i).natDegree ≤ m := (hP _).1
    have hx : (∏ i, x i) = (∏ i, r i) * aeval θ (∏ i, Y i) := by
      rw [map_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      change x i = r i * aeval θ (P ((r i)⁻¹ * x i))
      rw [(hP _).2, mul_inv_cancel_left₀ (hr _)]
    have hd : (∏ i, Y i).natDegree ≤ s - 1 := by
      simpa only [hm,card_univ,Fintype.card_fin] using product_degree univ Y m (fun i _ => hy i)
    rw [hx, interpolate a b L hL hδ (by omega) _ hd, map_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have ev := chart_prod (a j) (b j) univ Y m (fun i _ => hy i)
    rw [card_univ,Fintype.card_fin,← hm] at ev
    rw [ev,map_smul,mul_smul_comm,div_eq_mul_inv,mul_smul]
    rfl
  refine ⟨⟨v,f,h⟩, matches_of_inputs _ hs hn u c (fun i S hS j hj => ?_)⟩
  have heval : (r i)⁻¹ * ((c i : K) * ∏ k ∈ S, (u k : K)) = aeval θ (∏ k ∈ S, L k) := by
    rw [map_prod]
    simp only [he, prod_div_distrib,prod_const,hS]
    rw [← div_eq_inv_mul, show r i = _ from rfl, mul_div_mul_left _ _ (c i).ne_zero]
  have hdeg  := product_degree S L 1 (fun j _ => hL j)
  rw [hS,mul_one] at hdeg
  change E j m (P ((r i)⁻¹ * ((c i : K) * ∏ k ∈ S, (u k : K)))) = _
  rw [heval,hP' _ hdeg]
  have ev := chart_prod (a j) (b j) S L 1 (fun k _ => hL k)
  rw [mul_one,hS] at ev
  exact ev.trans (prod_eq_zero hj ((hδ j j).mpr rfl))

/-- Any distinct points of a generating line and any input shifts can
be realized, including over infinite and imperfect fields. -/
theorem reconstruct (hs : s = 1 + n * (finrank F K - 1)) (hn : 2 ≤ n) (hd : 2 ≤ finrank F K)
    (W : GeneratingLine F K) (b : Fin s ↪ linePoints W.val) (g : Fin n → Ray F K) :
    ∃ D : Formula F K n s, D.Matches (fun j => (b j).val) g := by
  choose u hu hu' using fun j => (b j).property
  choose c hc using fun i => ray_surjective F K (g i)
  have hi : Function.Injective (fun j => ray F (u j)) := by
    intro j k e
    apply b.injective
    exact Subtype.ext ((hu j).symm.trans (e.trans (hu k)))
  have hl := Nat.mul_le_mul_right (finrank F K - 1) hn
  let j : Fin s := ⟨0,by omega⟩
  let k : Fin s := ⟨1,by omega⟩
  have hne := hi.ne (show j ≠ k by intro h; have := congrArg Fin.val h; contradiction)
  have hw := span_eq_plane W.property.1 (hu' j) (hu' k) hne
  have ht := W.property.2 _ _ (hu' j) (hu' k) hne
  obtain ⟨a,d,L,hL,he,hδ⟩ := factors (u j) (u k) u (by rw [hw]; exact hu') hi
  simpa only [hu,hc] using construct hs hn u c _ (u j) ht a d L hL he hδ

end QuadraticMultiplication.Formula
