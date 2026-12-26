module

public import QuadraticMultiplication.FormulaUniqueness
public import QuadraticMultiplication.Reconstruct
public import Mathlib.Data.Set.PowersetCard

/-!
# Classes of multiplication formulas at the linear bound

The data retain the actual generating plane in K, an unordered set of
points, and the shifts of all but the first input. The first shift is
determined by the product constraint.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication.Formula
open Module Finset

/-- The parameters for n+1 labelled inputs and s summands. -/
abbrev Parameters (F K : Type*) [Field F] [Field K] [Algebra F K] (n s : ℕ) :=
  (Σ W : GeneratingLine F K, Set.powersetCard (linePoints W.val) s) × (Fin n → Ray F K)

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {n s : ℕ}
    [FiniteDimensional F K]
    {D E : Formula F K (n+1) s} {P Q : Parameters F K n s}
    (hs : s = 1 + (n+1) * (finrank F K - 1))

/-- The output reciprocals are precisely the chosen points, and the
directions killing d−1 labels agree with the specified shifts. -/
def Represents (D : Formula F K (n+1) s) (P : Parameters F K n s) : Prop :=
  (∃ b : Fin s ↪ linePoints P.1.1.val,
    univ.map b = P.1.2.val ∧ ∀ j, ray F (D.node hs j) = (b j).val) ∧
  ∃ g : Fin (n+1) → Ray F K, (fun i => g i.succ) = P.2 ∧
    D.Matches (fun j => ray F (D.node hs j)) g

theorem represents_exists (D : Formula F K (n+1) s) (hn : 2 ≤ n+1) (hd : 2 ≤ finrank F K) :
    ∃ P, D.Represents hs P := by
  obtain ⟨g,hg⟩ := D.extract hs
  have hi := hg.injective hs hn hd
  have hl := Nat.mul_le_mul_right (finrank F K - 1) hn
  let j : Fin s := ⟨0,by omega⟩
  let k : Fin s := ⟨1,by omega⟩
  have hjk : j ≠ k := by intro h; have := congrArg Fin.val h; contradiction
  let V := Submodule.span F ({(D.node hs j : K), (D.node hs k : K)} : Set K)
  have hv : finrank F V = 2 := span_pair_units (hi.ne hjk)
  have hu := hg.collinear hs hn hd hjk
  let W : GeneratingLine F K := ⟨V, hv, hg.generates hs hn hd V hv hu⟩
  let b : Fin s ↪ linePoints W.val :=
    ⟨fun i => ⟨ray F (D.node hs i),D.node hs i,rfl,hu i⟩,
      fun _ _ h => hi (congrArg Subtype.val h)⟩
  let B : Set.powersetCard (linePoints W.val) s := ⟨univ.map b, by
    rw [Set.powersetCard.mem_iff, card_map, card_univ, Fintype.card_fin]⟩
  exact ⟨⟨⟨W,B⟩, fun i => g i.succ⟩, ⟨b,rfl,fun _ => rfl⟩,g,rfl,hg⟩

private theorem total {G : Type*} [CommGroup G] (a : Fin n → G) (r : G) :
    ∃ g : Fin (n+1) → G, (fun i => g i.succ) = a ∧ (∏ i, g i) * r = 1 := by
  refine ⟨Fin.cons ((∏ i, a i) * r)⁻¹ a, by simp, ?_⟩
  rw [Fin.prod_univ_succ]
  simp [mul_assoc]

theorem represents_surjective (P : Parameters F K n s) (hn : 2 ≤ n+1) (hd : 2 ≤ finrank F K) :
    ∃ D : Formula F K (n+1) s, D.Represents hs P := by
  obtain ⟨b,hb⟩ := Function.Embedding.exists_of_card_eq_finset
    (α := Fin s) (s := P.1.2.val) (by rw [Fintype.card_fin, Set.powersetCard.card_eq P.1.2])
  obtain ⟨g,hg,hp⟩ := total P.2 (∏ j, (b j).val)
  obtain ⟨D,hD⟩ := reconstruct hs hn hd P.1.1 b g
  have he := hD.reciprocal hs hp
  exact ⟨D,⟨b,hb,he⟩,g,hg, by simpa only [he] using hD⟩

private theorem same_shifts {G : Type*} [CommGroup G] {g h : Fin (n+1) → G}
    (ht : (fun i : Fin n => g i.succ) = fun i : Fin n => h i.succ)
    {r : G} (hp : (∏ i, g i) * r = 1) (hq : (∏ i, h i) * r = 1) : g = h := by
  have hh := mul_right_cancel (hp.trans hq.symm)
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ h,ht] at hh
  exact funext fun i => Fin.cases (mul_right_cancel hh) (fun j => congrFun ht j) i

private theorem align {A : Type*} (b c : Fin s ↪ A) (he : univ.map b = univ.map c) :
    ∃ σ : Equiv.Perm (Fin s), ∀ j, b (σ j) = c j := by
  have h (j) : ∃ i, b i = c j := by
    have : c j ∈ univ.map b := by rw [he]; exact mem_map.mpr ⟨j,mem_univ _,rfl⟩
    simpa using this
  choose σ hσ using h
  have hi : Function.Injective σ := by
    intro j k hjk
    exact c.injective ((hσ j).symm.trans (by rw [hjk,hσ]))
  exact ⟨Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨hi,rfl⟩), hσ⟩

theorem Represents.equivalent (h : D.Represents hs P) (k : E.Represents hs P) :
    D.Equivalent E := by
  obtain ⟨⟨b,hb,eb⟩,g,eg,hg⟩ := h
  obtain ⟨⟨c,hc,ec⟩,f,ef,hf⟩ := k
  obtain ⟨σ,hσ⟩ := align b c (hb.trans hc.symm)
  have he (j) : ray F (E.node hs j) = ray F (D.node hs (σ j)) := by rw [ec,eb,hσ]
  have hp := hf.normalized hs
  simp only [he] at hp
  rw [Equiv.prod_comp σ (fun i => ray F (D.node hs i))] at hp
  have hh := same_shifts (eg.trans ef.symm) (hg.normalized hs) hp
  apply hg.equivalent hs σ
  simpa only [he,hh] using hf

private theorem cancel {G : Type*} [CommGroup G] {x y z : G} (h : x * z = y * z) :
    x = y := mul_right_cancel h

omit [FiniteDimensional F K] in
private theorem plane_of_points (W : GeneratingLine F K) (b : Fin s ↪ linePoints W.val)
    (U : Fin s → Kˣ) (he : ∀ j, ray F (U j) = (b j).val) (j : Fin s) :
    (U j : K) ∈ W.val := by
  obtain ⟨u,hu,hw⟩ := (b j).property
  obtain ⟨t,ht⟩ := (ray_eq_iff F _ _).mp (hu.trans (he j).symm)
  rw [← ht]
  exact W.val.smul_mem t hw

private theorem sigma_eq {W V : GeneratingLine F K}
    {A : Set.powersetCard (linePoints W.val) s} {B : Set.powersetCard (linePoints V.val) s}
    (b : Fin s ↪ linePoints W.val) (c : Fin s ↪ linePoints V.val)
    (hb : univ.map b = A.val) (hc : univ.map c = B.val)
    (he : ∀ j, (b j).val = (c j).val) (hl : 2 ≤ s) :
    (⟨W,A⟩ : Σ L : GeneratingLine F K, Set.powersetCard (linePoints L.val) s) = ⟨V,B⟩ := by
  choose u hu using fun j => ray_surjective F K (b j).val
  let j : Fin s := ⟨0,by omega⟩
  let k : Fin s := ⟨1,by omega⟩
  have hne : ray F (u j) ≠ ray F (u k) := by
    rw [hu,hu]
    intro h
    have : j = k := b.injective (Subtype.ext h)
    have := congrArg Fin.val this
    contradiction
  have hw := plane_of_points W b u hu
  have hv := plane_of_points V c u (fun i => (hu i).trans (he i))
  have eqW : W = V := Subtype.ext
    ((span_eq_plane W.property.1 (hw j) (hw k) hne).symm.trans
      (span_eq_plane V.property.1 (hv j) (hv k) hne))
  subst V
  have eb : b = c := Function.Embedding.ext fun i => Subtype.ext (he i)
  rw [show A = B from Subtype.ext (hb.symm.trans (by rw [eb,hc]))]

theorem Represents.unique (h : D.Represents hs P) (k : E.Represents hs Q)
    (hd : 2 ≤ finrank F K) (he : D.Equivalent E) : P = Q := by
  obtain ⟨⟨b,hb,eb⟩,g,eg,hg⟩ := h
  obtain ⟨⟨c,hc,ec⟩,f,ef,hf⟩ := k
  obtain ⟨σ,hσ,hg'⟩ := he.transport hs hg
  have hl := Nat.mul_le_mul_right (finrank F K - 1) (show 1 ≤ n+1 by omega)
  rw [one_mul] at hl
  refine Prod.ext ?_ ?_
  · apply sigma_eq (b := σ.toEmbedding.trans b) (c := c) _ hc _ (by omega)
    · rw [← map_map,map_univ_of_surjective (show Function.Surjective σ.toEmbedding from σ.surjective),hb]
    · intro i
      exact (eb (σ i)).symm.trans ((hσ i).symm.trans (ec i))
  · rw [← eg,← ef]
    obtain ⟨S,_,hS⟩ := exists_subset_card_eq
      (show finrank F K - 1 ≤ (univ : Finset (Fin s)).card by rw [card_univ,Fintype.card_fin]; omega)
    funext i
    obtain ⟨x,hx,hx'⟩ := hf.exists_input i.succ hS
    have hx'' := (hg' _ _ hS x).mp hx
    simp only [hσ] at hx'
    exact cancel (hx''.symm.trans hx')

/-- Bijection from the quotient of multiplication formulas to the actual
generating plane, point subset, and free input shifts. -/
def classification (hn : 2 ≤ n+1) (hd : 2 ≤ finrank F K) :
    Quotient (classes F K (n+1) s) ≃ Parameters F K n s := by
  let p := fun D : Formula F K (n+1) s => (represents_exists hs D hn hd).choose
  have hp (D : Formula F K (n+1) s) : D.Represents hs (p D) :=
    (represents_exists hs D hn hd).choose_spec
  have hk : classes F K (n+1) s = Setoid.ker p := by
    ext D E
    change D.Equivalent E ↔ p D = p E
    exact ⟨fun e => (hp D).unique hs (hp E) hd e,
      fun h => (hp D).equivalent hs (by rw [h]; exact hp E)⟩
  rw [hk]
  apply Setoid.quotientKerEquivOfSurjective p
  intro P
  obtain ⟨D,hD⟩ := represents_surjective hs P hn hd
  exact ⟨D,(hp D).unique hs hD hd ((classes F K (n+1) s).refl D)⟩

end QuadraticMultiplication.Formula
