module

public import QuadraticMultiplication.FormulaDual
public import QuadraticMultiplication.Doubling
public import QuadraticMultiplication.Arcs

/-!
# A two-direction axis at the doubling step

Keep the axes labelled, including the axis pairing with the output.
On any axis with two kernel directions, the rows split into two
independent shortest formulas at the interpolation threshold.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module Finset

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {l : K →ₗ[F] F} {n : ℕ}

/-- Kernel directions occurring in one labelled column. -/
def columnRays {t s : ℕ} (D : ScalarFormula l t s) (i : Fin t) : Set (Ray F K) :=
  Set.range fun j => kernelRay (D.val j i)

/-- A scalar class with a representative using exactly two directions on some axis. -/
def twoDirectionClasses (l : K →ₗ[F] F) (n : ℕ) :=
  { c : Quotient (scalarClasses l (n+1) (2*n)) //
    ∃ D : ScalarFormula l (n+1) (2*n), Quotient.mk (scalarClasses l (n+1) (2*n)) D = c ∧
      ∃ i, (columnRays D i).ncard = 2 }

namespace TwoDirections

/-- An unordered pair of kernel directions in the extension. -/
abbrev Labels (F K : Type*) [Field F] [Field K] [Algebra F K] :=
  ↥(Set.powersetCard (Ray F K) 2)

variable (B : Labels F K)

/-- Fix an ordering for each unordered pair. -/
def order : Fin 2 ≃ B.val :=
  (Fintype.equivFinOfCardEq (show Fintype.card B.val = 2 from
    (Fintype.card_coe _).trans B.property)).symm

/-- Choose a nonzero representative of each of the two directions. -/
def point (k : Fin 2) : Kˣ :=
  (ray_surjective F K (order B k).val).choose

private theorem point_ray (k : Fin 2) : ray F (point B k) = (order B k).val :=
  (ray_surjective F K (order B k).val).choose_spec

private theorem distinct : ray F (point B 0) ≠ ray F (point B 1) := by
  rw [point_ray,point_ray]
  exact fun h => zero_ne_one ((order B).injective (Subtype.ext h))

variable (hd : finrank F K = 2)

private def coordinates (hd : finrank F K = 2) :
    Basis (Fin 2) F K := by
  let v := fun k => (point B k : K)
  have h : LinearIndependent F v := by
    rw [linearIndependent_fin2]
    refine ⟨(point B 1).ne_zero,fun c hc => ?_⟩
    exact distinct B (((ray_eq_iff F _ _).mpr ⟨c,hc⟩).symm)
  exact basisOfLinearIndependentOfCardEqFinrank h ((Fintype.card_fin _).trans hd.symm)

private def weight (hd : finrank F K = 2) (k : Fin 2) : K →ₗ[F] F :=
  (coordinates B hd).coord k

private theorem delta (k m : Fin 2) :
    weight B hd k (point B m) = if k=m then 1 else 0 := by
  have hv : ⇑(coordinates B hd) = fun i => (point B i : K) :=
    by unfold coordinates; rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  rw [show (point B m : K) = coordinates B hd m from congrFun hv.symm m]
  simp [weight,eq_comm,Finsupp.single_apply]

private theorem weight_ne (k : Fin 2) : weight B hd k ≠ 0 := by
  intro h
  have t := delta B hd k k
  simp [h] at t

private theorem weight_ray [FiniteDimensional F K] {m k : Fin 2} (hne : k ≠ m) :
    kernelRay (weight B hd k) = (order B m).val := by
  rw [← point_ray]
  exact ((eval_eq_zero_iff (weight_ne B hd k) hd _).mp (by simp only [delta,hne,↓reduceIte])).symm

private abbrev GroupFormula (l : K →ₗ[F] F) (n : ℕ) :=
  (k : Fin 2) → SquareDecomposition (pair l (point B k)) n

private abbrev Rot (i : Fin (n+1)) := Equiv.swap i 0

private def row (hd : finrank F K = 2) (i : Fin (n+1)) (G : GroupFormula B l n)
    (j : Fin (2*n)) (a : Fin (n+1)) : K →ₗ[F] F :=
  let p := finProdFinEquiv.symm j
  Fin.cons (α := fun _ => K →ₗ[F] F) (weight B hd p.1) ((G p.1).val p.2) (Rot i a)

private theorem row_eval (i : Fin (n+1)) (G : GroupFormula B l n)
    (k : Fin 2) (j : Fin n) (a : Fin (n+1)) :
    row B hd i G (finProdFinEquiv (k,j)) (Rot i a) =
      Fin.cons (α := fun _ => K →ₗ[F] F) (weight B hd k) ((G k).val j) a := by
  unfold row
  rw [Equiv.symm_apply_apply]
  simp only [Rot,Equiv.swap_apply_self]

private theorem interpolate (y : K) :
    (∑ k, (weight B hd k y) • (point B k : K)) = y := by
  have hv : ⇑(coordinates B hd) = fun i => (point B i : K) :=
    by unfold coordinates; rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  have hh := (coordinates B hd).sum_repr y
  conv at hh => lhs; arg 2; ext i; arg 2; rw [congrFun hv i]
  exact hh

private def glue (hd : finrank F K = 2) (i : Fin (n+1)) (G : GroupFormula B l n) :
    ScalarFormula l (n+1) (2*n) := by
  refine ⟨row B hd i G,fun x => ?_⟩
  let y := fun a => x (Rot i a)
  rw [← Equiv.prod_comp (Rot i) x, Fin.prod_univ_succ, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  change l (y 0 * (∏ a : Fin n, y a.succ)) = _
  conv_lhs => rw [← interpolate B hd (y 0)]
  rw [sum_mul,map_sum]
  apply sum_congr rfl
  intro k _
  rw [smul_mul_assoc,map_smul,← pair_apply,(G k).property,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← Equiv.prod_comp (Rot i)]
  simp only [row_eval,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,y]

private theorem glue_apply (i : Fin (n+1)) (G : GroupFormula B l n) (k : Fin 2) (j : Fin n) :
    (glue B hd i G).val (finProdFinEquiv (k,j)) i = weight B hd k := by
  simpa only [glue,Rot,Equiv.swap_apply_right,Fin.cons_zero] using
    (row_eval B hd i G k j 0)

private theorem glue_tail (i : Fin (n+1)) (G : GroupFormula B l n)
    (k : Fin 2) (j a : Fin n) :
    (glue B hd i G).val (finProdFinEquiv (k,j)) (Rot i a.succ) = (G k).val j a :=
  row_eval B hd i G k j _

variable [FiniteDimensional F K]

include hd in
theorem invariant {t s : ℕ} {D E : ScalarFormula l t s}
    (h : (scalarClasses l t s).r D E) (i : Fin t) : columnRays D i = columnRays E i := by
  obtain ⟨σ,hr⟩ := h
  have e (j) : kernelRay (D.val (σ j) i) = kernelRay (E.val j i) := by
    obtain ⟨u,_,hu⟩ := hr j
    by_cases hz : D.val (σ j) i = 0
    · rw [hu,hz,smul_zero]
    have hn : E.val j i ≠ 0 := by
      rw [hu]
      exact smul_ne_zero (u i).ne_zero hz
    exact (kernelRay_eq_iff hz hn hd).mpr ⟨u i,hu i⟩
  exact Set.ext fun x => by
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨σ.symm k,by simp only; rw [← e,σ.apply_symm_apply]⟩
    · rintro ⟨k,rfl⟩
      exact ⟨σ k,e k⟩

private theorem glued_labels (i : Fin (n+1)) (G : GroupFormula B l n) (hn : 0 < n) :
    columnRays (glue B hd i G) i = ↑B.val := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨⟨k,r⟩,rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨m,hm⟩ := exists_ne k
    simp only; rw [glue_apply,weight_ray B hd (Ne.symm hm)]
    exact (order B m).property
  · intro hx
    obtain ⟨m,he⟩ := (order B).surjective ⟨x,hx⟩
    obtain ⟨k,hk⟩ := exists_ne m
    exact ⟨finProdFinEquiv (k,⟨0,hn⟩),by simp only; rw [glue_apply,weight_ray B hd hk,he]⟩

private theorem other_labels (hl : l ≠ 0) (i : Fin (n+1)) (G : GroupFormula B l n)
    (hn : 2 ≤ n) (a : Fin (n+1)) (ha : a ≠ i) :
    n ≤ (columnRays (glue B hd i G) a).ncard := by
  obtain ⟨v,hv⟩ := Fin.exists_succ_eq_of_ne_zero
    (show Rot i a ≠ 0 from fun h => ha ((Rot i).injective (h.trans (Equiv.swap_apply_left _ _).symm)))
  have hv' : Rot i v.succ = a := by rw [hv,Rot,Equiv.swap_apply_self]
  have hinj := (kernel_pattern (pair_ne_zero hl (point B 0).ne_zero) hd hn (G 0).property).1 v
  have hsub : Set.range (fun j => kernelRay ((G 0).val j v)) ⊆
      columnRays (glue B hd i G) a := by
    rintro _ ⟨j,rfl⟩
    exact ⟨finProdFinEquiv (0,j),by simp only; rw [← hv',glue_tail]⟩
  have ht := Set.ncard_le_ncard hsub (Set.finite_range _)
  rwa [Set.ncard_range_of_injective hinj,Nat.card_fin] at ht

variable [Finite F] (hl : l ≠ 0)

include hd hl in
/-- At doubling, two kernel directions on an axis force equal groups.
The two nonzero substitutions from those directions have disjoint supports. -/
theorem partition (D : ScalarFormula l (Nat.card F+2) (2*(Nat.card F+1)))
    (i : Fin (Nat.card F+2)) (hb : columnRays D i = ↑B.val) :
    ∃ e : Fin 2 × Fin (Nat.card F+1) ≃ Fin (2*(Nat.card F+1)),
      ∀ k j m, D.val (e (k,j)) i (point B m) ≠ 0 ↔ k=m := by
  classical
  let n := Nat.card F+1
  let S := fun k : Fin 2 => {j | D.val j i (point B k) ≠ 0}
  have hs (k : Fin 2) : n ≤ (S k).ncard := by
    have h := rank_le_axis_support hl D.property i (point B k).ne_zero
    rw [(rank_eq_arity_iff hl hd _).mpr le_rfl] at h
    exact h
  have uniq (j) (k m) (h : j ∈ S k) (h' : j ∈ S m) : k=m := by
    have hh : kernelRay (D.val j i) ∈ B.val := by
      change _ ∈ (↑B.val : Set (Ray F K))
      rw [← hb]
      exact ⟨j,rfl⟩
    obtain ⟨a,ha⟩ := (order B).surjective ⟨_,hh⟩
    have nz : D.val j i ≠ 0 := by
      intro he
      exact h (by rw [he]; rfl)
    have hz : D.val j i (point B a) = 0 :=
      (eval_eq_zero_iff nz hd _).mpr (by rw [point_ray,ha])
    have hk : k ≠ a := fun e => h (e.symm ▸ hz)
    have hm : m ≠ a := fun e => h' (e.symm ▸ hz)
    omega
  have hc (k : Fin 2) : Nat.card (S k) = n := by
    obtain ⟨m,hm⟩ := exists_ne k
    have hsub : S m ⊆ (S k)ᶜ := fun j h h' => hm (uniq j m k h h')
    have he := Set.ncard_le_ncard hsub
    have ht := Set.ncard_add_ncard_compl (S k)
    rw [Nat.card_fin] at ht
    change (S k).ncard = n
    have h1 := hs k
    have h2 := hs m
    dsimp [n] at *
    omega
  let g := fun k => (Finite.equivFinOfCardEq (hc k)).symm
  let f := fun p : Fin 2 × Fin n => (g p.1 p.2).val
  have hi : Function.Injective f := by
    rintro ⟨k,j⟩ ⟨m,r⟩ h
    change (g k j).val = (g m r).val at h
    have he := uniq _ k m (g k j).property (h.symm ▸ (g m r).property)
    subst m
    rw [(g k).injective (Subtype.ext h)]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi,by simp [n]⟩)
  refine ⟨e,fun k j m => ⟨fun h => uniq _ k m (g k j).property h,?_⟩⟩
  rintro rfl
  exact (g k j).property

omit [Finite F] [FiniteDimensional F K] in
private theorem relation (i : Fin (n+1)) (G : GroupFormula B l n)
    (D : ScalarFormula l (n+1) (2*n)) (e : Fin 2 × Fin n ≃ Fin (2*n))
    (rel : ∀ k j, ∃ c : Fin n → Fˣ,
      weight B hd k = ((∏ a, c a)⁻¹ : Fˣ).val • D.val (e (k,j)) i ∧
      ∀ a, (G k).val j a = (c a : F) • D.val (e (k,j)) (Rot i a.succ)) :
    (scalarClasses l (n+1) (2*n)).r D (glue B hd i G) := by
  refine ⟨finProdFinEquiv.symm.trans e,fun r => ?_⟩
  obtain ⟨⟨k,j⟩,rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨c,h0,hc⟩ := rel k j
  let u : Fin (n+1) → Fˣ := Fin.cons (∏ a, c a)⁻¹ c
  refine ⟨u ∘ Rot i,?_,fun a => ?_⟩
  · rw [Function.comp_def,Equiv.prod_comp,Fin.prod_univ_succ]
    simp only [u,Fin.cons_zero,Fin.cons_succ,inv_mul_cancel]
  · obtain ⟨a,rfl⟩ := (Rot i).surjective a
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,Function.comp_apply]
    rw [show (Rot i) ((Rot i) a) = a from Equiv.swap_apply_self _ _ _]
    cases a using Fin.cases with
    | zero =>
      rw [show Rot i 0 = i from Equiv.swap_apply_right _ _,glue_apply]
      exact h0
    | succ a =>
      rw [glue_tail]
      exact hc a

omit [Finite F] [FiniteDimensional F K] in
private theorem glue_congr (i : Fin (n+1)) (G H : GroupFormula B l n)
    (h : ∀ k, (decompositionSetoid (pair l (point B k)) n).r (G k) (H k)) :
    (scalarClasses l (n+1) (2*n)).r (glue B hd i G) (glue B hd i H) := by
  choose σ hσ using h
  let p : Fin 2 × Fin n ≃ Fin 2 × Fin n :=
    ⟨fun z => (z.1,σ z.1 z.2), fun z => (z.1,(σ z.1).symm z.2),
     fun z => by simp, fun z => by simp⟩
  apply relation B hd i H _ (p.trans finProdFinEquiv)
  intro k j
  obtain ⟨c,hp,he⟩ := hσ k j
  change ∃ c : Fin n → Fˣ,
    weight B hd k = ((∏ a, c a)⁻¹ : Fˣ).val •
      (glue B hd i G).val (finProdFinEquiv (k,σ k j)) i ∧ _
  refine ⟨c,?_,fun a => ?_⟩
  · rw [hp,inv_one,Units.val_one,one_smul,glue_apply]
  · change (H k).val j a = (c a : F) •
      (glue B hd i G).val (finProdFinEquiv (k,σ k j)) (Rot i a.succ)
    rw [glue_tail]
    exact he a

omit [Finite F] [FiniteDimensional F K] in
private theorem glue_inj (i : Fin (n+1)) (G H : GroupFormula B l n)
    (h : (scalarClasses l (n+1) (2*n)).r (glue B hd i G) (glue B hd i H)) (k) :
    (decompositionSetoid (pair l (point B k)) n).r (G k) (H k) := by
  obtain ⟨σ,hσ⟩ := h
  have eo (j : Fin n) : ∃ r : Fin n, σ (finProdFinEquiv (k,j)) = finProdFinEquiv (k,r) := by
    obtain ⟨⟨m,r⟩,hr⟩ := finProdFinEquiv.surjective (σ (finProdFinEquiv (k,j)))
    obtain ⟨u,_,hu⟩ := hσ (finProdFinEquiv (k,j))
    have hv := hu i
    rw [← hr,glue_apply,glue_apply] at hv
    have hm : m=k := by
      by_contra hn
      have ht := DFunLike.congr_fun hv (point B k : K)
      simp [LinearMap.smul_apply,delta,hn] at ht
    subst m
    exact ⟨r,hr.symm⟩
  choose r hr using eo
  have hi : Function.Injective r := by
    intro a b h
    have he : σ (finProdFinEquiv (k,a)) = σ (finProdFinEquiv (k,b)) := by
      rw [hr,hr,h]
    exact congrArg Prod.snd (finProdFinEquiv.injective (σ.injective he))
  refine ⟨Equiv.ofBijective r (Finite.injective_iff_bijective.mp hi),fun j => ?_⟩
  obtain ⟨u,hp,hu⟩ := hσ (finProdFinEquiv (k,j))
  have hv := hu i
  rw [hr,glue_apply,glue_apply] at hv
  have ht := DFunLike.congr_fun hv (point B k : K)
  have h1 : u i = 1 := by
    apply Units.ext
    simpa [LinearMap.smul_apply,delta] using ht.symm
  refine ⟨fun a => u (Rot i a.succ),?_,fun a => ?_⟩
  · rw [← Equiv.prod_comp (Rot i) u,Fin.prod_univ_succ,
      show Rot i 0 = i from Equiv.swap_apply_right _ _,h1,one_mul] at hp
    exact hp
  · have he := hu (Rot i a.succ)
    rw [hr,glue_tail,glue_tail] at he
    exact he

omit [Finite F] [FiniteDimensional F K] in
private theorem slice (D : ScalarFormula l (n+1) (2*n))
    (i : Fin (n+1)) (e : Fin 2 × Fin n ≃ Fin (2*n))
    (he : ∀ k j m, D.val (e (k,j)) i (point B m) ≠ 0 ↔ k=m)
    (k : Fin 2) (x : Fin n → K) :
    pair l (point B k) (∏ a, x a) =
      ∑ j, D.val (e (k,j)) i (point B k) *
        ∏ a, D.val (e (k,j)) (Rot i a.succ) (x a) := by
  let y : Fin (n+1) → K := Fin.cons (point B k : K) x
  have h := D.property (y ∘ Rot i)
  rw [Function.comp_def,Equiv.prod_comp,Fin.prod_univ_succ,← e.sum_comp,
    Fintype.sum_prod_type] at h
  rw [pair_apply]
  refine h.trans ?_
  rw [sum_eq_single k]
  · apply sum_congr rfl
    intro j _
    rw [← Equiv.prod_comp (Rot i),Fin.prod_univ_succ]
    simp only [Rot,Equiv.swap_apply_self,Equiv.swap_apply_left,Equiv.swap_apply_right,y,Fin.cons_zero,Fin.cons_succ]
  · intro m _ hm
    refine sum_eq_zero fun j _ => prod_eq_zero (mem_univ i) ?_
    have hz : D.val (e (m,j)) i (point B k) = 0 :=
      Classical.byContradiction fun hn => hm ((he m j k).mp hn)
    simpa only [Rot,Equiv.swap_apply_left,y,Fin.cons_zero] using hz
  · simp

include hd hl in
private theorem decompose (D : ScalarFormula l (Nat.card F+2) (2*(Nat.card F+1)))
    (i : Fin (Nat.card F+2)) (hb : columnRays D i = ↑B.val) :
    ∃ G : GroupFormula B l (Nat.card F+1),
      (scalarClasses l _ _).r D (glue B hd i G) := by
  classical
  obtain ⟨e,he⟩ := partition B hd hl D i hb
  let u := fun k j => Units.mk0 (D.val (e (k,j)) i (point B k)) ((he k j k).mpr rfl)
  let c := fun k j (a : Fin (Nat.card F+1)) => if a = 0 then u k j else 1
  have hc (k j) : ∏ a, c k j a = u k j := by
    simp [c]
  let g := fun k j a => (c k j a : F) • D.val (e (k,j)) (Rot i a.succ)
  have hg (k) : ∀ x : Fin (Nat.card F+1) → K, pair l (point B k) (∏ a, x a) =
      ∑ j, ∏ a, g k j a (x a) := by
    intro x
    rw [slice B D i e he]
    apply sum_congr rfl
    intro j _
    simp only [g,LinearMap.smul_apply,smul_eq_mul,prod_mul_distrib,← Units.coe_prod,hc]
    rfl
  let G : GroupFormula B l (Nat.card F+1) := fun k => ⟨g k,hg k⟩
  refine ⟨G,relation B hd i G D e (fun k j => ⟨c k j,?_,fun _ => rfl⟩)⟩
  rw [hc]
  have ht (m) : weight B hd k (point B m) =
      (((u k j)⁻¹ : Fˣ).val • D.val (e (k,j)) i) (point B m) := by
    rw [delta,LinearMap.smul_apply,smul_eq_mul]
    by_cases hm : k=m
    · subst m
      simp only [↓reduceIte]
      change 1 = ((u k j)⁻¹ : Fˣ).val * (u k j).val
      rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
    · have hz : D.val (e (k,j)) i (point B m) = 0 := by
        by_contra hn
        exact hm ((he k j m).mp hn)
      simp [hm,hz]
  exact linear_eq_of_two_rays hd (distinct B) (ht 0) (ht 1)

/-- For each fixed axis and unordered pair, make two independent choices of
threshold classes. We fix an enumeration and representatives of each pair. -/
abbrev Choices (l : K →ₗ[F] F) (n : ℕ) :=
  (k : Fin 2) → Quotient (decompositionSetoid (pair l (point B k)) n)

/-- A labelled axis with its pair and its two constituent classes. -/
abbrev Parameters (l : K →ₗ[F] F) (n : ℕ) :=
  Fin (n+1) × (Σ B : Labels F K, Choices B l n)

private def send (hd : finrank F K = 2) (hn : 0 < n)
    (P : Parameters l n) : twoDirectionClasses l n := by
  rcases P with ⟨i,B,C⟩
  let G : GroupFormula B l n := fun k => Quotient.out (C k)
  refine ⟨Quotient.mk (scalarClasses l _ _) (glue B hd i G),_,rfl,i,?_⟩
  rw [glued_labels B hd i G hn,Set.ncard_coe_finset]
  exact B.property

omit [Finite F] in
include hd hl in
private theorem unique_axis (hn : 2 < n)
    {i a : Fin (n+1)} {B C : Labels F K}
    (G : GroupFormula B l n) (H : GroupFormula C l n)
    (h : (scalarClasses l _ _).r (glue B hd i G) (glue C hd a H)) :
    i = a ∧ B = C := by
  have hx := (invariant hd h a).trans (glued_labels C hd a H (by omega))
  have he : i = a := by
    by_contra hn'
    have hb := other_labels B hd hl i G hn.le a (Ne.symm hn')
    rw [hx,Set.ncard_coe_finset] at hb
    exact hn.not_ge (hb.trans (le_of_eq C.property))
  subst a
  rw [glued_labels B hd i G (by omega)] at hx
  exact ⟨rfl,Subtype.ext (Finset.coe_injective hx)⟩

include hd hl in
omit [Finite F] in
private theorem send_injective (hn : 2 < n) :
    Function.Injective (send (l := l) hd (show 0 < n by omega)) := by
  rintro ⟨i,B,C⟩ ⟨a,D,E⟩ h
  have he := Quotient.exact (congrArg Subtype.val h)
  obtain ⟨rfl,rfl⟩ := unique_axis hd hl hn
    (fun k => Quotient.out (C k)) (fun k => Quotient.out (E k)) he
  have hh : C = E := by
    funext k
    rw [← Quotient.out_eq (C k), ← Quotient.out_eq (E k)]
    exact Quotient.sound (glue_inj B hd i (fun k => Quotient.out (C k))
      (fun k => Quotient.out (E k)) he k)
  rw [hh]

include hd hl in
private theorem send_surjective :
    Function.Surjective (send (l := l) hd (Nat.succ_pos (Nat.card F))) := by
  classical
  rintro ⟨c,D,he,i,hi⟩
  have hf := Set.finite_range (fun j => kernelRay (D.val j i))
  let B : Labels F K := ⟨hf.toFinset, (Set.ncard_eq_toFinset_card _ hf).symm.trans hi⟩
  have hb : columnRays D i = ↑B.val := by
    ext x
    exact (hf.mem_toFinset).symm
  obtain ⟨G,hG⟩ := decompose B hd hl D i hb
  let C : Choices B l (Nat.card F+1) := fun k => Quotient.mk _ (G k)
  refine ⟨⟨i,B,C⟩,Subtype.ext ?_⟩
  refine Eq.trans ?_ he
  symm
  apply Quotient.sound
  exact (scalarClasses l _ _).iseqv.trans hG (glue_congr B hd i G
    (fun k => Quotient.out (C k)) fun k => Quotient.exact (Quotient.out_eq (C k)).symm)

/-- The two-direction locus is exactly the disjoint union over labelled axes
and unordered pairs, with two threshold choices in each fiber. -/
theorem classification (hd : finrank F K = 2) (hl : l ≠ 0) :
    Nonempty (twoDirectionClasses l (Nat.card F+1) ≃ Parameters l (Nat.card F+1)) :=
  ⟨(Equiv.ofBijective _ ⟨send_injective hd hl
    (by have := Finite.one_lt_card (α := F); omega),send_surjective hd hl⟩).symm⟩

include hd hl in
/-- If two kernel directions occur at one axis, every other axis uses all
q+1 directions. This singles out the chosen axis without labelling it in advance. -/
theorem other_columns (D : ScalarFormula l (Nat.card F+2) (2*(Nat.card F+1)))
    (i : Fin (Nat.card F+2)) (hi : (columnRays D i).ncard = 2)
    (a : Fin (Nat.card F+2)) (ha : a ≠ i) :
    (columnRays D a).ncard = Nat.card F+1 := by
  classical
  have hf := Set.finite_range (fun j => kernelRay (D.val j i))
  let B : Labels F K := ⟨hf.toFinset, (Set.ncard_eq_toFinset_card _ hf).symm.trans hi⟩
  have hb : columnRays D i = ↑B.val := by
    ext x
    exact (hf.mem_toFinset).symm
  obtain ⟨G,hG⟩ := decompose B hd hl D i hb
  rw [invariant hd hG]
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have : Finite K := Module.finite_of_finite F
  refine le_antisymm ?_ (other_labels B hd hl i G (by omega) a ha)
  exact (Set.ncard_le_card _).trans (le_of_eq (card_ray hd))

include hd hl in
private theorem card_choices : Nat.card (Choices B l (Nat.card F+1)) =
    (Nat.card F+1)^(2*Nat.card F-2) := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have ht : 2 ≤ Nat.card F+1 := by omega
  rw [Choices,Nat.card_pi,Fin.prod_univ_two,
    card_decompositions (pair_ne_zero hl (point B 0).ne_zero) hd ht,
    card_decompositions (pair_ne_zero hl (point B 1).ne_zero) hd ht,
    Nat.choose_self,one_mul,← pow_add]
  congr 1
  omega

include hd hl in
/-- Count the classes using two directions on at least one of the labelled
axes, including the paired output. -/
theorem count : Nat.card (twoDirectionClasses l (Nat.card F+1)) =
    (Nat.card F+2) * (Nat.card F+1).choose 2 * (Nat.card F+1)^(2*Nat.card F-2) := by
  classical
  have : Finite K := Module.finite_of_finite F
  let := Fintype.ofFinite (Labels F K)
  have hp : ∀ B : Labels F K, Finite (Choices B l (Nat.card F+1)) := by
    intro B
    have hq : 1 < Nat.card F := Finite.one_lt_card
    have : ∀ k : Fin 2, Finite (Quotient (decompositionSetoid (pair l (point B k)) (Nat.card F+1))) :=
      fun k => finite_decompositions (pair_ne_zero hl (point B k).ne_zero) hd (by omega)
    unfold Choices
    infer_instance
  rw [Nat.card_congr (classification hd hl).some,Parameters,Nat.card_prod,
    Nat.card_fin,Nat.card_sigma]
  simp only [card_choices _ hd hl,sum_const,card_univ,smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, Labels,Set.powersetCard.card,card_ray hd,mul_assoc]

include hd hl in
theorem count_binary (hq : Nat.card F = 2) :
    Nat.card (twoDirectionClasses l 3) = 108 := by
  have h := count hd hl
  rw [hq] at h
  exact h.trans (by decide)

end TwoDirections
end QuadraticMultiplication
