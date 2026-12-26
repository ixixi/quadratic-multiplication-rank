module

public import QuadraticMultiplication.GapTriple
public import QuadraticMultiplication.Rainbow

/-!
# Three collisions beyond the threshold

When no label occurs three times on an axis, at least three disjoint
pairs on that axis collide. A rainbow matching then lets us eliminate
at least six rows using three axes.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Finset Module

namespace Gap

/-- Delete one representative of each label. Every remaining row gives
a pair, and the absence of triples makes these pairs disjoint. -/
private theorem three_pairs {L J : Type*} [Fintype L] [Fintype J]
    (hs : Fintype.card L + 3 ≤ Fintype.card J)
    (g : J → L)
    (h : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → g a = g b → g a = g c → False) :
    ∃ e : Fin 3 → Bool → J, Function.Injective (fun p : Fin 3 × Bool => e p.1 p.2) ∧
      ∀ i, g (e i false) = g (e i true) := by
  classical
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  let b := Function.invFun g
  have hb (a : J) : g (b (g a)) = g a := Function.invFun_eq ⟨a,rfl⟩
  let C := (univ.image b)ᶜ
  have hc : Fintype.card (Fin 3) ≤ Fintype.card ↥C := by
    have him : #(univ.image b) ≤ Fintype.card L := card_image_le.trans_eq card_univ
    rw [Fintype.card_fin,Fintype.card_coe,show #C = _ from card_compl (univ.image b)]
    omega
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le hc
  let a : Fin 3 → J := fun i => (v i).val
  have ha : Function.Injective a := Subtype.val_injective.comp v.injective
  have hn (i : Fin 3) (y : L) : a i ≠ b y := fun he =>
    (mem_compl.mp (v i).property) (mem_image.mpr ⟨y,mem_univ y,he.symm⟩)
  have hg : Function.Injective (fun i => g (a i)) := by
    intro i k he
    by_contra hne
    exact h _ _ _ (ha.ne hne) (hn i (g (a i))) (hn k (g (a i))) he (hb _).symm
  let e := fun i (x : Bool) => if x then b (g (a i)) else a i
  refine ⟨e, ?_, fun i => (hb _).symm⟩
  rintro ⟨i,_|_⟩ ⟨k,_|_⟩ hk
  · exact Prod.ext (ha hk) rfl
  · exact (hn i _ hk).elim
  · exact (hn k _ hk.symm).elim
  · exact Prod.ext (hg ((hb _).symm.trans ((congrArg g hk).trans (hb _)))) rfl

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [Finite F] {l : K →ₗ[F] F} {m : ℕ}

/-- Eliminate six different rows by a single substitution on each of three
different axes. -/
theorem first_gap (hl : l ≠ 0) (hd : finrank F K = 2)
    (hm : 4 ≤ m) (hq : Nat.card F + 1 = m) :
    m + 4 ≤ rank l (m+1) := by
  classical
  by_contra! hlt
  obtain ⟨f,hf⟩ := (rank_le_iff l m (m+3)).mp (by omega)
  have hr := (card_ray hd).trans hq
  let : Finite (Ray F K) := Nat.finite_of_card_ne_zero (hr ▸ by omega)
  let := Fintype.ofFinite (Ray F K)
  have hsize : Fintype.card (Ray F K) + 3 ≤ Fintype.card (Fin (m+3)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hr]
  let g := fun i j => kernelRay (f j i)
  have hne := shortest_nonzero f hf (rank_gap_two hl hd hq.le)
  have htriple (i : Fin (m+1)) (a b c : Fin (m+3)) (hab : a ≠ b) (hac : a ≠ c)
      (hbc : b ≠ c) (hb : g i a = g i b) (hc : g i a = g i c) : False := by
    apply no_triple hl hd hm hq f hf i {a,b,c} (card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩)
      (kernelRep (f a i))
    intro j hj
    apply (eval_eq_zero_iff (hne j i) hd _).mpr
    change g i a = g i j
    simp only [mem_insert,mem_singleton] at hj
    grind only
  have h5 : Fintype.card (Fin 5) ≤ Fintype.card (Fin (m+1)) := by simp; omega
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le h5
  choose e he hg using fun i => three_pairs hsize (g (u i)) (htriple (u i))
  obtain ⟨i,hi,j,hj⟩ := rainbow e he
  let v := fun k => u (i k)
  have hv : Function.Injective v := u.injective.comp hi
  let d := fun p : Fin 3 × Bool => e (i p.1) (j p.1) p.2
  let A := univ.image v
  let R := univ.image d
  have hA : #A = 3 := by rw [show #A = _ from card_image_of_injective _ hv,card_univ,Fintype.card_fin]
  have hR : #R = 6 := by
    rw [show #R = _ from card_image_of_injective _ hj,card_univ,Fintype.card_prod,
      Fintype.card_bool,Fintype.card_fin]
  let b := fun k => g (v k) (e (i k) (j k) false)
  let c := Function.extend v b (fun _ => 1)
  have hcov : ∀ a ∈ R, ∃ n ∈ A, kernelRay (f a n) = c n := by
    intro a ha
    obtain ⟨⟨k,w⟩,_,rfl⟩ := mem_image.mp ha
    refine ⟨v k,mem_image_of_mem _ (mem_univ _), ?_⟩
    rw [show c (v k) = b k from hv.extend_apply b _ k]
    cases w with
    | false => rfl
    | true => exact (hg (i k) (j k)).symm
  have := cover_bound hl hd f hf A (by omega) c R hcov
  omega

end Gap

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [Finite F] {l : K →ₗ[F] F}

/-- Over fields with at least three elements the excess is at least three
at every arity beyond the interpolation threshold. -/
theorem rank_gap_three (hl : l ≠ 0) (hd : finrank F K = 2)
    (hq : 3 ≤ Nat.card F) {n : ℕ} (hn : Nat.card F + 1 ≤ n) :
    n + 4 ≤ rank l (n+1) := by
  induction n, hn using Nat.le_induction with
  | base => exact Gap.first_gap hl hd (by omega) rfl
  | succ n _ ih =>
    exact (Nat.succ_le_succ ih).trans (rank_succ_ge hl hd.ge n)

/-- Multiplication of four inputs in the nine-element field has rank eight. -/
theorem rank_five_of_three (hl : l ≠ 0) (hd : finrank F K = 2) (hq : Nat.card F = 3) :
    rank l 5 = 8 := by
  have h := (rank_next_bounds hl hd).2
  rw [hq] at h
  exact Nat.le_antisymm h (rank_gap_three hl hd hq.ge (n := 4) (by omega))

end QuadraticMultiplication
