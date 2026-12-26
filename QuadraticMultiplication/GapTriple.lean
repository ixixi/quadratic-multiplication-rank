module

public import QuadraticMultiplication.Gap
public import QuadraticMultiplication.Rigidity

/-!
# A triple collision at the first rank gap

A triple leaves an optimal decomposition after contraction. Normalize its
remaining rows to have constant kernel directions. Two distinct exceptional
axes among the three removed rows would then allow us to annihilate every
row. With at most one such axis, swapping arguments isolates each of the
three rows and forces all of their kernel directions to be constant as well.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication.Gap
open Finset Module

variable {I J G : Type*} {m : ℕ}

private theorem other_two [Fintype I] (hi : 4 ≤ Fintype.card I) (i j : I) :
    ∃ k r : I, k ≠ i ∧ k ≠ j ∧ r ≠ i ∧ r ≠ j ∧ k ≠ r := by
  classical
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card
    (s := {i,j}) (t := univ) (by
      rw [card_univ]
      have := card_insert_le i {j}
      rw [card_singleton] at this
      omega)
  obtain ⟨r,_,hr⟩ := exists_mem_notMem_of_card_lt_card
    (s := {k,i,j}) (t := univ) (by
      rw [card_univ]
      have h := card_insert_le i {j}
      rw [card_singleton] at h
      have := card_insert_le k {i,j}
      omega)
  simp only [mem_insert,mem_singleton,not_or] at hk hr
  exact ⟨k,r,hk.1,hk.2,hr.2.1,hr.2.2,Ne.symm hr.1⟩

private theorem eqv_pair (e : I ≃ G) {i j : I} (hij : i ≠ j) {x y : G} (hxy : x ≠ y) :
    ∃ σ : I ≃ G, σ i = x ∧ σ j = y := by
  classical
  let d := e.trans (Equiv.swap (e i) x)
  have hi : d i = x := Equiv.swap_apply_left _ _
  have hj : x ≠ d j := hi ▸ d.injective.ne hij
  exact ⟨d.trans (Equiv.swap (d j) y),
    by rw [Equiv.trans_apply, hi, Equiv.swap_apply_of_ne_of_ne hj hxy],
    Equiv.swap_apply_left _ _⟩

/-- If every assignment of all labels misses some row in a fixed triple,
all but at most one of the axes have distinct labels on that triple. -/
private theorem exceptional_axis [Fintype I] (hi : 4 ≤ Fintype.card I)
    (e : I ≃ G) (A : Finset J) (hA : #A = 3) (g : I → J → G)
    (avoid : ∀ σ : I ≃ G, ∃ a ∈ A, ∀ i, g i a ≠ σ i) :
    ∃ i, ∀ k, k ≠ i → Set.InjOn (g k) A := by
  classical
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  by_cases hn : ∀ i, Set.InjOn (g i) A
  · exact ⟨Classical.choice this, fun k _ => hn k⟩
  unfold Set.InjOn at hn
  push Not at hn
  obtain ⟨i,a,ha,b,hb,he,hab⟩ := hn
  obtain ⟨c,hc,hc'⟩ := exists_mem_notMem_of_card_lt_card (s := {a,b}) (t := A)
    (by rw [card_pair hab,hA]; decide)
  simp only [mem_insert, mem_singleton,not_or] at hc'
  have hABC : A = {a,b,c} := by
    symm
    apply eq_of_subset_of_card_le _ (by
      rw [hA]
      simp [card_insert_of_notMem,hab,Ne.symm hc'.1,Ne.symm hc'.2])
    simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨ha,hb,hc⟩
  subst A
  have miss (u : I) {x y z : J} (hxyz : ∀ w ∈ ({a,b,c} : Finset J), w=x ∨ w=y ∨ w=z)
      (hxy : g u x = g u y) : g u z ≠ g u x ∧ ∀ v, v ≠ u → g v z = g u x := by
    constructor
    · intro h
      let τ := e.trans (Equiv.swap (e u) (g u x))
      obtain ⟨w,hw,hw'⟩ := avoid τ
      have ht : τ u = g u x := Equiv.swap_apply_left _ _
      specialize hw' u
      specialize hxyz w hw
      grind only
    · intro v hv
      by_contra h
      obtain ⟨σ,hσ,hσ'⟩ := eqv_pair e hv.symm (Ne.symm h)
      obtain ⟨w,hw,hw'⟩ := avoid σ
      have hwu := hw' u
      have hwv := hw' v
      specialize hxyz w hw
      grind only
  have h₁ := miss i (x := a) (y := b) (z := c) (by simp) he
  refine ⟨i, ?_⟩
  intro k hk
  obtain ⟨r,s,hri,hrk,hsi,hsk,hrs⟩ := other_two hi i k
  have hd : g k a ≠ g k b := by
    intro h
    have hh := miss k (x := a) (y := b) (z := c) (by simp) h
    exact hh.1 ((h₁.2 k hk).trans ((h₁.2 r hri).symm.trans (hh.2 r hrk)))
  have hn (x y : J) (hy : g i y = g i a)
      (hxyz : ∀ w ∈ ({a,b,c} : Finset J), w=x ∨ w=y ∨ w=c) : g k x ≠ g k c := by
    intro h
    have hh := miss k (x := x) (y := c) (z := y) (by grind only) h
    have hr : g r y = g r c := by
      rw [hh.2 r hrk, ← hh.2 i hk.symm, hy, h₁.2 r hri]
    have h' := miss r (x := y) (y := c) (z := x) (by grind only) hr
    have hx' := h'.2 s hrs.symm
    have hy' := hh.2 s hsk
    have hc' := h₁.2 s hsi
    have he' := hh.2 i hk.symm
    have hlast := miss s (x := x) (y := y) (z := c) hxyz (by grind only)
    exact hlast.1 (by grind only)
  have hac := hn a b he.symm (by simp)
  have hbc := hn b a rfl (by simp)
  intro x hx y hy hxy
  simp only [mem_coe, mem_insert,mem_singleton] at hx hy
  grind only

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
variable {l : K →ₗ[F] F}

/-- A pure tensor with constant kernel direction is symmetric. -/
private theorem swap_prod (hd : finrank F K = 2) (p : Fin m → (K →ₗ[F] F))
    (hne : ∀ i, p i ≠ 0) (hp : ∀ i k, kernelRay (p i) = kernelRay (p k))
    (i k : Fin m) (x : Fin m → K) :
    (∏ j, p j (x j)) = ∏ j, p j (x (Equiv.swap i k j)) := by
  choose u hu using fun j => (kernelRay_eq_iff (hne i) (hne j) hd).mp (hp i j)
  have he (z : Fin m → K) : (∏ j, p j (z j)) =
      (∏ j, (u j : F)) * ∏ j, p i (z j) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by rw [hu j, LinearMap.smul_apply, smul_eq_mul]
  rw [he, he (fun j => x (Equiv.swap i k j))]
  exact congrArg (_ * ·) (Equiv.prod_comp (Equiv.swap i k) (fun j => p i (x j))).symm

/-- Split off a single axis. -/
private def Expression [Fintype J] (l : K →ₗ[F] F)
    (w : J → K →ₗ[F] F) (f : J → Fin m → K →ₗ[F] F) :=
  ∀ (z : K) (x : Fin m → K),
    l (z * ∏ i, x i) = ∑ j, w j z * ∏ i, f j i (x i)

variable [Fintype J] {w : J → K →ₗ[F] F} {f : J → Fin m → K →ₗ[F] F}

/-- Isolate one row of the triple in the difference under a swap.
At the two additional axes kill the other two rows. -/
private theorem swap_isolate (hd : finrank F K = 2) (h : Expression l w f)
    (hw : ∀ a, w a ≠ 0) (hne : ∀ a i, f a i ≠ 0)
    (A : Finset J) (hA : #A = 3)
    (hB : ∀ j ∉ A, ∀ u v, kernelRay (f j u) = kernelRay (f j v))
    {i k r s : Fin m} (hri : r ≠ i) (hrk : r ≠ k) (hsi : s ≠ i) (hsk : s ≠ k)
    (hrs : r ≠ s)
    (hr : Set.InjOn (fun j => kernelRay (f j r)) A)
    (hs : Set.InjOn (fun j => kernelRay (f j s)) A)
    {a : J} (ha : a ∈ A) : kernelRay (f a i) = kernelRay (f a k) := by
  classical
  by_contra hx
  have htwo : #(A.erase a) = 2 := by rw [card_erase_of_mem ha,hA]
  obtain ⟨b,c,_,hbc⟩ := card_eq_two.mp htwo
  have hb : b ∈ A.erase a := by rw [hbc]; simp
  have hc : c ∈ A.erase a := by rw [hbc]; simp
  have hr' : f a r (kernelRep (f b r)) ≠ 0 := fun he =>
    hr.ne (mem_erase.mp hb).2 ha (mem_erase.mp hb).1 ((eval_eq_zero_iff (hne a r) hd _).mp he)
  have hs' : f a s (kernelRep (f c s)) ≠ 0 := fun he =>
    hs.ne (mem_erase.mp hc).2 ha (mem_erase.mp hc).1 ((eval_eq_zero_iff (hne a s) hd _).mp he)
  obtain ⟨z,hz⟩ := LinearMap.surjective (hw a) 1
  choose y hy using fun u => LinearMap.surjective (hne a u) 1
  let x (u : Fin m) : K :=
    if u = k then kernelRep (f a i) else if u = r then kernelRep (f b r)
    else if u = s then kernelRep (f c s) else y u
  let τ := Equiv.swap i k
  have hp : (∏ j, f a j (x j)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j _
    by_cases hj : j = k
    · subst j
      simp only [x,ite_eq_left rfl]
      exact fun he => hx ((eval_eq_zero_iff (hne a k) hd _).mp he)
    by_cases hj' : j = r
    · subst j
      simpa [x,hrk] using hr'
    by_cases hj'' : j = s
    · subst j
      simpa [x,hsk,hrs.symm] using hs'
    simp [x,hj,hj',hj'',hy]
  let D (j : J) := w j z * (∏ u, f j u (x u)) - w j z * (∏ u, f j u (x (τ u)))
  have hzD : ∑ j, D j = 0 := by
    unfold D
    rw [sum_sub_distrib, ← h z x, ← h z (fun u => x (τ u)), Equiv.prod_comp τ x, sub_self]
  have hD (j : J) (_ : j ∈ univ) (hj : j ≠ a) : D j = 0 := by
    by_cases hjA : j ∈ A
    · have hmem : j ∈ A.erase a := mem_erase.mpr ⟨hj,hjA⟩
      rw [hbc,mem_insert,mem_singleton] at hmem
      have hkill : ∃ u, τ u = u ∧ f j u (x u) = 0 := by
        rcases hmem with rfl | rfl
        · exact ⟨r,Equiv.swap_apply_of_ne_of_ne hri hrk,by simp [x,hrk,kernelRep_mem hd]⟩
        · exact ⟨s,Equiv.swap_apply_of_ne_of_ne hsi hsk,by simp [x,hsk,hrs.symm,kernelRep_mem hd]⟩
      obtain ⟨u,hu,hzero⟩ := hkill
      have hzero' : f j u (x (τ u)) = 0 := by rw [hu,hzero]
      unfold D
      rw [prod_eq_zero (mem_univ u) hzero,
        prod_eq_zero (f := fun j' => f j j' (x (τ j'))) (mem_univ u) hzero',sub_self]
    · exact sub_eq_zero.mpr (congrArg (w j z * ·) (swap_prod hd _ (hne j) (hB j hjA) i k x))
  have hkill : f a i (x (τ i)) = 0 := by simp [x,τ,kernelRep_mem hd]
  rw [sum_eq_single a hD (by simp)] at hzD
  unfold D at hzD
  rw [prod_eq_zero (f := fun j => f a j (x (τ j))) (mem_univ i) hkill, hz, one_mul,
    one_mul, sub_zero] at hzD
  exact hp hzD

/-- If the m available directions are all used once, at least one row of
A must survive. Otherwise the free input z gives a contradiction. -/
private theorem survivor (hl : l ≠ 0) (hd : finrank F K = 2) (h : Expression l w f)
    (hne : ∀ a i, f a i ≠ 0)
    (A : Finset J) (hB : ∀ j ∉ A, ∀ u v, kernelRay (f j u) = kernelRay (f j v))
    (σ : Fin m ≃ Ray F K) : ∃ a ∈ A, ∀ i, kernelRay (f a i) ≠ σ i := by
  classical
  by_contra! h0
  choose x hx using fun i => ray_surjective F K (σ i)
  obtain ⟨y,hy⟩ := DFunLike.ne_iff.mp hl
  have hp : (∏ i, (x i : K)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (x i).ne_zero
  apply hy
  change l y = 0
  have hh := h (y / ∏ i, (x i : K)) (fun i => x i)
  rw [div_mul_cancel₀ _ hp] at hh
  rw [hh]
  apply sum_eq_zero
  intro j _
  have hhit : ∃ i, kernelRay (f j i) = σ i := by
    by_cases hj : j ∈ A
    · exact h0 j hj
    · let u := σ.symm 1
      obtain ⟨i, hi⟩ := σ.surjective (kernelRay (f j u))
      exact ⟨i,(hB j hj i u).trans hi.symm⟩
  obtain ⟨i,hi⟩ := hhit
  have he := (eval_eq_zero_iff (hne j i) hd (x i)).mpr ((hx i).trans hi.symm)
  exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) he)

/-- A triple cannot account for all the rows outside an aligned family. -/
private theorem not_aligned (hl : l ≠ 0) (hd : finrank F K = 2)
    (hm : 4 ≤ m) (e : Fin m ≃ Ray F K) (h : Expression l w f)
    (hw : ∀ a, w a ≠ 0) (hne : ∀ a i, f a i ≠ 0)
    (A : Finset J) (hA : #A = 3)
    (hB : ∀ j ∉ A, ∀ u v, kernelRay (f j u) = kernelRay (f j v)) : False := by
  have hcard : 4 ≤ Fintype.card (Fin m) := by simpa using hm
  obtain ⟨i,hi⟩ := exceptional_axis hcard e A hA
    (fun i j => kernelRay (f j i)) (survivor hl hd h hne A hB)
  obtain ⟨a,ha,ha'⟩ := survivor hl hd h hne A hB e
  obtain ⟨k,hk⟩ := e.surjective (kernelRay (f a i))
  apply ha' k
  obtain ⟨r,s,hri,hrk,hsi,hsk,hrs⟩ := other_two hcard i k
  rw [hk]
  exact (swap_isolate hd h hw hne A hA hB hri hrk hsi hsk hrs (hi r hri) (hi s hsi) ha).symm

/-- Contraction on the triple leaves a square kernel pattern. Recover the
individual column translations to normalize the surviving rows. -/
private theorem align_survivors (hl : l ≠ 0) (hd : finrank F K = 2)
    (hm : 4 ≤ m) (h : Expression l w f)
    (A : Finset J) (hA : #A = 3) (hs : Fintype.card J = m + 3)
    (a : Kˣ) (ha : ∀ j ∈ A, w j a = 0) :
    ∃ g : Fin m → Ray F K, ∀ j ∉ A, ∀ u v,
      kernelRay (f j u) / g u = kernelRay (f j v) / g v := by
  classical
  let B := Aᶜ
  have hB : Fintype.card ↥B = m := by
    simp only [B,Fintype.card_coe,card_compl,hs,hA,Nat.add_sub_cancel]
  let b := (Fintype.equivFinOfCardEq hB).symm
  let c (j : Fin m) := w (b j).val a
  let p (j i : Fin m) := if i.val = 0 then c j • f (b j).val i else f (b j).val i
  have hm2 : 2 ≤ m := by omega
  have hh (x : Fin m → K) :
      pair l a (∏ i, x i) = ∑ j, ∏ i, p j i (x i) := by
    rw [pair_apply, h]
    let e := fun j => (b j).val
    have he : Function.Injective e := Subtype.val_injective.comp b.injective
    symm
    refine Fintype.sum_of_injective e he _ _ ?_ ?_
    · intro j hj
      have hmem : j ∈ A := by
        by_contra hn
        obtain ⟨i,hi⟩ := b.surjective ⟨j,mem_compl.mpr hn⟩
        exact hj ⟨i,congrArg Subtype.val hi⟩
      rw [ha _ hmem,zero_mul]
    · intro j
      let z : Fin m := ⟨0,by omega⟩
      rw [← mul_prod_erase univ _ (mem_univ z),
        ← mul_prod_erase univ (fun i => f (e j) i (x i)) (mem_univ z)]
      have hrest : (∏ i ∈ univ.erase z, p j i (x i)) =
          ∏ i ∈ univ.erase z, f (e j) i (x i) := by
        refine prod_congr rfl fun i hi => ?_
        have hne : i.val ≠ 0 := fun hz => (mem_erase.mp hi).1 (Fin.ext hz)
        simp only [p,ite_eq_right hne,e]
      rw [hrest]
      simp [p,z,c,e,mul_assoc]
  have hl' := pair_ne_zero hl a.ne_zero
  have hpat := kernel_pattern hl' hd hm2 hh
  have hker (j i : Fin m) : kernelRay (p j i) = kernelRay (f (b j).val i) := by
    symm
    apply (eval_eq_zero_iff (factor_ne_zero hl' hd hm2 hh j i) hd (kernelRep (f (b j).val i))).mp
    by_cases h0 : i.val = 0 <;> simp [p,h0,kernelRep_mem hd]
  obtain ⟨g,_,hg⟩ := hpat.split ⟨0,by omega⟩
  refine ⟨g, ?_⟩
  intro j hj u v
  obtain ⟨r,hr⟩ := b.surjective ⟨j,mem_compl.mpr hj⟩
  have hbj : (b r).val = j := congrArg Subtype.val hr
  rw [← hbj, ← hker, ← hker, hg r u, hg r v, mul_div_cancel_right, mul_div_cancel_right]

private theorem no_triple_aux (hl : l ≠ 0) (hd : finrank F K = 2)
    (hm : 4 ≤ m) (e : Fin m ≃ Ray F K) (h : Expression l w f)
    (hw : ∀ a, w a ≠ 0) (hne : ∀ a i, f a i ≠ 0)
    (A : Finset J) (hA : #A = 3) (hs : Fintype.card J = m + 3)
    (a : Kˣ) (ha : ∀ j ∈ A, w j a = 0) : False := by
  obtain ⟨g,hg⟩ := align_survivors hl hd hm h A hA hs a ha
  choose u hu using fun i => ray_surjective F K (g i)
  let f' := fun j i => (f j i).comp (LinearMap.mul F K (u i : K))
  let d : K := ∏ i, (u i : K)
  have hd' : d ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (u i).ne_zero
  have hh : Expression (pair l d) w f' := by
    intro z x
    have he := h z (fun i => (u i : K) * x i)
    rw [prod_mul_distrib, ← mul_assoc, mul_comm z, mul_assoc] at he
    exact he
  have hn (j i) : f' j i ≠ 0 := by
    intro hz
    apply hne j i
    ext y
    have hval := DFunLike.congr_fun hz ((u i : K)⁻¹ * y)
    simpa [f',mul_inv_cancel_left₀ (u i).ne_zero] using hval
  have hker (j i) : kernelRay (f' j i) = kernelRay (f j i) / g i := by
    have hval := kernelRep_mem hd (f' j i)
    have hv : f j i (↑(u i * kernelRep (f' j i)) : K) = 0 := hval
    have he := (eval_eq_zero_iff (hne j i) hd _).mp hv
    rw [map_mul,hu] at he
    exact (eq_div_iff_mul_eq').mpr ((mul_comm (kernelRay (f' j i)) (g i)).trans he)
  apply not_aligned (pair_ne_zero hl hd') hd hm e hh hw hn A hA
  intro j hj r s
  rw [hker,hker,hg j hj]

/-- Every factor of a shortest decomposition is nonzero. -/
theorem shortest_nonzero {s : ℕ} (g : Fin (s + 1) → Fin (m+1) → K →ₗ[F] F)
    (hg : ∀ x : Fin (m+1) → K, l (∏ i, x i) = ∑ j, ∏ i, g j i (x i))
    (hmin : s + 1 ≤ rank l (m+1)) (j : Fin (s+1)) (i : Fin (m+1)) : g j i ≠ 0 := by
  intro hj
  have hn : Decomposes l (m+1) s := by
    refine ⟨fun k => g (j.succAbove k), ?_⟩
    intro x
    rw [hg]
    symm
    refine Fintype.sum_of_injective j.succAbove Fin.succAbove_right_injective _ _ ?_ (fun _ => rfl)
    intro a ha
    have : a = j := by
      by_contra he
      exact ha (Fin.exists_succAbove_eq_iff.mpr he)
    subst a
    exact prod_eq_zero (mem_univ i) (by rw [hj]; rfl)
  exact Nat.not_succ_le_self _ (hmin.trans hn.rank_le)

/-- At the first arity past the threshold, a length t+2 decomposition
cannot contain three rows with a common kernel on any axis. -/
theorem no_triple [Finite F] (hl : l ≠ 0) (hd : finrank F K = 2)
    (hm : 4 ≤ m) (hq : Nat.card F + 1 = m)
    (g : Fin (m+3) → Fin (m+1) → K →ₗ[F] F)
    (hg : ∀ x : Fin (m+1) → K, l (∏ i, x i) = ∑ j, ∏ i, g j i (x i))
    (i : Fin (m+1)) (A : Finset (Fin (m+3))) (hA : #A = 3)
    (a : Kˣ) (ha : ∀ j ∈ A, g j i a = 0) : False := by
  classical
  have hr := (card_ray hd).trans hq
  let : Finite (Ray F K) := Nat.finite_of_card_ne_zero (hr ▸ by omega)
  let := Fintype.ofFinite (Ray F K)
  let e : Fin m ≃ Ray F K := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hr])
  let σ := Equiv.swap (0 : Fin (m+1)) i
  let w' := fun j => g j i
  let f' := fun j (u : Fin m) => g j (σ u.succ)
  have hh : Expression l w' f' := by
    intro z x
    let v : Fin (m+1) → K := Fin.cons z x
    have he := hg (v ∘ σ.symm)
    rw [Function.comp_def, Equiv.prod_comp σ.symm v, Fin.prod_univ_succ] at he
    simp only [v,Fin.cons_zero,Fin.cons_succ] at he
    rw [he]
    apply sum_congr rfl
    intro j _
    symm
    apply Eq.trans _ (Fintype.prod_equiv σ _ (fun k => g j k (v (σ.symm k))) (fun k =>
        show g j (σ k) (v k) = _ from by simp))
    rw [Fin.prod_univ_succ]
    simp [w',f',v,σ]
  have hn := shortest_nonzero g hg (rank_gap_two hl hd hq.le)
  exact no_triple_aux hl hd hm e hh (fun j => hn j i) (fun j k => hn j _)
    A hA (Fintype.card_fin _) a ha

end QuadraticMultiplication.Gap
