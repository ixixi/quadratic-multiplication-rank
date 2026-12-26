module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases

/-!
# A rainbow matching in five matchings of size three

The proof uses only intersections of pairs. If there is no rainbow, a
repeated edge forces a second common edge. We reduce to three pairwise
edge-disjoint perfect matchings on the same six vertices.
-/

namespace QuadraticMultiplication.Gap
namespace Rainbow

variable {J : Type*}

private def Hit (a b : J × J) := a.1 = b.1 ∨ a.1 = b.2 ∨ a.2 = b.1 ∨ a.2 = b.2

private def Same (a b : J × J) :=
  (a.1 = b.1 ∧ a.2 = b.2) ∨ (a.1 = b.2 ∧ a.2 = b.1)

private theorem Hit.symm {a b : J × J} (h : Hit a b) : Hit b a := by grind only [Hit]
private theorem Same.symm {a b : J × J} (h : Same a b) : Same b a := by grind only [Same]

-- Three pairwise intersecting edges of a 2 by 2 grid cannot all be distinct.
private theorem grid {a b c d x : J × J} (hab : ¬ Hit a b)
    (hc : Hit c a ∧ Hit c b) (hd : Hit d a ∧ Hit d b) (hx : Hit x a ∧ Hit x b)
    (hcd : Hit c d) (hdx : Hit d x) (hcx : Hit c x) :
    Same c d ∨ Same c x ∨ Same d x := by
  grind (splits := 30) only [Hit, Same]

private abbrev Arr (J : Type*) := Fin 5 → Fin 3 → J × J

private structure Bad (e : Arr J) : Prop where
  edge : ∀ i j, (e i j).1 ≠ (e i j).2
  apart : ∀ i {j k}, j ≠ k → ¬ Hit (e i j) (e i k)
  meet : ∀ {i j k}, i ≠ j → i ≠ k → j ≠ k → ∀ x y z,
    Hit (e i x) (e j y) ∨ Hit (e i x) (e k z) ∨ Hit (e j y) (e k z)

private def Shares (e : Arr J) (i j : Fin 5) : Prop := ∃ x y : Fin 3, Same (e i x) (e j y)

variable {e : Arr J}
variable {i j k : Fin 5}

private theorem Shares.symm (s : Shares e i j) : Shares e j i := by
  obtain ⟨x,y,h⟩ := s
  exact ⟨y,x,h.symm⟩

private theorem two_others (x : Fin 3) : ∃ a b, a ≠ x ∧ b ≠ x ∧ a ≠ b := by
  fin_cases x
  · exact ⟨1,2,by decide⟩
  · exact ⟨0,2,by decide⟩
  · exact ⟨0,1,by decide⟩

private theorem three_others (h : i ≠ j) : ∃ k l m : Fin 5,
    i ≠ k ∧ i ≠ l ∧ i ≠ m ∧ j ≠ k ∧ j ≠ l ∧ j ≠ m ∧ k ≠ l ∧ k ≠ m ∧ l ≠ m := by
  have hcard : 2 < ({i,j}ᶜ : Finset (Fin 5)).card := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair h]
    decide
  obtain ⟨k,l,m,hk,hl,hm,hkl,hkm,hlm⟩ := Finset.two_lt_card_iff.mp hcard
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton] at hk hl hm
  exact ⟨k,l,m,by grind only⟩

private theorem avoid (b : Bad e) (i : Fin 5) (p : J × J) : ∃ a : Fin 3, ¬ Hit (e i a) p := by
  by_contra! h
  have h₁ := h 0
  have h₂ := h 1
  have h₃ := h 2
  have h₄ := b.apart i (show (0 : Fin 3) ≠ 1 by decide)
  have h₅ := b.apart i (show (0 : Fin 3) ≠ 2 by decide)
  have h₆ := b.apart i (show (1 : Fin 3) ≠ 2 by decide)
  grind only [Hit]

private theorem Bad.force (b : Bad e) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x y z} (ha : ¬ Hit (e i x) (e j y)) (hb : ¬ Hit (e i x) (e k z)) :
    Hit (e j y) (e k z) :=
  ((b.meet hij hik hjk x y z).resolve_left ha).resolve_left hb

private theorem Same.avoid {a c d : J × J} (h : Same a c) (hh : ¬ Hit c d) :
    ¬ Hit a d := by grind only [Same, Hit]

private theorem miss_symm {a c : J × J} (h : ¬ Hit a c) : ¬ Hit c a :=
  fun hh => h hh.symm

-- If three colours contain the same edge then, after dropping that edge,
-- the other two edges of each colour must cross the other colours' pairs.
private theorem no_three (b : Bad e) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x y z} (s : Same (e i x) (e j y)) (t : Same (e i x) (e k z)) : False := by
  obtain ⟨l, m, n, hl, hm, hn, hl', hm', hn', hlm, hln, hmn⟩ := three_others hij
  have ho : ∃ v, i ≠ v ∧ j ≠ v ∧ k ≠ v := by
    by_cases h : k = l
    · exact ⟨m, hm, hm', h ▸ hlm⟩
    · exact ⟨l, hl, hl', h⟩
  obtain ⟨v, hv, hv', hv''⟩ := ho
  obtain ⟨w, hw⟩ := avoid b v (e i x)
  obtain ⟨p,q,hp,hq,hpq⟩ := two_others x
  obtain ⟨r,r',hr,hr',hrr⟩ := two_others y
  obtain ⟨u,u',hu,hu',huu⟩ := two_others z
  have h₁ (a : Fin 3) (ha : a ≠ x) : Hit (e j r) (e i a) := by
    apply b.force hjk.symm hik.symm hij.symm
    · exact t.symm.avoid (s.avoid (b.apart j hr.symm))
    · exact t.symm.avoid (b.apart i ha.symm)
  have h₂ (a : Fin 3) (ha : a ≠ x) : Hit (e k u) (e i a) := by
    apply b.force hjk hij.symm hik.symm
    · exact s.symm.avoid (t.avoid (b.apart k hu.symm))
    · exact s.symm.avoid (b.apart i ha.symm)
  have h₃ (a : Fin 3) (ha : a ≠ x) : Hit (e v w) (e i a) :=
    b.force hv' hij.symm hv.symm (s.symm.avoid (miss_symm hw)) (s.symm.avoid (b.apart i ha.symm))
  have h₄ (a : Fin 3) (ha : a ≠ y) := b.force hij hik hjk (z := u)
    (s.avoid (b.apart j ha.symm)) (t.avoid (b.apart k hu.symm))
  have h₅ (a : Fin 3) (ha : a ≠ z) := b.force hik hv hv'' (z := w)
    (t.avoid (b.apart k ha.symm)) (miss_symm hw)
  have h₆ (a : Fin 3) (ha : a ≠ y) := b.force hij hv hv' (z := w)
    (s.avoid (b.apart j ha.symm)) (miss_symm hw)
  rcases grid (b.apart i hpq) ⟨h₁ p hp, h₁ q hq⟩ ⟨h₂ p hp, h₂ q hq⟩
    ⟨h₃ p hp, h₃ q hq⟩ (h₄ r hr) (h₅ u hu) (h₆ r hr) with h|h|h
  · exact (h.symm.avoid (b.apart j hrr)) (h₄ r' hr').symm
  · exact (h.symm.avoid (b.apart j hrr)) (h₆ r' hr').symm
  · exact (h.symm.avoid (b.apart k huu)) (h₅ u' hu').symm

-- Each colour shares edges with at most one other colour.
private theorem partner (b : Bad e) (hij : i ≠ j) (hik : i ≠ k)
    (s : Shares e i j) (t : Shares e i k) : j = k := by
  by_contra hjk
  obtain ⟨x,y,h⟩ := s
  obtain ⟨u,z,h'⟩ := t
  by_cases hx : x = u
  · subst u
    exact no_three b hij hik hjk h h'
  obtain ⟨w,hw⟩ : ∃ w : Fin 3, x ≠ w ∧ u ≠ w := by
    obtain ⟨a,c,ha,hc,hac⟩ := two_others x
    exact if hh : u = a then ⟨c,hc.symm,hh ▸ hac⟩ else ⟨a,ha.symm,hh⟩
  exact (h.symm.avoid (miss_symm (h'.symm.avoid (b.apart i (Ne.symm hx)))))
    (b.force hij hik hjk (miss_symm (h.symm.avoid (b.apart i hw.1)))
      (miss_symm (h'.symm.avoid (b.apart i hw.2))))

-- An edge from i must meet at least two edges of j.
private def Cross (e : Arr J) (i j : Fin 5) : Prop :=
  ∀ (x a b : Fin 3), a ≠ b → Hit (e i x) (e j a) ∨ Hit (e i x) (e j b)

private theorem cross_if_no_repetition (b : Bad e) (hij : i ≠ j)
    (hn : ∀ k l, k ≠ l → ¬ Shares e k l) : Cross e i j := by
  intro x a c hac
  by_contra! hh
  obtain ⟨k,l,m,hik,hil,him,hjk,hjl,hjm,hkl,hkm,hlm⟩ := three_others hij
  obtain ⟨p,hp⟩ := avoid b k (e i x)
  obtain ⟨q,hq⟩ := avoid b l (e i x)
  obtain ⟨r,hr⟩ := avoid b m (e i x)
  have h (v : Fin 5) (hv : i ≠ v) (hv' : j ≠ v) (u : Fin 3) (hu : ¬ Hit (e v u) (e i x)) :=
    And.intro (b.force hv hij hv'.symm (miss_symm hu) hh.1)
      (b.force hv hij hv'.symm (miss_symm hu) hh.2)
  rcases grid (b.apart j hac) (h k hik hjk p hp) (h l hil hjl q hq) (h m him hjm r hr)
    (b.force hik hil hkl (miss_symm hp) (miss_symm hq))
    (b.force hil him hlm (miss_symm hq) (miss_symm hr))
    (b.force hik him hkm (miss_symm hp) (miss_symm hr)) with h'|h'|h'
  · exact hn k l hkl ⟨p,q,h'⟩
  · exact hn k m hkm ⟨p,r,h'⟩
  · exact hn l m hlm ⟨q,r,h'⟩

private theorem Same.trans {a b c : J × J} (h : Same a b) (t : Same b c) : Same a c := by
  grind only [Same]

private theorem Same.hit {a b c : J × J} (h : Same a b) (t : Hit b c) : Hit a c := by
  by_contra ht
  exact h.symm.avoid ht t

private theorem common_vertex {u v : J × J} (hh : Hit u v) (hs : ¬ Same u v) :
    ∃ x y z, Same (x,y) u ∧ Same (x,z) v ∧ y ≠ z := by
  rcases hh with a|a|a|a
  · exact ⟨u.1,u.2,v.2,by grind only [Same]⟩
  · exact ⟨u.1,u.2,v.1,by grind only [Same]⟩
  · exact ⟨u.2,u.1,v.2,by grind only [Same]⟩
  · exact ⟨u.2,u.1,v.1,by grind only [Same]⟩

private theorem common_side {a b : J × J} {x y z : J} (h : y ≠ z) (hab : ¬ Hit a b)
    (ha : Hit (x,y) a) (hb : Hit (x,y) b) (hc : Hit (x,z) a) (hd : Hit (x,z) b) :
    Same a (y,z) ∨ Same b (y,z) := by
  grind only [Hit, Same]

-- Suppose two distinct intersecting edges both cross each of two disjoint
-- pairs. Their two non-common endpoints must form an edge in both pairs.
private theorem common_pair {a b c d u v : J × J} (hab : ¬ Hit a b) (hcd : ¬ Hit c d)
    (hu : Hit u a ∧ Hit u b ∧ Hit u c ∧ Hit u d)
    (hv : Hit v a ∧ Hit v b ∧ Hit v c ∧ Hit v d)
    (hh : Hit u v) (hs : ¬ Same u v) :
    Same a c ∨ Same a d ∨ Same b c ∨ Same b d := by
  obtain ⟨x,y,z,hu',hv',hne⟩ := common_vertex hh hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hu
  obtain ⟨h₅,h₆,h₇,h₈⟩ := hv
  have h := common_side hne hab (hu'.hit h₁) (hu'.hit h₂) (hv'.hit h₅) (hv'.hit h₆)
  have t := common_side hne hcd (hu'.hit h₃) (hu'.hit h₄) (hv'.hit h₇) (hv'.hit h₈)
  rcases h with h|h <;> rcases t with t|t
  · exact .inl (h.trans t.symm)
  · exact .inr (.inl (h.trans t.symm))
  · exact .inr (.inr (.inl (h.trans t.symm)))
  · exact .inr (.inr (.inr (h.trans t.symm)))

private theorem second_shared (b : Bad e) (hij : i ≠ j) {x y} (h : Same (e i x) (e j y)) :
    ∃ a c, a ≠ x ∧ c ≠ y ∧ Same (e i a) (e j c) := by
  obtain ⟨k,l,m,hik,hil,him,hjk,hjl,hjm,hkl,hkm,hlm⟩ := three_others hij
  obtain ⟨p,hp⟩ := avoid b k (e i x)
  obtain ⟨q,hq⟩ := avoid b l (e i x)
  obtain ⟨r,hr⟩ := avoid b m (e i x)
  obtain ⟨a,a',ha,ha',haa⟩ := two_others x
  obtain ⟨c,c',hc,hc',hcc⟩ := two_others y
  let P (u : J × J) := Hit u (e i a) ∧ Hit u (e i a') ∧ Hit u (e j c) ∧ Hit u (e j c')
  have test (v : Fin 5) (hv : i ≠ v) (hv' : j ≠ v) (u : Fin 3) (hu : ¬ Hit (e v u) (e i x)) :
      P (e v u) := by
    have hfi (z : Fin 3) (hz : z ≠ x) :=
      b.force hv' hij.symm hv.symm (h.symm.avoid (miss_symm hu)) (h.symm.avoid (b.apart i hz.symm))
    have hfj (z : Fin 3) (hz : z ≠ y) :=
      b.force hv hij hv'.symm (miss_symm hu) (h.avoid (b.apart j hz.symm))
    exact ⟨hfi a ha, hfi a' ha', hfj c hc, hfj c' hc'⟩
  have hp' := test k hik hjk p hp
  have pair : ∃ u, P u ∧ Hit (e k p) u ∧ ¬ Same (e k p) u := by
    by_cases hq' : Same (e k p) (e l q)
    · exact ⟨e m r, test m him hjm r hr, b.force hik him hkm (miss_symm hp) (miss_symm hr),
        no_three b hkl hkm hlm hq'⟩
    · exact ⟨e l q, test l hil hjl q hq, b.force hik hil hkl (miss_symm hp) (miss_symm hq), hq'⟩
  obtain ⟨u,hu,hh,hs⟩ := pair
  rcases common_pair (b.apart i haa) (b.apart j hcc) hp' hu hh hs with h'|h'|h'|h'
  · exact ⟨a,c,ha,hc,h'⟩
  · exact ⟨a,c',ha,hc',h'⟩
  · exact ⟨a',c,ha',hc,h'⟩
  · exact ⟨a',c',ha',hc',h'⟩

-- Of any two edges of i at least one also belongs to j. If both missed
-- an edge of k, use its two disjoint partners in i and j for a rainbow.
private theorem cross_of_repetition (b : Bad e) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (s : Shares e i j) : Cross e k i := by
  obtain ⟨x,y,h⟩ := s
  obtain ⟨u,v,hu,_,h'⟩ := second_shared b hij h
  intro z p q hpq
  by_contra! hh
  have bad {a c : Fin 3} (he : Same (e i a) (e j c))
      (ha : a = p ∨ a = q) : False := by
    rcases ha with rfl|rfl
    · exact he.symm.avoid (b.apart i hpq)
        (b.force hjk.symm hik.symm hij.symm (miss_symm (he.symm.avoid (miss_symm hh.1))) hh.2)
    · exact he.symm.avoid (b.apart i hpq.symm)
        (b.force hjk.symm hik.symm hij.symm (miss_symm (he.symm.avoid (miss_symm hh.2))) hh.1)
  have h₁ := bad h
  have h₂ := bad h'
  have hxp : x ≠ p := fun h => h₁ (.inl h)
  have hxq : x ≠ q := fun h => h₁ (.inr h)
  have hup : u ≠ p := fun h => h₂ (.inl h)
  have huq : u ≠ q := fun h => h₂ (.inr h)
  omega

-- Among the other three colours some pair shares no edge.
private theorem reduce_three (b : Bad e) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Cross e j i ∧ Cross e k i ∧ ¬ Shares e j k := by
  by_cases hs : ∃ i j, i ≠ j ∧ Shares e i j
  · obtain ⟨u,v,huv,h⟩ := hs
    obtain ⟨r,s,t,hur,hus,hut,hvr,hvs,hvt,hrs,hrt,hst⟩ := three_others huv
    have hr := cross_of_repetition b huv hur hvr h
    by_cases h' : Shares e r s
    · exact ⟨u,r,t,hur,hut,hrt,hr,cross_of_repetition b huv hut hvt h,
        fun he => hst (partner b hrs hrt h' he)⟩
    · exact ⟨u,r,s,hur,hus,hrs,hr,cross_of_repetition b huv hus hvs h,h'⟩
  · push Not at hs
    exact ⟨0,1,2,by decide,by decide,by decide,cross_if_no_repetition b (by decide) hs,
      cross_if_no_repetition b (by decide) hs, hs 1 2 (by decide)⟩

private def Has (p : J × J) (x : J) : Prop := p.1 = x ∨ p.2 = x

private def Agree (a p q : J × J) : Prop := ∃ x : J, Has a x ∧ Has p x ∧ Has q x

private theorem contained {a b p : J × J} {x : J} (hab : ¬ Hit a b)
    (ha : Hit p a) (hb : Hit p b) (hx : Has p x) : Has a x ∨ Has b x := by
  grind only [Hit, Has]

private theorem agree_some {a b p q : J × J} (hab : ¬ Hit a b)
    (ha : Hit p a) (hb : Hit p b) (hpq : Hit p q) : Agree a p q ∨ Agree b p q := by
  obtain ⟨x,hx,hx'⟩ : ∃ x, Has p x ∧ Has q x := by
    rcases hpq with h|h|h|h
    · exact ⟨p.1,.inl rfl,.inl h.symm⟩
    · exact ⟨p.1,.inl rfl,.inr h.symm⟩
    · exact ⟨p.2,.inr rfl,.inl h.symm⟩
    · exact ⟨p.2,.inr rfl,.inr h.symm⟩
  exact (contained hab ha hb hx).imp (fun h => ⟨x,h,hx,hx'⟩) (fun h => ⟨x,h,hx,hx'⟩)

private theorem agree_unique {a b p q : J × J} (hab : ¬ Hit a b) (hne : ¬ Same p q)
    (ha : Agree a p q) (hb : Agree b p q) : False := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  grind (splits := 16) only [Hit, Has, Same]

private theorem agree_transfer {a p q u v : J × J} (hp : ¬ Hit p u) (hq : ¬ Hit q v)
    (hu : Hit u a) (hv : Hit v a) (h : Agree a p q) : Agree a u v := by
  obtain ⟨x,hx⟩ := h
  by_cases hxa : a.1 = x
  · exact ⟨a.2,.inr rfl, by grind only [Hit, Has]⟩
  · exact ⟨a.1,.inl rfl, by grind only [Hit, Has]⟩

-- Index the edges of each of the two other matchings by the edge of i
-- they avoid. At each index they must agree at exactly one of the other
-- two pairs of i. Agreement at a pair holds at both incident indices, an
-- impossibility for a triangle.
private theorem impossible (b : Bad e) : False := by
  obtain ⟨i,j,k,hij,hik,hjk,hj,hk,hnot⟩ := reduce_three b
  choose p hp using fun r => avoid b j (e i r)
  choose q hq using fun r => avoid b k (e i r)
  have hitp {r s : Fin 3} (h : r ≠ s) : Hit (e j (p r)) (e i s) :=
    (hj _ r s h).resolve_left (hp r)
  have hitq {r s : Fin 3} (h : r ≠ s) : Hit (e k (q r)) (e i s) :=
    (hk _ r s h).resolve_left (hq r)
  let A (r s : Fin 3) := Agree (e i s) (e j (p r)) (e k (q r))
  have flip (r s u : Fin 3) (hrs : r ≠ s) (hru : r ≠ u) (hsu : s ≠ u) :
      A r s ↔ ¬ A r u := by
    have h := b.force hij hik hjk (miss_symm (hp r)) (miss_symm (hq r))
    exact ⟨agree_unique (b.apart i hsu) (fun h' => hnot ⟨p r, q r, h'⟩),
      fun hn => (agree_some (b.apart i hsu) (hitp hrs) (hitp hru) h).resolve_right hn⟩
  have both (r s u : Fin 3) (hrs : r ≠ s) (hru : r ≠ u) (hsu : s ≠ u) :
      A r u ↔ A s u := by
    have h₁ : p r ≠ p s := fun he => hp s (he ▸ hitp hrs)
    have h₂ : q r ≠ q s := fun he => hq s (he ▸ hitq hrs)
    exact ⟨agree_transfer (b.apart j h₁) (b.apart k h₂) (hitp hsu) (hitq hsu),
      agree_transfer (b.apart j h₁.symm) (b.apart k h₂.symm) (hitp hru) (hitq hru)⟩
  have f₀ := flip 0 1 2 (by decide) (by decide) (by decide)
  have f₁ := flip 1 2 0 (by decide) (by decide) (by decide)
  have f₂ := flip 2 0 1 (by decide) (by decide) (by decide)
  have g₀ := both 1 2 0 (by decide) (by decide) (by decide)
  have g₁ := both 2 0 1 (by decide) (by decide) (by decide)
  have g₂ := both 0 1 2 (by decide) (by decide) (by decide)
  grind only

private theorem take_three (e : Fin 5 → Fin 3 → Bool → J)
    (h : ∀ i, Function.Injective (fun p : Fin 3 × Bool => e i p.1 p.2))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x y z : Fin 3}
    (hxy : ¬ Hit (e i x false, e i x true) (e j y false, e j y true))
    (hxz : ¬ Hit (e i x false, e i x true) (e k z false, e k z true))
    (hyz : ¬ Hit (e j y false, e j y true) (e k z false, e k z true)) :
    ∃ i : Fin 3 → Fin 5, Function.Injective i ∧ ∃ j : Fin 3 → Fin 3,
      Function.Injective (fun p : Fin 3 × Bool => e (i p.1) (j p.1) p.2) := by
  refine ⟨![i,j,k], ?_, ![x,y,z], ?_⟩
  · intro a c
    fin_cases a <;> fin_cases c <;> simp [hij,hik,hjk,hij.symm,hik.symm,hjk.symm]
  · rintro ⟨a,r⟩ ⟨c,s⟩
    by_cases hac : a = c
    · subst c
      intro he
      have ht := h (![i,j,k] a) (a₁ := (![x,y,z] a, r)) (a₂ := (![x,y,z] a, s)) he
      have hrs : r = s := congrArg Prod.snd ht
      exact Prod.ext rfl hrs
    · simp only [Hit] at hxy hxz hyz
      fin_cases a <;> fin_cases c <;> simp at hac ⊢
      all_goals cases r <;> cases s <;> grind only

end Rainbow

open Rainbow

variable {J : Type*}

/-- Five matchings of size three have three pairwise disjoint edges
from different matchings. Repeated colours' edge sets are allowed. -/
public theorem rainbow (e : Fin 5 → Fin 3 → Bool → J)
    (h : ∀ i, Function.Injective (fun p : Fin 3 × Bool => e i p.1 p.2)) :
    ∃ i : Fin 3 → Fin 5, Function.Injective i ∧ ∃ j : Fin 3 → Fin 3,
      Function.Injective (fun p : Fin 3 × Bool => e (i p.1) (j p.1) p.2) := by
  by_contra no
  refine impossible (e := fun i j => (e i j false, e i j true)) ⟨?_, ?_, ?_⟩
  · intro i j he
    have ht := h i (a₁ := (j,false)) (a₂ := (j,true)) he
    simp at ht
  · intro i j k hjk
    have hd (r s : Bool) : e i j r ≠ e i k s :=
      fun he => hjk (congrArg Prod.fst (h i (a₁ := (j,r)) (a₂ := (k,s)) he))
    exact fun he => he.elim (hd false false)
      (fun hv => hv.elim (hd false true) (fun hw => hw.elim (hd true false) (hd true true)))
  · intro i j k hij hik hjk x y z
    by_contra! hn
    exact no (take_three e h hij hik hjk hn.1 hn.2.1 hn.2.2)

end QuadraticMultiplication.Gap
