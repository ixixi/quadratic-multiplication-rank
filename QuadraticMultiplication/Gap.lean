module

public import QuadraticMultiplication.GapCover

/-!
# Two collisions beyond the interpolation threshold
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Finset Module

namespace Gap
variable {I J L : Type*} {g : I → J → L}

/-- Two different axes carry disjoint collisions. Otherwise, fixing one axis
would force every other axis to pair the first vertex with one of two
possible partners, and the same selected pair cannot occur twice. -/
private theorem disjoint_collisions [Fintype I] (hi : 4 ≤ Fintype.card I)
    (pairs : ∀ i : I, ∃ a b c d : J, a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧
      b ≠ c ∧ b ≠ d ∧ g i a = g i b ∧ g i c = g i d) :
    ∃ i k : I, i ≠ k ∧ ∃ a b c d : J, a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧
      b ≠ c ∧ b ≠ d ∧ g i a = g i b ∧ g k c = g k d := by
  classical
  by_contra no
  have hit (i k : I) (hik : i ≠ k) (a b c d : J) (hab : a ≠ b) (hcd : c ≠ d)
      (hx : g i a = g i b) (hy : g k c = g k d) :
      a = c ∨ a = d ∨ b = c ∨ b = d := by
    by_contra! hn
    exact no ⟨i,k,hik,a,b,c,d,hab,hcd,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2,hx,hy⟩
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let i : I := Classical.choice this
  obtain ⟨a,b,c,d,hab,hcd,hac,had,hbc,hbd,hx,hy⟩ := pairs i
  have partner (k : I) (hk : k ≠ i) :
      ∃ v : J, (v = c ∨ v = d) ∧ g k a = g k v ∧
        ∃ p q, p ≠ q ∧ a ≠ p ∧ a ≠ q ∧ v ≠ p ∧ v ≠ q ∧ g k p = g k q := by
    obtain ⟨p,q,r,s,hpq,hrs,hpr,hps,hqr,hqs,hp,hr⟩ := pairs k
    have h1 := hit i k hk.symm a b p q hab hpq hx hp
    have h2 := hit i k hk.symm a b r s hab hrs hx hr
    have h3 := hit i k hk.symm c d p q hcd hpq hy hp
    have h4 := hit i k hk.symm c d r s hcd hrs hy hr
    have : a = p ∨ a = q ∨ a = r ∨ a = s := by grind only
    rcases this with h|h|h|h
    · exact ⟨q, by grind only, by grind only, r,s,hrs,by grind only,by grind only,hqr,hqs,hr⟩
    · exact ⟨p, by grind only, by grind only, r,s,hrs,by grind only,by grind only,hpr,hps,hr⟩
    · exact ⟨s, by grind only, by grind only, p,q,hpq,by grind only,by grind only,hps.symm,hqs.symm,hp⟩
    · exact ⟨r, by grind only, by grind only, p,q,hpq,by grind only,by grind only,hpr.symm,hqr.symm,hp⟩
  let V := (univ : Finset I).erase i
  have hp (k : ↥V) := partner k.val (mem_erase.mp k.property).1
  choose v hv hpair hother using hp
  have hc : #({c,d} : Finset J) < #(univ : Finset ↥V) := by
    rw [card_pair hcd, card_univ, Fintype.card_coe, show #V = Fintype.card I - 1 by simp [V]]
    omega
  obtain ⟨k,_,m,_,hkm,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := v) (fun k _ => show v k ∈ ({c,d} : Finset J) from by simpa using hv k)
  have hne : k.val ≠ m.val := fun e => hkm (Subtype.ext e)
  have ha : a ≠ v k := by rcases hv k with h|h <;> grind only
  have hxm := hpair m
  rw [← he] at hxm
  obtain ⟨p,q,hpq,hap,haq,hvp,hvq,hp⟩ := hother k
  exact no ⟨m.val,k.val,hne.symm,a,v k,p,q,ha,hpq,hap,haq,hvp,hvq,hxm,hp⟩

/-- With at least two more rows than labels and at least four axes one
can cover at least two more rows than the number of axes used. -/
theorem two_extra [Fintype I] [Fintype J] [Fintype L]
    (hi : 4 ≤ Fintype.card I) (hj : Fintype.card L + 2 ≤ Fintype.card J)
    (g : I → J → L) :
    ∃ (A : Finset I) (c : I → L) (R : Finset J),
      #A ≤ 2 ∧ #A + 2 ≤ #R ∧ ∀ j ∈ R, ∃ i ∈ A, g i j = c i := by
  classical
  by_cases triple : ∃ (i : I) (a b c : J), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      g i a = g i b ∧ g i a = g i c
  · obtain ⟨i,a,b,c,hab,hac,hbc,hb,hc⟩ := triple
    refine ⟨{i}, fun _ => g i a, {a,b,c}, by simp, ?_, ?_⟩
    · simp [card_insert_of_notMem, hab,hac,hbc]
    · simp [← hb, ← hc]
  have pairs (i : I) : ∃ a b c d : J, a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧
      b ≠ c ∧ b ≠ d ∧ g i a = g i b ∧ g i c = g i d := by
    obtain ⟨a,b,hab,hb⟩ := Fintype.exists_ne_map_eq_of_card_lt (g i) (by omega)
    have hcard : #(univ : Finset L) < #((univ : Finset J).erase a) := by
      simp
      omega
    obtain ⟨c,hc,d,hd,hcd,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      hcard (f := g i) (fun _ _ => mem_univ _)
    have hac := (mem_erase.mp hc).1.symm
    have had := (mem_erase.mp hd).1.symm
    refine ⟨a,b,c,d,hab,hcd,hac,had,?_,?_,hb,he⟩
    · rintro rfl
      exact triple ⟨i,a,b,d,hab,had,hcd,hb,hb.trans he⟩
    · rintro rfl
      exact triple ⟨i,a,b,c,hab,hac,hcd.symm,hb,hb.trans he.symm⟩
  obtain ⟨i,k,hik,a,b,c,d,hab,hcd,hac,had,hbc,hbd,hb,hd⟩ :=
    disjoint_collisions hi pairs
  refine ⟨{i,k}, (fun m => if m = i then g i a else g k c), {a,b,c,d},
    by rw [card_pair hik], ?_, ?_⟩
  · rw [card_pair hik]
    simp [card_insert_of_notMem, hab,hac,had,hbc,hbd,hcd]
  · intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact ⟨i,by simp,by simp⟩
    · exact ⟨i,by simp,by simp [hb]⟩
    · exact ⟨k,by simp,by simp [hik.symm]⟩
    · exact ⟨k,by simp,by simp [hik.symm,hd]⟩

end Gap

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [Finite F] {l : K →ₗ[F] F}

/-- The extra cost is at least two from the first arity beyond the threshold. -/
theorem rank_gap_two (hl : l ≠ 0) (hd : finrank F K = 2) {t : ℕ}
    (ht : Nat.card F + 1 ≤ t) : t + 3 ≤ rank l (t+1) := by
  have hr := card_ray hd
  let : Finite (Ray F K) := Nat.finite_of_card_ne_zero (hr ▸ by omega)
  let := Fintype.ofFinite (Ray F K)
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have h4 : 4 ≤ t+1 := by omega
  by_contra! h
  have hdec := (rank_le_iff l t (t+2)).mp (by omega)
  obtain ⟨f,hf⟩ := hdec
  obtain ⟨A,c,R,hA,hR,hc⟩ := Gap.two_extra
    (by simpa using h4) (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,hr]; omega)
    (fun i j => kernelRay (f j i))
  have := cover_bound hl hd f hf A (by omega) c R hc
  omega

/-- Next-arity bounds over a finite field of order q. -/
theorem rank_gap_bounds (hl : l ≠ 0) (hd : finrank F K = 2) :
    Nat.card F + 4 ≤ rank l (Nat.card F + 2) ∧
      rank l (Nat.card F + 2) ≤ 2 * (Nat.card F + 1) :=
  ⟨rank_gap_two hl hd (t := Nat.card F + 1) le_rfl, (rank_next_bounds hl hd).2⟩

/-- Multiplication of three inputs in the four-element field has rank six. -/
theorem rank_four_of_two (hl : l ≠ 0) (hd : finrank F K = 2) (hq : Nat.card F = 2) :
    rank l 4 = 6 := by
  have h := rank_gap_bounds hl hd
  rw [hq] at h
  exact Nat.le_antisymm h.2 h.1

end QuadraticMultiplication
