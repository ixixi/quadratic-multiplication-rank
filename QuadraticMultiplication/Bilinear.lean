module

public import QuadraticMultiplication.Output

/-!
# Reciprocal output vectors of a bilinear formula of length `2d - 1` in degree `d ≥ 2`

Fix a set of `d-2` rows and kill it in the first input. Killing one more
row gives a line of possible inputs. A complementary choice in the second
input compares any two such lines by isolating one summand at a time.
After a common multiplication in the extension field, the lines contain
the inverses of the corresponding output vectors. Every three rows can
be kept outside the initial set, so all the reciprocals lie on a single
projective line.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Finset Module

namespace Bilinear

variable {F K J : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [Fintype J] {f g : J → K →ₗ[F] F} {z : J → K}
    {S : Finset J} {a b j : J}

private theorem kill (f : J → K →ₗ[F] F) (S : Finset J)
    (hS : S.card < finrank F K) :
    ∃ x : K, x ≠ 0 ∧ ∀ i ∈ S, f i x = 0 := by
  let A : K →ₗ[F] (S → F) := LinearMap.pi (fun i => f i.val)
  have hdim : finrank F (S → F) < finrank F K := by
    rw [finrank_pi, Fintype.card_coe]
    exact hS
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A) hdim)
  exact ⟨x, hx0, fun i hi => congrFun (LinearMap.mem_ker.mp hx) ⟨i, hi⟩⟩

private theorem no_common
    (hs : Fintype.card J = 2 * finrank F K - 1)
    (h : ∀ x y : K, x * y = ∑ i, (f i x * g i y) • z i)
    (hS : S.card = finrank F K) {x : K} (hx : ∀ i ∈ S, f i x = 0) :
    x = 0 := by
  classical
  have hd : 0 < finrank F K := finrank_pos
  obtain ⟨y, hy, hy'⟩ := kill g Sᶜ (by rw [card_compl]; omega)
  suffices x * y = 0 from (mul_eq_zero.mp this).resolve_right hy
  rw [h]
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ S
  · rw [hx i hi, zero_mul, zero_smul]
  · rw [hy' i (mem_compl.mpr hi), mul_zero, zero_smul]

omit [FiniteDimensional F K] in
private theorem isolate
    (h : ∀ x y : K, x * y = ∑ i, (f i x * g i y) • z i)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : ∀ i, i ≠ j → f i x = 0 ∨ g i y = 0) :
    z j ≠ 0 ∧ ∃ c : F, c ≠ 0 ∧ x * y = c • z j := by
  have he : x * y = (f j x * g j y) • z j := by
    rw [h, sum_eq_single j]
    · intro i _ hi
      rw [mul_eq_zero.mpr (hc i hi), zero_smul]
    · simp
  have hne := mul_ne_zero hx hy
  rw [he] at hne
  exact ⟨fun hz => hne (by rw [hz, smul_zero]),
    _, fun hc => hne (by rw [hc, zero_smul]), he⟩

variable [DecidableEq J]

private theorem exact_input
    (hd : 2 ≤ finrank F K) (hs : Fintype.card J = 2 * finrank F K - 1)
    (h : ∀ x y : K, x * y = ∑ i, (f i x * g i y) • z i)
    (hS : S.card = finrank F K - 2) (ha : a ∉ S) :
    ∃ x : K, x ≠ 0 ∧ ∀ i, f i x = 0 ↔ i ∈ S ∨ i = a := by
  obtain ⟨x, hx, hz⟩ := kill f (insert a S) (by rw [card_insert_of_notMem ha]; omega)
  refine ⟨x, hx, fun i => ?_⟩
  rw [or_comm, ← mem_insert]
  refine ⟨fun hi => ?_, hz i⟩
  by_contra hi'
  apply hx
  apply no_common hs h (S := insert i (insert a S))
  · rw [card_insert_of_notMem hi', card_insert_of_notMem ha]
    omega
  · intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact hi
    · exact hz k hk

private theorem compare_inputs
    (hd : 2 ≤ finrank F K) (hs : Fintype.card J = 2 * finrank F K - 1)
    (h : ∀ x y : K, x * y = ∑ i, (f i x * g i y) • z i)
    (hS : S.card = finrank F K - 2) (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b)
    {u : K} (hu : u ≠ 0) (hzu : ∀ i, f i u = 0 ↔ i ∈ S ∨ i = a) :
    z a ≠ 0 ∧ z b ≠ 0 ∧ ∀ i, f i (u * z a * (z b)⁻¹) = 0 ↔ i ∈ S ∨ i = b := by
  obtain ⟨v, hv, hzv⟩ := exact_input hd hs h hS hb
  let T := (insert a (insert b S))ᶜ
  obtain ⟨y, hy, hzy⟩ := kill g T (by
    unfold T
    rw [card_compl, card_insert_of_notMem (by simp [ha, hab]), card_insert_of_notMem hb]
    omega)
  obtain ⟨hzb, α, hα, h₁⟩ := isolate h hu hy (j := b) (by
    intro i hi
    by_cases h' : i ∈ S ∨ i = a
    · exact Or.inl ((hzu i).mpr h')
    · exact Or.inr (hzy i (by simp [T, hi, (not_or.mp h').1, (not_or.mp h').2])))
  obtain ⟨hza, β, hβ, h₂⟩ := isolate h hv hy (j := a) (by
    intro i hi
    by_cases h' : i ∈ S ∨ i = b
    · exact Or.inl ((hzv i).mpr h')
    · exact Or.inr (hzy i (by simp [T, hi, (not_or.mp h').1, (not_or.mp h').2])))
  have he : u * z a * (z b)⁻¹ = (α / β) • v := by
    apply mul_right_cancel₀ (mul_ne_zero hzb hy)
    calc
      _ = u * y * z a := by rw [← mul_assoc, inv_mul_cancel_right₀ hzb]; ac_rfl
      _ = (α / β) • (v * y * z b) := by
        rw [h₁, h₂, smul_mul_assoc, smul_mul_assoc, smul_smul, div_mul_cancel₀ _ hβ,
          mul_comm (z b)]
      _ = _ := by rw [smul_mul_assoc]; congr 1; ac_rfl
  refine ⟨hza, hzb, fun i => ?_⟩
  rw [he, map_smul, smul_eq_mul, mul_eq_zero, or_iff_right (div_ne_zero hα hβ), hzv]

private theorem normalize_inputs
    (hd : 2 ≤ finrank F K) (hs : Fintype.card J = 2 * finrank F K - 1)
    (h : ∀ x y : K, x * y = ∑ i, (f i x * g i y) • z i)
    (hS : S.card = finrank F K - 2) :
    ∃ t : K, t ≠ 0 ∧ ∀ j ∉ S, z j ≠ 0 ∧ ∀ i, f i (t * (z j)⁻¹) = 0 ↔ i ∈ S ∨ i = j := by
  have hsize : 1 < Sᶜ.card := by rw [card_compl]; omega
  obtain ⟨a, ha⟩ := card_pos.mp (lt_trans (by decide) hsize)
  obtain ⟨b, hb, hba⟩ := exists_mem_ne hsize a
  have ha' := mem_compl.mp ha
  obtain ⟨u, hu, hzu⟩ := exact_input hd hs h hS ha'
  have hza := (compare_inputs hd hs h hS ha' (mem_compl.mp hb) hba.symm hu hzu).1
  refine ⟨u * z a, mul_ne_zero hu hza, fun j hj => ?_⟩
  by_cases he : a = j
  · subst j
    rw [mul_inv_cancel_right₀ hza]
    exact ⟨hza, hzu⟩
  · exact (compare_inputs hd hs h hS ha' hj he hu hzu).2

omit [FiniteDimensional F K] in
private theorem avoid_three
    (hd : 2 ≤ finrank F K) (hs : Fintype.card J = 2 * finrank F K - 1) (a b j : J) :
    ∃ S : Finset J, S.card = finrank F K - 2 ∧ a ∉ S ∧ b ∉ S ∧ j ∉ S := by
  have hsize : finrank F K - 2 ≤ ({a,b,j} : Finset J)ᶜ.card := by
    rw [card_compl]
    have := card_insert_le a ({b,j} : Finset J)
    have := card_insert_le b ({j} : Finset J)
    have := card_singleton j
    omega
  obtain ⟨S, hsub, hcard⟩ := exists_subset_card_eq hsize
  exact ⟨S, hcard, fun h => mem_compl.mp (hsub h) (by simp),
    fun h => mem_compl.mp (hsub h) (by simp), fun h => mem_compl.mp (hsub h) (by simp)⟩

end Bilinear

open Bilinear

/-- For a formula of length `2d-1`, the output vectors are nonzero and
their inverses give distinct points on a common projective line. Any two
of the inverses span all of them. The base field can be infinite. -/
theorem reciprocal_outputs {F K J : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [Fintype J] {f g : J → K →ₗ[F] F} {z : J → K}
    (hd : 2 ≤ finrank F K) (hs : Fintype.card J = 2 * finrank F K - 1)
    (h : ∀ x y : K, x * y = ∑ i, (f i x * g i y) • z i) :
    (∀ j, z j ≠ 0) ∧
    (∀ a b, a ≠ b → ∀ c : F, (z a)⁻¹ ≠ c • (z b)⁻¹) ∧
    (∀ a b, a ≠ b → ∀ j, ∃ c e : F, (z j)⁻¹ = c • (z a)⁻¹ + e • (z b)⁻¹) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro j
    obtain ⟨S, hS, hj, _, _⟩ := avoid_three hd hs j j j
    obtain ⟨_, _, hz⟩ := normalize_inputs hd hs h hS
    exact (hz j hj).1
  · intro a b hab c he
    obtain ⟨S, hS, ha, hb, _⟩ := avoid_three hd hs a b b
    obtain ⟨t, _, hz⟩ := normalize_inputs hd hs h hS
    have hn := ((hz a ha).2 b).not.mpr (not_or.mpr ⟨hb, hab.symm⟩)
    apply hn
    rw [he, mul_smul_comm, map_smul, ((hz b hb).2 b).mpr (Or.inr rfl), smul_zero]
  · intro a b hab j
    obtain ⟨S, hS, ha, hb, hj⟩ := avoid_three hd hs a b j
    obtain ⟨t, ht, hz⟩ := normalize_inputs hd hs h hS
    let X := fun k => t * (z k)⁻¹
    have haa : f a (X a) = 0 := ((hz a ha).2 a).mpr (Or.inr rfl)
    have hbb : f b (X b) = 0 := ((hz b hb).2 b).mpr (Or.inr rfl)
    have hab' : f a (X b) ≠ 0 := ((hz b hb).2 a).not.mpr (not_or.mpr ⟨ha, hab⟩)
    have hba' : f b (X a) ≠ 0 := ((hz a ha).2 b).not.mpr (not_or.mpr ⟨hb, hab.symm⟩)
    refine ⟨f b (X j) / f b (X a), f a (X j) / f a (X b), ?_⟩
    apply mul_left_cancel₀ ht
    rw [mul_add, mul_smul_comm, mul_smul_comm, ← sub_eq_zero]
    apply no_common hs h (S := insert a (insert b S))
    · rw [card_insert_of_notMem (by simp [ha, hab]), card_insert_of_notMem hb]
      omega
    · intro k hk
      rw [map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero]
      simp only [mem_insert] at hk
      rcases hk with rfl | rfl | hk
      · change f k (X j) = _ * f k (X k) + _ * f k (X b)
        rw [haa, mul_zero, zero_add, div_mul_cancel₀ _ hab']
      · change f k (X j) = _ * f k (X a) + _ * f k (X k)
        rw [hbb, mul_zero, add_zero, div_mul_cancel₀ _ hba']
      · rw [((hz j hj).2 k).mpr (Or.inl hk), ((hz a ha).2 k).mpr (Or.inl hk),
          ((hz b hb).2 k).mpr (Or.inl hk), mul_zero, mul_zero, zero_add]

end QuadraticMultiplication
