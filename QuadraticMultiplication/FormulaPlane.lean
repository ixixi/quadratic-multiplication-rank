module

public import QuadraticMultiplication.FormulaData

/-!
# The projective line determined by a formula

The reciprocals of all output vectors lie on a single projective line.
The ratios of a basis of its plane generate K, even over an infinite field.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication.Formula
open Module Finset

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {n s : ℕ}
    [FiniteDimensional F K] {D : Formula F K n s}
    (hs : s = 1 + n * (finrank F K - 1))
    {u : Fin s → Kˣ} {g : Fin n → Ray F K}

omit [FiniteDimensional F K] in
private theorem size (hn : 2 ≤ n) (hd : 2 ≤ finrank F K)
    (hs : s = 1 + n * (finrank F K - 1)) : finrank F K + 1 ≤ s := by
  have := Nat.mul_le_mul_right (finrank F K - 1) hn
  omega

include hs

/-- d nonzero inputs whose evaluations are diagonal on T give an
explicit expansion valid for every element of the extension. -/
theorem expansion (D : Formula F K n s) (i : Fin n) {T : Finset (Fin s)}
    (hT : T.card = finrank F K) (z : Fin s → Kˣ)
    (hz : ∀ a ∈ T, ∀ j ∈ T.erase a, D.form j i (z a) = 0) (x : K) :
    x = ∑ a ∈ T, (D.form a i x / D.form a i (z a)) • (z a : K) := by
  rw [← sub_eq_zero]
  apply D.no_common hs i hT
  intro j hj
  have hne : D.form j i (z j) ≠ 0 :=
    (D.exact_zeros hs i (by rw [card_erase_of_mem hj,hT]) (hz j hj) j).not.mpr
      (notMem_erase _ _)
  rw [map_sub, map_sum, sum_eq_single_of_mem j hj]
  · rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hne,sub_self]
  intro a ha h
  rw [map_smul, hz a ha j (mem_erase.mpr ⟨h.symm,hj⟩), smul_zero]

omit [FiniteDimensional F K] in
private theorem avoid (hn : 2 ≤ n) (hd : 2 ≤ finrank F K) (a b j : Fin s) :
    ∃ H : Finset (Fin s), H.card = finrank F K - 2 ∧ a ∉ H ∧ b ∉ H ∧ j ∉ H := by
  have h := size hn hd hs
  have hsize : finrank F K - 2 ≤ ({a,b,j} : Finset (Fin s))ᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    have := card_insert_le a ({b,j} : Finset (Fin s))
    have := card_insert_le b ({j} : Finset (Fin s))
    have := card_singleton j
    omega
  obtain ⟨S, hsub, hcard⟩ := exists_subset_card_eq hsize
  exact ⟨S, hcard, fun h => mem_compl.mp (hsub h) (by simp),
    fun h => mem_compl.mp (hsub h) (by simp), fun h => mem_compl.mp (hsub h) (by simp)⟩

private theorem scaled (h : D.Matches (fun j => ray F (u j)) g) (i : Fin n)
    (hd : 2 ≤ finrank F K) {H : Finset (Fin s)} (hH : H.card = finrank F K - 2) :
    ∃ c : Kˣ, ∀ j ∉ H, ∀ a, D.form a i ((c : K) * u j) = 0 ↔ a ∈ H ∨ a = j := by
  obtain ⟨c,hc⟩ := ray_surjective F K (g i * ∏ j ∈ H, ray F (u j))
  refine ⟨c, fun j hj a => ?_⟩
  have hS : (insert j H).card = finrank F K - 1 := by
    rw [card_insert_of_notMem hj]
    omega
  have hx := (h i _ hS (c * u j)).mpr (by
    rw [map_mul,hc,prod_insert hj,mul_comm (ray F (u j))]
    exact mul_assoc (g i) (∏ a ∈ H, ray F (u a)) (ray F (u j)))
  simpa only [Units.val_mul,mem_insert, or_comm] using D.exact_zeros hs i hS hx a

/-- Distinct node directions are forced by the exact zero sets. -/
theorem Matches.injective (h : D.Matches (fun j => ray F (u j)) g)
    (hn : 2 ≤ n) (hd : 2 ≤ finrank F K) :
    Function.Injective (fun j => ray F (u j)) := by
  let i : Fin n := ⟨0,by omega⟩
  intro a b he
  by_contra hab
  obtain ⟨H,hH,ha,hb,_⟩ := avoid hs hn hd a b b
  obtain ⟨c,hc⟩ := scaled hs h i hd hH
  obtain ⟨t,ht⟩ := (ray_eq_iff F (u a) (u b)).mp he
  apply ((hc b hb a).not.mpr (not_or.mpr ⟨ha,hab⟩))
  rw [← ht, mul_smul_comm, map_smul, (hc a ha a).mpr (Or.inr rfl), smul_zero]

/-- Any three nodes lie on a line, as witnessed by an input
killing d−2 other rows. -/
theorem Matches.collinear (h : D.Matches (fun j => ray F (u j)) g)
    (hn : 2 ≤ n) (hd : 2 ≤ finrank F K) {a b : Fin s} (hab : a ≠ b) (j : Fin s) :
    (u j : K) ∈ Submodule.span F ({(u a : K), (u b : K)} : Set K) := by
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨H,hH,ha,hb,hj⟩ := avoid hs hn hd a b j
  obtain ⟨c,hc⟩ := scaled hs h i hd hH
  let X := fun k => (c : K) * u k
  have haa : D.form a i (X a) = 0 := (hc a ha a).mpr (Or.inr rfl)
  have hbb : D.form b i (X b) = 0 := (hc b hb b).mpr (Or.inr rfl)
  have hab' : D.form a i (X b) ≠ 0 := (hc b hb a).not.mpr (not_or.mpr ⟨ha,hab⟩)
  have hba' : D.form b i (X a) ≠ 0 := (hc a ha b).not.mpr (not_or.mpr ⟨hb,hab.symm⟩)
  refine Submodule.mem_span_pair.mpr
    ⟨D.form b i (X j) / D.form b i (X a), D.form a i (X j) / D.form a i (X b), ?_⟩
  symm
  apply mul_left_cancel₀ c.ne_zero
  rw [mul_add, mul_smul_comm, mul_smul_comm, ← sub_eq_zero]
  apply D.no_common hs i (T := insert a (insert b H))
  · rw [card_insert_of_notMem (by simp [ha,hab]), card_insert_of_notMem hb]
    omega
  · intro k hk
    rw [map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero]
    simp only [mem_insert] at hk
    rcases hk with rfl | rfl | hk
    · change D.form k i (X j) = _ * D.form k i (X k) + _ * D.form k i (X b)
      rw [haa,mul_zero,zero_add,div_mul_cancel₀ _ hab']
    · change D.form k i (X j) = _ * D.form k i (X a) + _ * D.form k i (X k)
      rw [hbb,mul_zero,add_zero,div_mul_cancel₀ _ hba']
    · rw [(hc j hj k).mpr (Or.inl hk), (hc a ha k).mpr (Or.inl hk),
        (hc b hb k).mpr (Or.inl hk), mul_zero, mul_zero, zero_add]

omit hs in
theorem ratios (W : Submodule F K) (hw : finrank F W = 2)
    {e f : Kˣ} (he : (e : K) ∈ W) (hf : (f : K) ∈ W) (hne : ray F e ≠ ray F f)
    (x : K) (hx : x ∈ W) :
    x / (e : K) ∈ IntermediateField.adjoin F ({(f : K) / (e : K)} : Set K) := by
  let M := IntermediateField.adjoin F ({(f : K) / (e : K)} : Set K)
  rw [← span_eq_plane hw he hf hne] at hx
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hx
  rw [add_div, smul_div_assoc, smul_div_assoc, div_self e.ne_zero]
  exact M.add_mem (M.toSubalgebra.smul_mem M.one_mem a)
    (M.toSubalgebra.smul_mem (IntermediateField.mem_adjoin_simple_self F _) b)

/-- The line containing the nodes has a generating basis ratio for
every choice of ordered basis. -/
theorem Matches.generates (h : D.Matches (fun j => ray F (u j)) g)
    (hn : 2 ≤ n) (hd : 2 ≤ finrank F K) (W : Submodule F K) (hw : finrank F W = 2)
    (hu : ∀ j, (u j : K) ∈ W) (e f : Kˣ) (he : (e : K) ∈ W) (hf : (f : K) ∈ W)
    (hne : ray F e ≠ ray F f) :
    IntermediateField.adjoin F ({(f : K) / (e : K)} : Set K) = ⊤ := by
  let M := IntermediateField.adjoin F ({(f : K) / (e : K)} : Set K)
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨T,_,ht⟩ := exists_subset_card_eq
    (show finrank F K ≤ (univ : Finset (Fin s)).card by
      rw [card_univ,Fintype.card_fin]; exact (Nat.le_succ _).trans (size hn hd hs))
  obtain ⟨c,hc⟩ := ray_surjective F K (g i)
  let z := fun a => c * ∏ k ∈ T.erase a, u k
  have hz (a) (ha : a ∈ T) : ∀ j ∈ T.erase a, D.form j i (z a) = 0 := by
    apply (h i (T.erase a) (by rw [card_erase_of_mem ha,ht]) (z a)).mpr
    rw [show z a = _ from rfl, map_mul,hc,map_prod]
  let r := (c : K) * (e : K) ^ (finrank F K - 1)
  have hr : r ≠ 0 := mul_ne_zero c.ne_zero (pow_ne_zero _ e.ne_zero)
  have hM (a) (ha : a ∈ T) : (z a : K) / r ∈ M := by
    have ee : (z a : K) / r = ∏ k ∈ T.erase a, (u k : K) / (e : K) := by
      change Units.coeHom K (c * ∏ k ∈ T.erase a, u k) / _ = _
      rw [map_mul,map_prod,prod_div_distrib,prod_const,card_erase_of_mem ha,ht]
      exact mul_div_mul_left _ _ c.ne_zero
    rw [ee]
    exact M.prod_mem fun k _ => ratios W hw he hf hne _ (hu k)
  apply top_unique
  intro x _
  have ex := congrArg (fun y => y / r) (D.expansion hs i ht z hz (x * r))
  simp only [mul_div_cancel_right₀ _ hr] at ex
  rw [ex, div_eq_mul_inv _ r, Finset.sum_mul]
  simp only [smul_div_assoc, ← div_eq_mul_inv]
  exact M.sum_mem fun a ha => M.toSubalgebra.smul_mem (hM a ha) _

end QuadraticMultiplication.Formula
