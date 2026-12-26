module

public import QuadraticMultiplication.Contraction

/-!
# Independence at equality in the rank growth bound

At a nonzero vector, any column must have at least the preceding rank many
nonzero entries. When the new length leaves room for only `d-1` vanishing
entries, every choice of `d` entries on a given axis supplies independent
linear forms.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    {l : K →ₗ[F] F} {s n : ℕ} {f : Fin s → Fin (n+2) → (K →ₗ[F] F)}

/-- The support bound holds on any labelled axis. -/
theorem rank_le_axis_support (hl : l ≠ 0)
    (hf : ∀ x : Fin (n+2) → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (i : Fin (n+2)) {a : K} (ha : a ≠ 0) :
    rank l (n+1) ≤ {j | f j i a ≠ 0}.ncard := by
  let σ := Equiv.swap (0 : Fin (n+2)) i
  let h := fun j k => f j (σ k)
  have he (x : Fin (n+2) → K) : l (∏ k, x k) = ∑ j, ∏ k, h j k (x k) := by
    have hx := hf (x ∘ σ.symm)
    rw [Function.comp_def, Equiv.prod_comp σ.symm x] at hx
    rw [hx]
    exact Finset.sum_congr rfl fun j _ =>
      (Fintype.prod_equiv σ _ _ fun k => by simp [h]).symm
  simpa only [h, σ, Equiv.swap_apply_left] using rank_le_support hl h he ha

/-- It suffices that the length attain the one-step lower bound. -/
theorem independent_of_minimal_step (hl : l ≠ 0)
    (hf : ∀ x : Fin (n+2) → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (hs : s ≤ rank l (n+1) + (finrank F K - 1)) (i : Fin (n+2))
    (e : Fin (finrank F K) ↪ Fin s) :
    LinearIndependent F (fun j => f (e j) i) := by
  let A : K →ₗ[F] (Fin (finrank F K) → F) := LinearMap.pi (fun j => f (e j) i)
  have hinj : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).mpr fun x hx => ?_
    by_contra hn
    let S := {j | f j i x ≠ 0}
    have hw : rank l (n+1) ≤ S.ncard := rank_le_axis_support hl hf i hn
    have hsub : Set.range e ⊆ Sᶜ := by
      rintro _ ⟨j, rfl⟩
      exact fun h => h (congrFun hx j)
    have hb := Set.ncard_le_ncard hsub
    rw [Set.ncard_range_of_injective e.injective, Nat.card_fin] at hb
    have hc := Set.ncard_add_ncard_compl S
    rw [Nat.card_fin] at hc
    have hd : 0 < finrank F K := finrank_pos
    omega
  have hdim : finrank F K = finrank F (Fin (finrank F K) → F) := by simp
  have hsurj : Function.Surjective A :=
    (LinearEquiv.ofInjectiveOfFinrankEq A hinj hdim).surjective
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  obtain ⟨x, hx⟩ := hsurj (Pi.single j 1)
  have he (k) : f (e k) i x = if k = j then 1 else 0 := (congrFun hx k).trans (Pi.single_apply _ _ _)
  have h := DFunLike.congr_fun hg x
  simpa [LinearMap.sum_apply, he] using h

/-- Attaining the iterated linear lower bound forces independence on every axis. -/
theorem independent_of_minimal_length (hl : l ≠ 0)
    (hf : ∀ x : Fin (n+2) → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i))
    (hs : s = 1 + (n+1) * (finrank F K - 1)) (i : Fin (n+2))
    (e : Fin (finrank F K) ↪ Fin s) :
    LinearIndependent F (fun j => f (e j) i) := by
  refine independent_of_minimal_step hl hf ?_ i e
  rw [hs, Nat.succ_mul, ← Nat.add_assoc]
  exact Nat.add_le_add_right (rank_lower hl n) _

end QuadraticMultiplication
