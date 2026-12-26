module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The multiplication pairing of a field extension

For a nonzero linear form `l`, the pairing `(a, x) ↦ l (a * x)` is nondegenerate.
In finite dimension it identifies the extension with its dual.
-/

@[expose] public section

noncomputable section

namespace QuadraticMultiplication

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Multiplication followed by a linear form, curried in the first argument. -/
def pair (l : K →ₗ[F] F) : K →ₗ[F] K →ₗ[F] F :=
  (LinearMap.mul F K).compr₂ l

@[simp] theorem pair_apply (l : K →ₗ[F] F) (a x : K) : pair l a x = l (a * x) := rfl

theorem pair_ne_zero {l : K →ₗ[F] F} (hl : l ≠ 0) {a : K} (ha : a ≠ 0) :
    pair l a ≠ 0 := by
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp hl
  refine DFunLike.ne_iff.mpr ⟨a⁻¹ * y, ?_⟩
  rw [pair_apply, mul_inv_cancel_left₀ ha]
  exact hy

theorem pair_injective {l : K →ₗ[F] F} (hl : l ≠ 0) : Function.Injective (pair l) := by
  refine (injective_iff_map_eq_zero _).mpr fun a h ↦ ?_
  by_contra ha
  exact pair_ne_zero hl ha h

variable [FiniteDimensional F K]

/-- A nonzero linear form identifies a finite-dimensional field extension with its dual. -/
def pairEquiv {l : K →ₗ[F] F} (hl : l ≠ 0) : K ≃ₗ[F] (K →ₗ[F] F) :=
  LinearEquiv.ofInjectiveOfFinrankEq (pair l) (pair_injective hl) Subspace.dual_finrank_eq.symm

theorem existsUnique_multiplier {l m : K →ₗ[F] F} (hl : l ≠ 0) (hm : m ≠ 0) :
    ∃! a : K, a ≠ 0 ∧ pair l a = m := by
  obtain ⟨a, ha⟩ := (pairEquiv hl).surjective m
  change pair l a = m at ha
  refine ⟨a, ⟨?_, ha⟩, fun b hb ↦ pair_injective hl (hb.2.trans ha.symm)⟩
  rintro rfl
  exact hm (ha.symm.trans (map_zero _))

end QuadraticMultiplication
