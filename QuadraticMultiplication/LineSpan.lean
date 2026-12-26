module

public import QuadraticMultiplication.PrimitiveLines

/-! # Two distinct directions determine a projective line -/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

theorem span_pair_units {e f : Kˣ} (hne : ray F e ≠ ray F f) :
    finrank F (Submodule.span F ({(e : K), (f : K)} : Set K)) = 2 := by
  let v : Fin 2 → K := ![(e : K), (f : K)]
  have hi : LinearIndependent F v := linearIndependent_fin2.mpr
    ⟨f.ne_zero, fun a h => hne ((ray_eq_iff F f e).mpr ⟨a, h⟩).symm⟩
  have hr : Set.range v = {(e : K), (f : K)} := by
    ext x
    simp [v, or_comm]
  rw [← hr, finrank_span_eq_card hi, Fintype.card_fin]

theorem span_eq_plane [FiniteDimensional F K] {W : Submodule F K} (hW : finrank F W = 2)
    {e f : Kˣ} (he : (e : K) ∈ W) (hf : (f : K) ∈ W) (hne : ray F e ≠ ray F f) :
    Submodule.span F ({(e : K), (f : K)} : Set K) = W :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.pair_subset he hf))
    ((span_pair_units hne).trans hW.symm)

end QuadraticMultiplication
