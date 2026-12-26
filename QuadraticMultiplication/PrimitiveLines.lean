module

public import QuadraticMultiplication.Kernel
public import Mathlib.FieldTheory.PrimitiveElement

/-! # Projective lines whose ratios generate the extension -/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication

open Module

/-- A plane in the extension such that the ratio of any ordered basis
generates the extension. -/
abbrev GeneratingLine (F K : Type*) [Field F] [Field K] [Algebra F K] :=
  {W : Submodule F K // finrank F W = 2 ∧
    ∀ e f : Kˣ, (e : K) ∈ W → (f : K) ∈ W → ray F e ≠ ray F f →
      IntermediateField.adjoin F ({(f : K) / (e : K)} : Set K) = ⊤}

/-- The projective points represented in a plane, as multiplicative directions. -/
abbrev linePoints {F K : Type*} [Field F] [Field K] [Algebra F K] (W : Submodule F K) :=
  {b : Ray F K // ∃ e : Kˣ, ray F e = b ∧ (e : K) ∈ W}

end QuadraticMultiplication
