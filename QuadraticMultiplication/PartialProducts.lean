module

public import QuadraticMultiplication.Arcs

/-!
# Coordinatewise products on subsets of axes
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication

variable {t N : ℕ} {K : Type*} [Field K]

/-- Products over all subsets of the chosen axes, including the constant vector. -/
def partialSpace (z : Fin t → Fin N → K) (I : Finset (Fin t)) : Submodule K (Fin N → K) :=
  Submodule.span K ((fun J : Finset (Fin t) => ∏ i ∈ J, z i) '' {J | J ⊆ I})

/-- Dimension over the extension field. -/
def partialDim (z : Fin t → Fin N → K) (I : Finset (Fin t)) :=
  Module.finrank K (partialSpace z I)

/-- The labelled columns differ by a single nonzero multiplier. -/
def axisProportional (z : Fin t → Fin N → K) (i k : Fin t) : Prop :=
  ∃ c : K, c ≠ 0 ∧ z i = c • z k

end QuadraticMultiplication
