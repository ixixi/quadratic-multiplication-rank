module

public import QuadraticMultiplication.PartialProducts

/-!
# The two distinguished coefficients of partial products
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication

variable {t N : ℕ} {K : Type*} [Field K]

/-- The partial products omitting the full subset. -/
def lowerSpace (z : Fin t → Fin N → K) (I : Finset (Fin t)) : Submodule K (Fin N → K) :=
  Submodule.span K ((fun J : Finset (Fin t) => ∏ i ∈ J, z i) '' {J | J ⊂ I})

/-- The partial products omitting the empty subset. -/
def upperSpace (z : Fin t → Fin N → K) (I : Finset (Fin t)) : Submodule K (Fin N → K) :=
  Submodule.span K ((fun J : Finset (Fin t) => ∏ i ∈ J, z i) '' {J | J ⊆ I ∧ J.Nonempty})

/-- A weighted configuration with two distinguished endpoint moments. -/
structure EndpointData (z : Fin t → Fin N → K) (w : Fin N → K) : Prop where
  hz : ∀ i j, z i j ≠ 0
  hw : ∀ j, w j ≠ 0
  empty : ∑ j, w j ≠ 0
  full : ∑ j, w j * (∏ i, z i) j ≠ 0
  vanish : ∀ J : Finset (Fin t), J.Nonempty → J ≠ Finset.univ →
    ∑ j, w j * (∏ i ∈ J, z i) j = 0
  masks : ∀ S : Finset (Fin N), ∑ j ∈ S, w j = 0 →
    ∑ j ∈ S, w j * (∏ i, z i) j = 0
  separate : ∀ v : Fin N → K,
    (∀ J : Finset (Fin t), ∑ j, v j * (∏ i ∈ J, z i) j = 0) → v = 0

end QuadraticMultiplication
