module

public import QuadraticMultiplication
import all QuadraticMultiplication.TwoDirections

/-! # Optimal multiplication formulas and quadratic rank doubling

An n-input product over K is paired with one more variable to obtain a scalar
form on t = n + 1 labelled axes over F. All tensor decompositions below allow
unrelated factors. The classification uses actual reciprocal output directions
and the kernels of the input forms. The last classification at the doubling
step concerns only the classes having a two-direction axis.
-/

@[expose] public section
noncomputable section
namespace MultiplicationReview
open Module Finset QuadraticMultiplication

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {l : K →ₗ[F] F} {n s t N : ℕ}

/-- All possible numbers of summands in a product formula. -/
def lengths (F K : Type*) [Field F] [Field K] [Algebra F K] (n : ℕ) : Set ℕ :=
  {s | ∃ v : Fin s → K, ∃ f : Fin s → Fin n → (K →ₗ[F] F),
    ∀ x : Fin n → K, (∏ i, x i) = ∑ j, (∏ i, f j i (x i)) • v j}

/-- The ordinary tensor rank of multiplication, including the empty product. -/
def M (F K : Type*) [Field F] [Field K] [Algebra F K] (n : ℕ) := sInf (lengths F K n)

/-- An ordered decomposition of the scalar form on t axes into s products. -/
def Scalar (l : K →ₗ[F] F) (t s : ℕ) :=
  {f : Fin s → Fin t → (K →ₗ[F] F) //
    ∀ x : Fin t → K, l (∏ i, x i) = ∑ j, ∏ i, f j i (x i)}

section
variable [FiniteDimensional F K]

private theorem min_rank (hl : l ≠ 0) (n : ℕ) : M F K n = rank l (n+1) := by
  have h : IsLeast (lengths F K n) (rank l (n+1)) :=
    ⟨(rank_le_iff_multDecomposes hl n _).mp le_rfl,
     fun _ h => (rank_le_iff_multDecomposes hl n _).mpr h⟩
  exact h.csInf_eq

/-- Proposition 2.2 and Definition 2.4. The minimum is attained, and
dualizing the output preserves all feasible lengths for each nonzero l. -/
theorem duality (hl : l ≠ 0) (n : ℕ) :
    IsLeast (lengths F K n) (M F K n) ∧
    ∀ s, s ∈ lengths F K n ↔ Nonempty (Scalar l (n+1) s) := by
  rw [min_rank hl]
  refine ⟨⟨(rank_le_iff_multDecomposes hl n _).mp le_rfl,
    fun _ h => (rank_le_iff_multDecomposes hl n _).mpr h⟩, fun s => ?_⟩
  exact (multDecomposes_iff hl n s).trans
    ⟨fun ⟨f,h⟩ => ⟨⟨f,h⟩⟩, fun ⟨⟨f,h⟩⟩ => ⟨f,h⟩⟩

/-- Theorems 4.1 and 7.1. The general lower bound and its exact equality
criterion. An embedding means that the field has enough distinct elements. -/
theorem threshold (F K : Type*) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] (n : ℕ) :
    1 + n * (finrank F K - 1) ≤ M F K n ∧
    (M F K n = 1 + n * (finrank F K - 1) ↔ n ≤ 1 ∨
      (∃ θ : K, IntermediateField.adjoin F ({θ} : Set K) = ⊤) ∧
        Nonempty (Fin (n * (finrank F K - 1)) ↪ F)) := by
  obtain ⟨l,hl⟩ := exists_ne (0 : K →ₗ[F] F)
  rw [min_rank hl]
  refine ⟨rank_lower hl n, ?_⟩
  by_cases h : n ≤ 1
  · refine iff_of_true ?_ (.inl h)
    interval_cases n
    · simpa using rank_one hl
    · change rank l 2 = _
      rw [rank_two hl, one_mul]
      have := finrank_pos (R := F) (M := K)
      omega
  · rw [or_iff_right h]
    exact rank_simple_iff hl (by omega)

/-- Theorem 4.4. Griesmer recurrence in any finite degree. -/
theorem recurrence (F K : Type*) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [Finite F] (n : ℕ) :
    (∑ i ∈ range (finrank F K), M F K n ⌈/⌉ (Nat.card F ^ i)) ≤ M F K (n+1) := by
  obtain ⟨l,hl⟩ := exists_ne (0 : K →ₗ[F] F)
  rw [min_rank hl n, min_rank hl (n+1)]
  exact rank_griesmer hl n

end

/-- Nonzero elements modulo nonzero base-field scalars. -/
abbrev Direction (F K : Type*) [Field F] [Field K] [Algebra F K] :=
  Kˣ ⧸ (Units.map (algebraMap F K).toMonoidHom).range

/-- The direction of a nonzero element. -/
abbrev dir (F : Type*) [Field F] [Algebra F K] : Kˣ →* Direction F K := QuotientGroup.mk' _

/-- A plane in K such that the ratio of every ordered basis generates K over F. -/
abbrev Plane (F K : Type*) [Field F] [Field K] [Algebra F K] :=
  {W : Submodule F K // finrank F W = 2 ∧
    ∀ e f : Kˣ, (e : K) ∈ W → (f : K) ∈ W → dir F e ≠ dir F f →
      IntermediateField.adjoin F ({(f : K) / (e : K)} : Set K) = ⊤}

/-- The projective points of a subspace. -/
abbrev Points (W : Submodule F K) :=
  {b : Direction F K // ∃ e : Kˣ, dir F e = b ∧ (e : K) ∈ W}

/-- For n+1 inputs take a generating plane, s unordered points and n free shifts. -/
abbrev Data (F K : Type*) [Field F] [Field K] [Algebra F K] (n s : ℕ) :=
  (Σ W : Plane F K, Set.powersetCard (Points W.val) s) × (Fin n → Direction F K)

/-- Rescale input forms and compensate in the output, allowing any term permutation. -/
def Same (D E : Formula F K n s) : Prop :=
  ∃ σ : Equiv.Perm (Fin s), ∀ j, ∃ c : Fin n → Fˣ,
    (∀ i, E.form j i = (c i : F) • D.form (σ j) i) ∧ (∏ i, (c i : F)) • E.out j = D.out (σ j)

/-- Theorems 5.6, 5.7 and 6.4. A surjective parametrization map from formulas,
with fibers exactly the equivalence classes. Its points are the reciprocal
outputs. Each shift describes all kernels on sets of d−1 rows. -/
theorem classification [FiniteDimensional F K] (hs : s = 1 + (n+1) * (finrank F K - 1))
    (hn : 2 ≤ n+1) (hd : 2 ≤ finrank F K) :
    ∃ p : Formula F K (n+1) s → Data F K n s, Function.Surjective p ∧
      (∀ D E, Same D E ↔ p D = p E) ∧
      ∀ D, ∃ b : Fin s ↪ Points (p D).1.1.val, univ.map b = (p D).1.2.val ∧
        (∀ j, ∃ u : Kˣ, (u : K) = D.out j ∧ dir F u⁻¹ = (b j).val) ∧
        ∃ g : Fin (n+1) → Direction F K, (fun i => g i.succ) = (p D).2 ∧
          (∏ i, g i) * (∏ j, (b j).val) = 1 ∧
          ∀ i (S : Finset (Fin s)), S.card = finrank F K - 1 → ∀ x : Kˣ,
            (∀ j ∈ S, D.form j i x = 0) ↔ dir F x = g i * ∏ j ∈ S, (b j).val := by
  choose p hp using fun D : Formula F K (n+1) s => Formula.represents_exists hs D hn hd
  refine ⟨p, ?_, ?_, ?_⟩
  · intro P
    obtain ⟨D,hD⟩ := Formula.represents_surjective hs P hn hd
    exact ⟨D,(hp D).unique hs hD hd ((Formula.classes F K (n+1) s).refl D)⟩
  · intro D E
    refine ⟨fun e => (hp D).unique hs (hp E) hd e, fun h => ?_⟩
    exact (hp D).equivalent hs (by rw [h]; exact hp E)
  · intro D
    obtain ⟨⟨b,hb,eb⟩,g,eg,hg⟩ := hp D
    refine ⟨b,hb,fun j => ⟨Units.mk0 (D.out j) (D.out_ne hs j),rfl,eb j⟩,g,eg,?_,?_⟩
    · simp only [← eb]
      exact hg.normalized hs
    · intro i S hS x
      simp only [← eb]
      exact hg i S hS x

/-- Theorem 7.3. Exact class count, including zero when there are too few points. -/
theorem class_count [FiniteDimensional F K] [Finite F]
    (hs : s = 1 + n * (finrank F K - 1)) (hn : 2 ≤ n) (hd : 2 ≤ finrank F K) :
    let q := Nat.card F
    let d := finrank F K
    let D := (∑ r ∈ d.divisors, ArithmeticFunction.moebius (d/r) * (q : ℤ)^r).toNat
    ∃ R : Setoid (Formula F K n s), (∀ A B, R.r A B ↔ Same A B) ∧ Finite (Quotient R) ∧
      Nat.card (Quotient R) =
        (q^d - 1) * D / ((q^2 - 1) * (q^2 - q)) * (q+1).choose s * ((q^d - 1) / (q - 1))^(n-1) := by
  exact ⟨Formula.classes F K n s, fun _ _ => Iff.rfl,
    Formula.finite_classes hs hn hd, Formula.count hs hn hd⟩

section
variable [FiniteDimensional F K] [Finite F]

/-- Theorems 8.5, 12.2, 12.3 and Corollary 14.2. The exact threshold,
doubling step, and strict bound thereafter for quadratic extensions. -/
theorem doubling (hd : finrank F K = 2) :
    (∀ n, M F K n = n+1 ↔ n ≤ Nat.card F) ∧
    M F K (Nat.card F + 1) = 2 * (Nat.card F + 1) ∧
    (∀ n, Nat.card F + 1 < n → 2*n < M F K n) ∧
    (∀ j, 2 * (Nat.card F + 1) + 3*j ≤ M F K (Nat.card F + 1 + j)) ∧
    (∀ j, (Nat.card F + 1)^j * (2 * (Nat.card F + 1)) ≤ Nat.card F ^ j * M F K (Nat.card F + 1 + j)) := by
  obtain ⟨l,hl⟩ := exists_ne (0 : K →ₗ[F] F)
  simp only [min_rank hl]
  refine ⟨rank_eq_arity_iff hl hd, rank_doubling hl hd, ?_, ?_, ?_⟩
  · intro n hn
    have h := rank_strict_after_doubling hl hd (t := n+1) (by omega)
    omega
  · intro j
    simp only [show Nat.card F + 1 + j + 1 = Nat.card F + 2 + j by omega]
    exact rank_linear_after_doubling hl hd j
  · intro j
    simp only [show Nat.card F + 1 + j + 1 = Nat.card F + 2 + j by omega]
    exact rank_exponential_after_doubling hl hd j

/-- Lemma 9.3. The signed Frobenius coordinate bijects directions with norm-one units. -/
theorem norm_coordinates (hd : finrank F K = 2) :
    Nat.card (Units.map (Algebra.norm F (S := K))).ker = Nat.card F + 1 ∧
      ∃ e : Direction F K ≃ (Units.map (Algebra.norm F (S := K))).ker,
        ∀ x : Kˣ, ((e (dir F x)).val : K) = -(x : K) / (x : K) ^ Nat.card F := by
  exact kernel_label_equiv hd

end

/-- A nonzero kernel representative when one exists, with a default for the total function. -/
def kernel (l : K →ₗ[F] F) : Kˣ := by
  classical
  exact if h : ∃ x : Kˣ, l x = 0 then h.choose else 1

/-- Signed Frobenius labels of the kernel directions. -/
def labels (D : Scalar l t N) (i : Fin t) (j : Fin N) : K :=
  -(kernel (D.val j i) : K) / (kernel (D.val j i) : K) ^ Nat.card F

/-- Span of coordinatewise products for all subsets of I, including the empty subset. -/
def space (z : Fin t → Fin N → K) (I : Finset (Fin t)) : Submodule K (Fin N → K) :=
  Submodule.span K ((fun J : Finset (Fin t) => ∏ i ∈ J, z i) '' {J | J ⊆ I})

/-- Equality of dimensions and the weighted orthogonality statement. The spans
on the left omit the full subset and the empty subset, respectively. -/
def tight (z : Fin t → Fin N → K) (w : Fin N → K) (I : Finset (Fin t)) : Prop :=
  finrank K (space z I) = 2 * #I ∧ ∀ x : Fin N → K,
    x ∈ Submodule.span K ((fun J : Finset (Fin t) => ∏ i ∈ J, z i) '' {J | J ⊂ I}) ⊓
        Submodule.span K ((fun J : Finset (Fin t) => ∏ i ∈ J, z i) '' {J | J ⊆ I ∧ J.Nonempty}) ↔
      ∀ y ∈ space z Iᶜ, ∑ j, w j * (x j * y j) = 0

/-- Proportional axes differ by one nonzero multiplier on all rows. -/
def multiple (z : Fin t → Fin N → K) (i j : Fin t) := ∃ c : K, c ≠ 0 ∧ z i = c • z j

/-- The complementary axes J retain each class, protect all repeated classes
with one common axis, or satisfy the dimension lower bound themselves. -/
def admissible (z : Fin t → Fin N → K) (I : Finset (Fin t)) : Prop :=
  let J := Iᶜ
  ((∀ x, ∃ i ∈ J, multiple z x i) ∨
    (2 ≤ #J ∧ ∃ y ∈ J, ∀ i ∈ J, ∀ k ∈ J, i ≠ k → multiple z i k →
      ¬multiple z i y ∧ ∀ B : Finset (Fin t), (∀ j ∈ B, multiple z i j) →
        2 * (#B + 1) ≤ finrank K (space z (insert y B)))) ∨
  (I ≠ univ ∧ 2 * #J ≤ finrank K (space z J))

section
variable [FiniteDimensional F K] [Finite F]

/-- Theorem 13.1. Every shortest decomposition at the jump has a tight split.
The same nonzero weights work for every split satisfying both dimension bounds. -/
theorem complementarity (hl : l ≠ 0) (hd : finrank F K = 2)
    (ht : t = Nat.card F + 2) (hn : N = 2 * (Nat.card F + 1)) (D : Scalar l t N) :
    let z := labels D
    ∃ w : Fin N → K, (∀ i j, z i j ≠ 0) ∧ (∀ j, w j ≠ 0) ∧
      (∑ j, w j ≠ 0) ∧ (∑ j, w j * (∏ i, z i) j ≠ 0) ∧
      (∀ J : Finset (Fin t), J.Nonempty → J ≠ univ → ∑ j, w j * (∏ i ∈ J, z i) j = 0) ∧
      (∀ S : Finset (Fin N), ∑ j ∈ S, w j = 0 → ∑ j ∈ S, w j * (∏ i, z i) j = 0) ∧
      (∀ v : Fin N → K, (∀ J : Finset (Fin t), ∑ j, v j * (∏ i ∈ J, z i) j = 0) → v = 0) ∧
      (∀ i j k, z i j = z i k ↔ dir F (kernel (D.val j i)) = dir F (kernel (D.val k i))) ∧
      (∀ (j : Fin N) (x : Fin t → K), algebraMap F K (∏ i, D.val j i (x i)) =
        w j * ∏ i, (x i + z i j * x i ^ Nat.card F)) ∧
      (∃ I : Finset (Fin t), I.Nonempty ∧ I ≠ univ ∧ tight z w I ∧ tight z w Iᶜ) ∧
      (∀ I : Finset (Fin t), I.Nonempty → I ≠ univ →
        2 * #I ≤ finrank K (space z I) → 2 * #Iᶜ ≤ finrank K (space z Iᶜ) →
        tight z w I ∧ tight z w Iᶜ) := by
  obtain ⟨w,hw,hrow,⟨I,hi,hp,ha,hb⟩,hall⟩ :=
    doubling_structure hl hd ht hn (f := D.val) D.property
  have convert_tight (J : Finset (Fin t)) (h : Doubling.Tight (kernelLabels D.val) w J) :
      tight (labels D) w J := by
    refine ⟨h.1, fun x => ?_⟩
    have he := h.2 x
    simp only [weightedPair_apply] at he
    exact he
  have : NeZero t := ⟨by omega⟩
  have hmin : N ≤ rank l t := by subst t; rw [rank_doubling hl hd,hn]
  obtain ⟨_,_,hker,_⟩ := endpoints_kernelLabels hl hd (f := D.val) D.property hmin
  refine ⟨w,hw.hz,hw.hw,hw.empty,hw.full,hw.vanish,hw.masks,hw.separate,hker,hrow,
    ⟨I,hi,hp,convert_tight _ ha,convert_tight _ hb⟩,?_⟩
  intro J hj hq h1 h2
  obtain ⟨hc,hd'⟩ := hall J hj hq h1 h2
  exact ⟨convert_tight _ hc,convert_tight _ hd'⟩

/-- Section 13. The dimension bound holds under each of the three alternatives.
Along a sequence growing by at least two, admissibility at the end forces exact increments.
For fields of size at least three, some triple has at most six independent products. -/
theorem partial_products (hl : l ≠ 0) (hd : finrank F K = 2)
    (ht : t = Nat.card F + 2) (hn : N = 2 * (Nat.card F + 1)) (D : Scalar l t N) :
    let z := labels D
    (∀ I : Finset (Fin t), I.Nonempty → admissible z I → finrank K (space z I) ≤ 2 * #I) ∧
    (∀ A : ℕ → Finset (Fin t), ∀ m, 1 ≤ m → #(A 1) = 1 → #(A m) = m → admissible z (A m) →
      (∀ k, 1 ≤ k → k < m → finrank K (space z (A k)) + 2 ≤ finrank K (space z (A (k+1)))) →
      (∀ k, 1 ≤ k → k ≤ m → finrank K (space z (A k)) = 2 * k) ∧
      (∀ k, 1 ≤ k → k < m → finrank K (space z (A (k+1))) = finrank K (space z (A k)) + 2)) ∧
    (3 ≤ Nat.card F → ∃ I : Finset (Fin t), #I = 3 ∧ finrank K (space z I) ≤ 6 ∧
      ¬LinearIndependent K (fun J : ↥I.powerset => ∏ i ∈ (J : Finset (Fin t)), z i)) := by
  exact ⟨doubling_prefix hl hd ht hn (f := D.val) D.property,
    fun A m => Doubling.exact_step hl hd ht hn (f := D.val) D.property A (m := m),
    fun hq => doubling_dependent_triple hl hd hq ht hn (f := D.val) D.property⟩

end

/-- Distinct kernel directions used by a fixed axis. -/
def rays (D : Scalar l t N) (i : Fin t) : Set (Direction F K) :=
  Set.range fun j => dir F (kernel (D.val j i))

/-- Theorem 13.7. A two-direction axis is unique and every other axis uses
all directions. Substituting the two directions partitions the terms into equal groups. -/
theorem other_axes [FiniteDimensional F K] [Finite F] (hl : l ≠ 0) (hd : finrank F K = 2)
    (D : Scalar l (Nat.card F+2) (2*(Nat.card F+1)))
    (i : Fin (Nat.card F+2)) (hi : (rays D i).ncard = 2) :
    (∀ a, a ≠ i → (rays D a).ncard = Nat.card F+1) ∧
    ∃ u : Fin 2 → Kˣ, Set.range (fun k => dir F (u k)) = rays D i ∧
      ∃ e : Fin 2 × Fin (Nat.card F+1) ≃ Fin (2*(Nat.card F+1)),
        ∀ k j m, D.val (e (k,j)) i (u m) ≠ 0 ↔ k=m := by
  classical
  have hf : (rays D i).Finite := Set.finite_range _
  let B : TwoDirections.Labels F K := ⟨hf.toFinset, (Set.ncard_eq_toFinset_card _ hf).symm.trans hi⟩
  have hb : rays D i = ↑B.val := by ext; exact hf.mem_toFinset.symm
  refine ⟨TwoDirections.other_columns hd hl D i hi, TwoDirections.point B, ?_,
    TwoDirections.partition B hd hl D i hb⟩
  have hp (k : Fin 2) : dir F (TwoDirections.point B k) = (TwoDirections.order B k).val :=
    (ray_surjective F K (TwoDirections.order B k).val).choose_spec
  rw [hb]
  ext a
  constructor
  · rintro ⟨k,rfl⟩
    change dir F (TwoDirections.point B k) ∈ B.val
    rw [hp]
    exact (TwoDirections.order B k).property
  · intro ha
    obtain ⟨k,hk⟩ := (TwoDirections.order B).surjective ⟨a,ha⟩
    exact ⟨k, (hp k).trans (congrArg Subtype.val hk)⟩

/-- Classes represented by a decomposition with a two-direction axis, paired output included. -/
def locus (l : K →ₗ[F] F) (n : ℕ) (R : Setoid (Scalar l (n+1) (2*n))) :=
  {c : Quotient R // ∃ D : Scalar l (n+1) (2*n), Quotient.mk R D = c ∧
    ∃ i, (rays D i).ncard = 2}

/-- An unordered pair of directions. -/
abbrev Pair (F K : Type*) [Field F] [Field K] [Algebra F K] :=
  ↥(Set.powersetCard (Direction F K) 2)

/-- Theorem 13.7. A choice of axis, an unordered pair, and two independent
threshold classes. The equivalence relations allow term permutations and
rescaling with product one. The inverse sends the two classes to exactly those
formulas D whose axis i uses B and whose two row groups contract to the
chosen representatives G up to units. Their product in each row equals the
factor removed by contraction. Swap axis i with axis zero before deleting it. -/
theorem two_directions [FiniteDimensional F K] [Finite F] (hl : l ≠ 0) (hd : finrank F K = 2) :
    let q := Nat.card F
    ∃ R : ∀ (m : K →ₗ[F] F) t s, Setoid (Scalar m t s),
      (∀ m t s A B, (R m t s).r A B ↔ ∃ σ : Equiv.Perm (Fin s), ∀ j, ∃ u : Fin t → Fˣ,
        (∏ i, u i) = 1 ∧ ∀ i, B.val j i = (u i : F) • A.val (σ j) i) ∧
      let C := locus l (q+1) (R l (q+2) (2*(q+1)))
      Nat.card C = (q+2) * (q+1).choose 2 * (q+1)^(2*q-2) ∧
      (q = 2 → Nat.card C = 108) ∧
      ∃ u : Pair F K → Fin 2 → Kˣ, (∀ B, Set.range (fun k => dir F (u B k)) = ↑B.val) ∧
        ∃ e : C ≃ Fin (q+2) × (Σ B : Pair F K, (k : Fin 2) →
            Quotient (R ((LinearMap.mul F K).compr₂ l (u B k)) (q+1) (q+1))),
          ∀ (i : Fin (q+2)) (B : Pair F K)
            (G : (k : Fin 2) → Scalar ((LinearMap.mul F K).compr₂ l (u B k)) (q+1) (q+1))
            (D : Scalar l (q+2) (2*(q+1))),
            Quotient.mk (R l _ _) D = (e.symm (i, ⟨B, fun k => Quotient.mk (R _ _ _) (G k)⟩)).val ↔
            rays D i = ↑B.val ∧ ∃ p : Fin 2 × Fin (q+1) ≃ Fin (2*(q+1)),
              (∀ k j m, D.val (p (k,j)) i (u B m) ≠ 0 ↔ k = m) ∧
              ∀ k j, ∃ c : Fin (q+1) → Fˣ,
                (↑(∏ a, c a) : F) = D.val (p (k,j)) i (u B k) ∧
                ∀ a, (G k).val j a = (c a : F) • D.val (p (k,j)) (Equiv.swap i 0 a.succ) := by
  refine ⟨scalarClasses, fun _ _ _ _ _ => Iff.rfl, TwoDirections.count hd hl, ?_,
    TwoDirections.point, ?_, ?_⟩
  · intro hq
    have he := TwoDirections.count hd hl
    exact he.trans (by rw [hq]; decide)
  · intro B
    have hp (k : Fin 2) : dir F (TwoDirections.point B k) = (TwoDirections.order B k).val :=
      (ray_surjective F K (TwoDirections.order B k).val).choose_spec
    ext a
    constructor
    · rintro ⟨k,rfl⟩
      change dir F (TwoDirections.point B k) ∈ B.val
      rw [hp]
      exact (TwoDirections.order B k).property
    · intro ha
      obtain ⟨k,hk⟩ := (TwoDirections.order B).surjective ⟨a,ha⟩
      exact ⟨k, (hp k).trans (congrArg Subtype.val hk)⟩
  · classical
    let n := Nat.card F+1
    have hn : 2 < n := by have := Finite.one_lt_card (α := F); omega
    let E := Equiv.ofBijective _ ⟨TwoDirections.send_injective hd hl hn,
      TwoDirections.send_surjective hd hl⟩
    refine ⟨E.symm, ?_⟩
    intro i B G D
    let H : TwoDirections.GroupFormula B l n := G
    let A : TwoDirections.Choices B l n := fun k => Quotient.mk _ (H k)
    have hrep : (E (i, ⟨B,A⟩)).val =
        Quotient.mk (scalarClasses l _ _) (TwoDirections.glue B hd i H) := by
      apply Quotient.sound
      exact TwoDirections.glue_congr B hd i (fun k => Quotient.out (A k)) H
        (fun k => Quotient.exact (Quotient.out_eq (A k)))
    change Quotient.mk (scalarClasses l _ _) D = (E (i, ⟨B,A⟩)).val ↔ _
    rw [hrep]
    constructor
    · intro hh
      have he : (scalarClasses l _ _).r D (TwoDirections.glue B hd i H) := Quotient.exact hh
      refine ⟨(TwoDirections.invariant hd he i).trans
        (TwoDirections.glued_labels B hd i H (by omega)), ?_⟩
      obtain ⟨σ,hσ⟩ := he
      refine ⟨finProdFinEquiv.trans σ, ?_, ?_⟩
      · intro k j m
        obtain ⟨v,_,hv⟩ := hσ (finProdFinEquiv (k,j))
        have h := hv i
        rw [TwoDirections.glue_apply] at h
        have ht := DFunLike.congr_fun h (TwoDirections.point B m : K)
        rw [TwoDirections.delta,LinearMap.smul_apply,smul_eq_mul] at ht
        change D.val (σ (finProdFinEquiv (k,j))) i (TwoDirections.point B m) ≠ 0 ↔ k = m
        simpa [Units.ne_zero] using (show
          (v i : F) * D.val (σ (finProdFinEquiv (k,j))) i (TwoDirections.point B m) ≠ 0 ↔ k = m
          by rw [← ht]; simp)
      · intro k j
        obtain ⟨v,hv,hrow⟩ := hσ (finProdFinEquiv (k,j))
        refine ⟨fun a => v (Equiv.swap i 0 a.succ), ?_, ?_⟩
        · have h := hrow i
          rw [TwoDirections.glue_apply] at h
          have ht := DFunLike.congr_fun h (TwoDirections.point B k : K)
          rw [TwoDirections.delta,ite_eq_left rfl,LinearMap.smul_apply,smul_eq_mul] at ht
          rw [← Equiv.prod_comp (Equiv.swap i 0) v,Fin.prod_univ_succ,
            Equiv.swap_apply_right] at hv
          apply mul_left_cancel₀ (v i).ne_zero
          change (v i : F) * ↑(∏ a : Fin n, v (Equiv.swap i 0 a.succ)) =
            (v i : F) * D.val (σ (finProdFinEquiv (k,j))) i (TwoDirections.point B k)
          rw [← Units.val_mul,hv,Units.val_one]
          exact ht
        · intro a
          have h := hrow (TwoDirections.Rot i a.succ)
          rw [TwoDirections.glue_tail] at h
          exact h
    · rintro ⟨_,p,hp,hc⟩
      apply Quotient.sound
      apply TwoDirections.relation B hd i H D p
      intro k j
      obtain ⟨c,hprod,hcoord⟩ := hc k j
      refine ⟨c, ?_, hcoord⟩
      have ht (m) : TwoDirections.weight B hd k (TwoDirections.point B m) =
          (((∏ a, c a)⁻¹ : Fˣ).val • D.val (p (k,j)) i) (TwoDirections.point B m) := by
        rw [TwoDirections.delta,LinearMap.smul_apply,smul_eq_mul]
        by_cases hm : k = m
        · subst m
          rw [ite_eq_left rfl,← hprod,← Units.val_mul,inv_mul_cancel,Units.val_one]
        · have hz : D.val (p (k,j)) i (TwoDirections.point B m) = 0 :=
            not_ne_iff.mp (fun h => hm ((hp k j m).mp h))
          rw [ite_eq_right hm,hz,mul_zero]
      exact linear_eq_of_two_rays hd (TwoDirections.distinct B) (ht 0) (ht 1)

/-- At least three different nonzero entries in a column. -/
def three {V : Type*} [Zero V] (f : Fin 6 → V) : Prop :=
  ∃ a b c, f a ≠ 0 ∧ f b ≠ 0 ∧ f c ≠ 0 ∧ f a ≠ f b ∧ f a ≠ f c ∧ f b ≠ f c

/-- Example 13.8. Over the binary field some shortest formulas lie outside the locus. -/
theorem binary_example (K : Type*) [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] (hd : finrank (ZMod 2) K = 2) :
    (∃ D : Formula (ZMod 2) K 3 6, three D.out ∧ ∀ i, three (fun j => D.form j i)) ∧
      ∀ m ∈ lengths (ZMod 2) K 3, 6 ≤ m := by
  exact binary_three_values hd

end MultiplicationReview
end
end
