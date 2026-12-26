module

public import QuadraticMultiplication.LineCount
public import QuadraticMultiplication.FormulaClasses
public import QuadraticMultiplication.GeneralNodes

/-!
# Attainment over arbitrary fields and the number of formula classes

The existence criterion uses simplicity of the extension and a supply
of distinct finite nodes. No separability hypothesis is needed.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module Finset

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    {l : K →ₗ[F] F} {n s : ℕ}

/-- Over every base field, attaining the lower bound requires and
suffices for a single generator and enough distinct field elements. -/
theorem multiplication_simple_iff (hn : 2 ≤ n) :
    MultDecomposes F K n (1 + n * (finrank F K - 1)) ↔
    (∃ θ : K, IntermediateField.adjoin F ({θ} : Set K) = ⊤) ∧
      Nonempty (Fin (n * (finrank F K - 1)) ↪ F) := by
  constructor
  · rintro ⟨z,f,h⟩
    by_cases hd : 2 ≤ finrank F K
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
      let D : Formula F K (m+1) (1 + (m+1) * (finrank F K - 1)) := ⟨z,f,h⟩
      obtain ⟨g,hg⟩ := D.extract rfl
      have hi := hg.injective rfl hn hd
      have hl := Nat.mul_le_mul_right (finrank F K - 1) hn
      let i : Fin (1 + (m+1) * (finrank F K - 1)) := ⟨0,by omega⟩
      let j : Fin (1 + (m+1) * (finrank F K - 1)) := ⟨1,by omega⟩
      have hij : i ≠ j := by intro h; have := congrArg Fin.val h; contradiction
      have hw := span_pair_units (hi.ne hij)
      have hu := hg.collinear rfl hn hd hij
      refine ⟨⟨_, hg.generates rfl hn hd _ hw hu _ _ (hu i) (hu j) (hi.ne hij)⟩,?_⟩
      cases finite_or_infinite F with
      | inr _ => exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding F)⟩
      | inl _ =>
        have : Finite K := Module.finite_of_finite F
        let := Fintype.ofFinite F
        obtain ⟨P,⟨b,_,_⟩,_⟩ := D.represents_exists rfl hn hd
        have hcard := Nat.card_le_card_of_injective b b.injective
        rw [Nat.card_fin,card_linePoints _ P.1.1.property.1,Nat.card_eq_fintype_card] at hcard
        exact Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
    · have h1 : finrank F K = 1 := by have : 0 < finrank F K := finrank_pos; omega
      have he : (⊥ : IntermediateField F K) = ⊤ :=
        IntermediateField.eq_of_le_of_finrank_le le_top
          (by rw [IntermediateField.finrank_bot, IntermediateField.finrank_top', h1])
      refine ⟨⟨0, IntermediateField.adjoin_zero.trans he⟩, ?_⟩
      rw [h1,Nat.sub_self,mul_zero]
      exact ⟨⟨Fin.elim0,fun i => Fin.elim0 i⟩⟩
  · rintro ⟨⟨θ,hθ⟩,⟨u⟩⟩
    let b := IntermediateField.adjoin.powerBasis (IsIntegral.of_finite F θ)
    exact multDecomposes_of_powerBasis
      (b.map ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv)) u

theorem rank_simple_iff (hl : l ≠ 0) (hn : 2 ≤ n) :
    rank l (n+1) = 1 + n * (finrank F K - 1) ↔
    (∃ θ : K, IntermediateField.adjoin F ({θ} : Set K) = ⊤) ∧
      Nonempty (Fin (n * (finrank F K - 1)) ↪ F) := by
  rw [← multiplication_simple_iff hn,← rank_le_iff_multDecomposes hl]
  exact ⟨fun h => h.le, fun h => le_antisymm h (rank_lower hl n)⟩

variable [Finite F]

theorem card_ray_general :
    Nat.card (Ray F K) = (Nat.card F ^ finrank F K - 1) / (Nat.card F - 1) := by
  have hi := Units.map_injective (f := (algebraMap F K).toMonoidHom) (algebraMap F K).injective
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Units.map (algebraMap F K).toMonoidHom).range
  rw [← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv,Nat.card_units,Nat.card_units,
    Module.natCard_eq_pow_finrank (K := F)] at h
  exact Nat.eq_div_of_mul_eq_left (Nat.sub_pos_of_lt Finite.one_lt_card).ne' h.symm

/-- Finiteness concerns the quotient itself, including empty cases. -/
theorem Formula.finite_classes (hs : s = 1 + n * (finrank F K - 1))
    (hn : 2 ≤ n) (hd : 2 ≤ finrank F K) :
    Finite (Quotient (Formula.classes F K n s)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have : Finite K := Module.finite_of_finite F
  exact Finite.of_equiv _ (Formula.classification hs hn hd).symm

/-- A labelled ordinary formula is counted up to term permutation
and internal rescaling with product one. -/
theorem Formula.card_classes (hs : s = 1 + n * (finrank F K - 1))
    (hn : 2 ≤ n) (hd : 2 ≤ finrank F K) :
    Nat.card (Quotient (Formula.classes F K n s)) =
      Nat.card (GeneratingLine F K) * (Nat.card F + 1).choose s * Nat.card (Ray F K) ^ (n-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have : Finite K := Module.finite_of_finite F
  let := Fintype.ofFinite (GeneratingLine F K)
  rw [Nat.card_congr (Formula.classification hs hn hd),Nat.card_prod,Nat.card_sigma,
    Nat.card_fun,Nat.card_fin,Nat.add_sub_cancel]
  simp only [Set.powersetCard.card,fun W : GeneratingLine F K => card_linePoints W.val W.property.1,
    sum_const,card_univ,smul_eq_mul,← Nat.card_eq_fintype_card]

/-- Closed formula in q, d, and n. The binomial factor vanishes
when the field does not supply enough interpolation points. -/
theorem Formula.count (hs : s = 1 + n * (finrank F K - 1))
    (hn : 2 ≤ n) (hd : 2 ≤ finrank F K) :
    Nat.card (Quotient (Formula.classes F K n s)) =
      ((Nat.card F ^ finrank F K - 1) * fullDegreeCount (Nat.card F) (finrank F K)) /
        ((Nat.card F ^ 2 - 1) * (Nat.card F ^ 2 - Nat.card F)) *
          (Nat.card F + 1).choose s *
            ((Nat.card F ^ finrank F K - 1) / (Nat.card F - 1)) ^ (n-1) := by
  rw [Formula.card_classes hs hn hd,card_generatingLine hd,card_ray_general]

/-- In degree two the generating plane is the whole field. -/
theorem Formula.count_quadratic (hn : 2 ≤ n) (hd : finrank F K = 2) :
    Nat.card (Quotient (Formula.classes F K n (n+1))) =
      (Nat.card F + 1).choose (n+1) * (Nat.card F + 1) ^ (n-1) := by
  have hq := Finite.one_lt_card (α := F)
  have hp : Nat.card F < Nat.card F ^ 2 := by
    simpa using Nat.pow_lt_pow_right hq (show 1 < 2 by decide)
  rw [Formula.card_classes (by rw [hd]; simp [Nat.add_comm]) hn hd.ge,card_ray hd,
    card_generatingLine hd.ge,hd,fullDegreeCount_prime _ Nat.prime_two,
    Nat.div_self (Nat.mul_pos (Nat.sub_pos_of_lt (hq.trans hp)) (Nat.sub_pos_of_lt hp)),one_mul]

/-- Any cubic extension of a seven-element field, with three labelled inputs. -/
theorem Formula.count_cubic_seven (hq : Nat.card F = 7) (hd : finrank F K = 3) :
    Nat.card (GeneratingLine F K) = 57 ∧ Nat.card (Ray F K) = 57 ∧
      Nat.card (Quotient (Formula.classes F K 3 7)) = 1481544 := by
  have hl : 2 ≤ finrank F K := hd.ge.trans' (by decide)
  rw [Formula.count (by rw [hd]) (by decide) hl, card_generatingLine hl,
    card_ray_general,hd,hq,fullDegreeCount_prime _ Nat.prime_three]
  decide

end QuadraticMultiplication
