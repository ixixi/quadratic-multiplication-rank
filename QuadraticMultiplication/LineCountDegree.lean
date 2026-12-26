module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Counting elements of full degree

Inside one finite extension, cyclic Galois correspondence gives a subfield
for each divisor. Partition each subfield by exact degree, and invert on
the divisor set of the ambient degree.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module Finset IntermediateField ArithmeticFunction

/-- The divisor sum for the number of elements of exact degree d over Fq. -/
def fullDegreeCount (q d : ℕ) : ℕ :=
  (∑ r ∈ d.divisors, moebius (d/r) * (q : ℤ)^r).toNat

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]

private theorem intermediate [Finite K] {r : ℕ} (hr : r ∣ finrank F K) :
    ∃ V : IntermediateField F K, finrank F V = r ∧
      ∀ x : K, x ∈ V ↔ finrank F (adjoin F ({x} : Set K)) ∣ r := by
  obtain ⟨σ,hσ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K ≃ₐ[F] K)
  let H := Subgroup.zpowers (σ ^ r)
  have hi : H.index = r := by
    have hm := H.index_mul_card
    apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card H from Nat.card_pos)
    rw [hm,show Nat.card H = _ from Nat.card_zpowers (σ^r), orderOf_pow,hσ,
      IsGalois.card_aut_eq_finrank,Nat.gcd_eq_right hr,Nat.mul_div_cancel' hr]
  refine ⟨fixedField H,?_,fun x => ?_⟩
  · rw [finrank_eq_fixingSubgroup_index,fixingSubgroup_fixedField,hi]
  rw [← adjoin_simple_le_iff,le_iff_le,IsCyclic.subgroup_le_iff_index_dvd,hi,
    finrank_eq_fixingSubgroup_index]

private theorem degree_partition [Finite F] [Fintype K] {r : ℕ} (hr : r ∣ finrank F K) :
    (∑ i ∈ r.divisors, (univ.filter (fun x : K =>
      finrank F (adjoin F ({x} : Set K)) = i)).card) = Nat.card F ^ r := by
  classical
  obtain ⟨V,hV,hx⟩ := intermediate hr
  let := Fintype.ofFinite V
  have hp := Nat.pos_of_dvd_of_pos hr (show 0 < finrank F K from finrank_pos)
  have hc : Nat.card V = Nat.card F ^ r := by rw [Module.natCard_eq_pow_finrank (K := F),hV]
  rw [← hc,Nat.card_eq_fintype_card, Fintype.card_subtype, sum_card_fiberwise_eq_card_filter]
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and,Nat.mem_divisors,and_iff_left hp.ne']
  exact (hx x).symm

/-- Integer equality retains the sign of the Möbius sum before conversion
to a natural number. -/
theorem full_degree_moebius [Finite F] :
    (∑ r ∈ (finrank F K).divisors,
      moebius (finrank F K/r) * (Nat.card F : ℤ)^r) =
      (Nat.card {x : K // adjoin F ({x} : Set K) = ⊤} : ℤ) := by
  classical
  have : Finite K := Module.finite_of_finite F
  let := Fintype.ofFinite K
  let d := finrank F K
  let deg := fun x : K => finrank F (adjoin F ({x} : Set K))
  let f := fun i : ℕ => ((univ.filter (fun x : K => deg x = i)).card : ℤ)
  let g := fun i : ℕ => (Nat.card F : ℤ)^i
  have hd : 0 < d := finrank_pos
  have he (x : K) : deg x = d ↔ adjoin F ({x} : Set K) = ⊤ := by
    unfold deg d
    rw [← IntermediateField.finrank_top' (F := F) (E := K)]
    exact ⟨fun h => eq_of_le_of_finrank_le le_top h.ge,fun h => by rw [h]⟩
  have h := (sum_eq_iff_sum_mul_moebius_eq_on (f := f) (g := g) {m | m ∣ d}
    (fun _ _ h k => dvd_trans h k)).mp (by
      intro r _ hr
      unfold f g deg
      exact_mod_cast degree_partition (F := F) (K := K) (r := r) hr) d hd (dvd_refl d)
  simp only [Int.cast_id] at h
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => (moebius a : ℤ) * g b)] at h
  rw [Nat.card_eq_fintype_card (α := {x : K // adjoin F ({x} : Set K) = ⊤}), Fintype.card_subtype]
  simpa only [f,g,he] using h

theorem card_full_degree [Finite F] :
    Nat.card {x : K // adjoin F ({x} : Set K) = ⊤} = fullDegreeCount (Nat.card F) (finrank F K) := by
  rw [fullDegreeCount,full_degree_moebius,Int.toNat_natCast]

/-- For prime extension degree, exactly the base field has smaller degree. -/
theorem fullDegreeCount_prime (q : ℕ) {d : ℕ} (hd : d.Prime) :
    fullDegreeCount q d = q^d - q := by
  rw [fullDegreeCount,hd.divisors, sum_insert (by simpa using hd.ne_one.symm),sum_singleton,
    Nat.div_one,Nat.div_self hd.pos,moebius_apply_prime hd,moebius_apply_one,pow_one,
    one_mul,neg_one_mul,add_comm,← sub_eq_add_neg]
  rw [← Nat.cast_pow,Int.toNat_sub]

end QuadraticMultiplication
