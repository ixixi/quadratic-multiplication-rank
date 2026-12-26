module

public import QuadraticMultiplication.Patterns
public import Mathlib.Data.Set.PowersetCard

/-!
# Coordinates for multiplicative arrays up to reordering rows

For `n + 2` axes, choose the first column as an unordered set and choose the
translations of the last `n` columns freely. The prescribed transversal product
fixes the translation of the second column.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
namespace Pattern

variable {G : Type*} [CommGroup G] {n : ℕ} {c : G}
    {M N : Fin (n+2) → Fin (n+2) → G}

/-- The base points, without an ordering. -/
def base (h : Pattern c M) : Set.powersetCard G (n+2) :=
  ⟨Finset.univ.map ⟨fun j => M j 0, h.1 0⟩, by
    rw [Set.powersetCard.mem_iff, Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩

private theorem mem_base (h : Pattern c M) (a : G) :
    a ∈ (h.base : Finset G) ↔ ∃ j, M j 0 = a := by
  simp [base]

/-- The common ratio between column `i` and the first column. -/
def shift (M : Fin (n+2) → Fin (n+2) → G) (i : Fin (n+2)) : G :=
  M 0 i / M 0 0

theorem entry (h : Pattern c M) (j i : Fin (n+2)) : M j i = M j 0 * shift M i := by
  rw [shift, ← mul_div_assoc, eq_div_iff_mul_eq']
  exact h.rigid j 0 i 0

theorem total (h : Pattern c M) :
    (∏ b ∈ (h.base : Finset G), b) * (∏ i, shift M i) = c := by
  have hb : (∏ b ∈ (h.base : Finset G), b) = ∏ j, M j 0 :=
    Finset.prod_map Finset.univ ⟨fun j => M j 0, h.1 0⟩ id
  rw [hb, ← Finset.prod_mul_distrib, ← h.2 (Equiv.refl _)]
  exact Finset.prod_congr rfl fun i _ => (h.entry i i).symm

/-- Only the first column and the translations of the last `n` columns are needed. -/
def coordinates (h : Pattern c M) : Set.powersetCard G (n+2) × (Fin n → G) :=
  (h.base, fun i => shift M i.succ.succ)

private theorem shifts_eq (h : Pattern c M) (k : Pattern c N)
    (hc : h.coordinates = k.coordinates) : shift M = shift N := by
  have hb : h.base = k.base := congrArg Prod.fst hc
  have hs : (fun i : Fin n => shift M i.succ.succ) = fun i => shift N i.succ.succ :=
    congrArg Prod.snd hc
  have hprod := h.total.trans k.total.symm
  rw [hb] at hprod
  have he := mul_left_cancel hprod
  have hz : shift M 0 = shift N 0 := by simp [shift]
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ (shift N), hz] at he
  have ht := mul_left_cancel he
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun i : Fin (n+1) => shift N i.succ), hs] at ht
  funext i
  refine Fin.cases hz (fun j => ?_) i
  refine Fin.cases (mul_right_cancel ht) (fun x => congrFun hs x) j

private theorem perm_of_base_eq (h : Pattern c M) (k : Pattern c N) (he : h.base = k.base) :
    ∃ σ : Equiv.Perm (Fin (n+2)), ∀ j, M (σ j) 0 = N j 0 := by
  have hr (j : Fin (n+2)) : ∃ i, M i 0 = N j 0 := by
    rw [← h.mem_base, he, k.mem_base]
    exact ⟨j, rfl⟩
  choose f hf using hr
  have hinj : Function.Injective f := by
    intro i j hij
    apply k.1 0
    change N i 0 = N j 0
    rw [← hf i, ← hf j, hij]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩), hf⟩

/-- Equality of coordinates identifies exactly the arrays related by one row permutation. -/
theorem coordinates_eq_iff (h : Pattern c M) (k : Pattern c N) :
    h.coordinates = k.coordinates ↔
      ∃ σ : Equiv.Perm (Fin (n+2)), ∀ j i, M (σ j) i = N j i := by
  constructor
  · intro he
    obtain ⟨σ, hσ⟩ := h.perm_of_base_eq k (congrArg Prod.fst he)
    refine ⟨σ, fun j i => ?_⟩
    exact (h.entry (σ j) i).trans (by rw [hσ, h.shifts_eq k he, ← k.entry])
  · rintro ⟨σ, hσ⟩
    refine Prod.ext ?_ ?_
    · change h.base = k.base
      apply Subtype.ext
      ext a
      rw [h.mem_base, k.mem_base]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨σ.symm j, by rw [← hσ, σ.apply_symm_apply]⟩
      · rintro ⟨j, rfl⟩
        exact ⟨σ j, hσ j 0⟩
    · funext i
      change shift M i.succ.succ = shift N i.succ.succ
      apply mul_left_cancel (a := M (σ 0) 0)
      rw [← h.entry, hσ, hσ, ← k.entry]

/-- Every choice of distinct base points and free shifts is realized. -/
theorem coordinates_surjective (c : G) (n : ℕ) :
    Function.Surjective (fun A : {M : Fin (n+2) → Fin (n+2) → G // Pattern c M} =>
      A.property.coordinates) := by
  rintro ⟨S, a⟩
  obtain ⟨b, hb⟩ := Function.Embedding.exists_of_card_eq_finset
    (α := Fin (n+2)) (s := S.val) (by rw [Fintype.card_fin, Set.powersetCard.card_eq S])
  let u := c / ((∏ j, b j) * ∏ i, a i)
  let g : Fin (n+2) → G := Fin.cons 1 (Fin.cons u a)
  let A : Fin (n+2) → Fin (n+2) → G := fun j i => b j * g i
  have h0 (j) : A j 0 = b j := by simp [A, g]
  have hA : Pattern c A := by
    refine ⟨fun i j k hjk => b.injective (mul_right_cancel hjk), fun σ => ?_⟩
    change (∏ i, b (σ i) * g i) = c
    rw [Finset.prod_mul_distrib, Equiv.prod_comp σ b, Fin.prod_univ_succ g]
    simp only [g, Fin.cons_zero, Fin.cons_succ, one_mul]
    rw [Fin.prod_univ_succ (Fin.cons u a), Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [mul_comm u, ← mul_assoc]
    exact mul_div_cancel _ c
  refine ⟨⟨A, hA⟩, Prod.ext ?_ ?_⟩
  · change hA.base = S
    apply Subtype.ext
    ext x
    rw [hA.mem_base, ← hb, Finset.mem_map]
    simp [h0]
  · funext i
    change shift A i.succ.succ = a i
    rw [shift, h0]
    simp only [A, g, Fin.cons_succ, mul_div_cancel_left]

/-- The row orbit relation on admissible arrays. -/
def rowSetoid (c : G) (n : ℕ) : Setoid {M : Fin (n+2) → Fin (n+2) → G // Pattern c M} where
  r A B := ∃ σ : Equiv.Perm (Fin (n+2)), ∀ j i, A.val (σ j) i = B.val j i
  iseqv := by
    constructor
    · exact fun _ => ⟨Equiv.refl _, fun _ _ => rfl⟩
    · rintro A B ⟨σ, h⟩
      exact ⟨σ.symm, fun j i => by rw [← h, σ.apply_symm_apply]⟩
    · rintro A B C ⟨σ, hσ⟩ ⟨τ, hτ⟩
      exact ⟨τ.trans σ, fun j i => (hσ (τ j) i).trans (hτ j i)⟩

/-- Parameterize row orbits by the base set and the `n` free shifts. -/
def orbitEquiv (c : G) (n : ℕ) :
    Quotient (rowSetoid c n) ≃ Set.powersetCard G (n+2) × (Fin n → G) := by
  let coords := fun A : {M : Fin (n+2) → Fin (n+2) → G // Pattern c M} => A.property.coordinates
  have hker : rowSetoid c n = Setoid.ker coords := by
    ext A B
    exact (A.property.coordinates_eq_iff B.property).symm
  rw [hker]
  exact Setoid.quotientKerEquivOfSurjective coords (coordinates_surjective c n)

/-- Count the orbits, including the empty range when there are too few base points. -/
theorem card_orbits (c : G) (n : ℕ) :
    Nat.card (Quotient (rowSetoid c n)) = (Nat.card G).choose (n+2) * Nat.card G ^ n := by
  rw [Nat.card_congr (orbitEquiv c n), Nat.card_prod, Set.powersetCard.card,
    Nat.card_fun, Nat.card_fin]

end Pattern
end QuadraticMultiplication
