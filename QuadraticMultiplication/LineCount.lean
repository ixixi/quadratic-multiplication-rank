module

public import QuadraticMultiplication.LineCountDegree
public import QuadraticMultiplication.FormulaPlane

/-!
# The number of generating planes and points on each one

Count ordered bases in two ways. A first vector and a generating ratio
determine the plane. Within any plane, deleting the multiples of the
first vector leaves the possible second vectors.
-/

@[expose] public section
noncomputable section

namespace QuadraticMultiplication
open Module Finset

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

private abbrev Vectors (W : Submodule F K) := {e : Kˣ // (e : K) ∈ W}

private def point {W : Submodule F K} (e : Vectors W) : linePoints W :=
  ⟨ray F e.val,e.val,rfl,e.property⟩

private abbrev Frames (W : Submodule F K) :=
  Σ e : Vectors W, {f : Vectors W // point f ≠ point e}

private theorem card_compl {A : Type*} [Finite A] (P : A → Prop) :
    Nat.card {x : A // ¬P x} = Nat.card A - Nat.card {x : A // P x} := by
  let U := {x | P x}
  change Nat.card (Uᶜ : Set A) = Nat.card A - Nat.card U
  rw [Nat.card_coe_set_eq,Set.ncard_compl,Nat.card_coe_set_eq]

private theorem vectors_card [Finite K] (W : Submodule F K) :
    Nat.card (Vectors W) = Nat.card W - 1 := by
  let v : Vectors W → {x : W // x ≠ 0} := fun e =>
    ⟨⟨e.val,e.property⟩, fun h => e.val.ne_zero (congrArg Subtype.val h)⟩
  have hv : Function.Bijective v := by
    refine ⟨fun e f h => Subtype.ext (Units.ext (congrArg (fun x => x.val.val) h)),?_⟩
    rintro ⟨⟨x,hx⟩,hn⟩
    exact ⟨⟨Units.mk0 x (fun h => hn (Subtype.ext h)),hx⟩,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective v hv),card_compl (fun x : W => x = 0)]
  have h : Nat.card {x : W // x = 0} = 1 := by
    change Nat.card (↑({0} : Set W)) = 1
    rw [Nat.card_coe_set_eq, Set.ncard_singleton]
  rw [h]

private theorem fiber_card {W : Submodule F K} (p : linePoints W) :
    Nat.card {x : Vectors W // point x = p} = Nat.card F - 1 := by
  obtain ⟨e,he,hw⟩ := p.property
  let u := fun c : Fˣ => Units.mk0 ((c : F) • (e : K)) (smul_ne_zero c.ne_zero e.ne_zero)
  let v : Fˣ → {x : Vectors W // point x = p} := fun c =>
    ⟨⟨u c,W.smul_mem _ hw⟩,Subtype.ext (((ray_eq_iff F e (u c)).mpr ⟨c,rfl⟩).symm.trans he)⟩
  have hv : Function.Bijective v := by
    constructor
    · intro a b h
      exact Units.ext (smul_left_injective F e.ne_zero
        (congrArg (fun x => (x.val.val : K)) h))
    · rintro ⟨x,hx⟩
      have hh : ray F x.val = p.val := congrArg Subtype.val hx
      obtain ⟨c,hc⟩ := (ray_eq_iff F e x.val).mp (he.trans hh.symm)
      have hn : c ≠ 0 := by
        rintro rfl
        exact x.val.ne_zero (hc.symm.trans (zero_smul _ _))
      exact ⟨Units.mk0 c hn, Subtype.ext (Subtype.ext (Units.ext hc))⟩
  rw [← Nat.card_congr (Equiv.ofBijective v hv), Nat.card_units]

variable [FiniteDimensional F K]

/-- In a finite extension, every projective line has q+1 points. -/
theorem card_linePoints [Finite F] (W : Submodule F K) (hW : finrank F W = 2) :
    Nat.card (linePoints W) = Nat.card F + 1 := by
  have : Finite K := Module.finite_of_finite F
  let := Fintype.ofFinite (linePoints W)
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv (point (W := W)))
  rw [Nat.card_sigma,vectors_card,Module.natCard_eq_pow_finrank (K := F),hW] at h
  simp only [fiber_card,sum_const,card_univ,smul_eq_mul,← Nat.card_eq_fintype_card] at h
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (Finite.one_lt_card (α := F)))
  rw [h,sq,mul_comm (Nat.card F + 1),Nat.sub_mul,one_mul,mul_add,mul_one,← Nat.sub_sub,
    Nat.add_sub_cancel]

private theorem frames_card [Finite F] (W : Submodule F K) (hW : finrank F W = 2) :
    Nat.card (Frames W) = (Nat.card F ^ 2 - 1) * (Nat.card F ^ 2 - Nat.card F) := by
  have : Finite K := Module.finite_of_finite F
  let := Fintype.ofFinite (Vectors W)
  have hc : Nat.card (Vectors W) = Nat.card F ^ 2 - 1 := by
    rw [vectors_card,Module.natCard_eq_pow_finrank (K := F),hW]
  have ht (e : Vectors W) : Nat.card {f : Vectors W // point f ≠ point e} =
      Nat.card F ^ 2 - Nat.card F := by
    rw [card_compl (fun f : Vectors W => point f = point e),hc,fiber_card]
    have := Finite.one_lt_card (α := F)
    omega
  rw [Nat.card_sigma]
  simp only [ht,sum_const,card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,hc]

/-- The generating condition can be tested using just one ordered basis. -/
theorem generating_basis {W : Submodule F K} (hw : finrank F W = 2)
    {e f : Kˣ} (he : (e : K) ∈ W) (hf : (f : K) ∈ W)
    (ht : IntermediateField.adjoin F ({(f : K) / (e : K)} : Set K) = ⊤)
    (a b : Kˣ) (ha : (a : K) ∈ W) (hb : (b : K) ∈ W) (hne : ray F a ≠ ray F b) :
    IntermediateField.adjoin F ({(b : K) / (a : K)} : Set K) = ⊤ := by
  let M := IntermediateField.adjoin F ({(b : K) / (a : K)} : Set K)
  apply top_unique
  rw [← ht,IntermediateField.adjoin_simple_le_iff]
  simpa only [div_div_div_cancel_right₀ a.ne_zero] using
    M.div_mem (Formula.ratios W hw ha hb hne _ hf) (Formula.ratios W hw ha hb hne _ he)

omit [FiniteDimensional F K] in
private theorem full_ratio (hd : 2 ≤ finrank F K) {x : K}
    (hx : IntermediateField.adjoin F ({x} : Set K) = ⊤) :
    x ∉ (⊥ : IntermediateField F K) := by
  intro h
  have he := IntermediateField.finrank_adjoin_simple_eq_one_iff.mpr h
  rw [hx,IntermediateField.finrank_top'] at he
  omega

private theorem frame_count (hd : 2 ≤ finrank F K) :
    Nat.card (Σ W : GeneratingLine F K, Frames W.val) =
      Nat.card (Kˣ × {x : K // IntermediateField.adjoin F ({x} : Set K) = ⊤}) := by
  let φ : (Σ W : GeneratingLine F K, Frames W.val) →
      Kˣ × {x : K // IntermediateField.adjoin F ({x} : Set K) = ⊤} := fun A =>
    ⟨A.2.1.val,⟨(A.2.2.val.val : K) / (A.2.1.val : K),
      A.1.property.2 _ _ A.2.1.property A.2.2.val.property
        (fun h => A.2.2.property (Subtype.ext h.symm))⟩⟩
  apply Nat.card_congr
  refine Equiv.ofBijective φ ⟨?_,?_⟩
  · rintro ⟨W,⟨e,he⟩,⟨f,hf⟩,hn⟩ ⟨V,⟨a,ha⟩,⟨b,hb⟩,hk⟩ h
    have h₁ : e = a := congrArg Prod.fst h
    have h₂ : (f : K) / (e : K) = (b : K) / (a : K) := congrArg (fun x => x.2.val) h
    subst a
    have heb : f = b := Units.ext ((div_left_inj' e.ne_zero).mp h₂)
    subst b
    have he' : ray F e ≠ ray F f := fun h => hn (Subtype.ext h.symm)
    have eq : W = V := Subtype.ext ((span_eq_plane W.property.1 he hf he').symm.trans
      (span_eq_plane V.property.1 ha hb he'))
    subst V
    rfl
  · rintro ⟨e,θ,hθ⟩
    have hn := full_ratio hd hθ
    have hz : θ ≠ 0 := fun h => hn (by rw [h]; exact zero_mem _)
    let f := Units.mk0 (θ * (e : K)) (mul_ne_zero hz e.ne_zero)
    have hr : (f : K) / (e : K) = θ := mul_div_cancel_right₀ _ e.ne_zero
    have hi : ray F e ≠ ray F f := by
      intro h
      obtain ⟨c,hc⟩ := (ray_eq_iff F e f).mp h
      apply hn
      rw [← hr,← hc,smul_div_assoc,div_self e.ne_zero]
      exact (⊥ : IntermediateField F K).toSubalgebra.smul_mem (one_mem _) c
    let V := Submodule.span F ({(e : K),(f : K)} : Set K)
    have hv : finrank F V = 2 := span_pair_units hi
    have he : (e : K) ∈ V := Submodule.subset_span (by simp)
    have hf : (f : K) ∈ V := Submodule.subset_span (by simp)
    let W : GeneratingLine F K := ⟨V,hv,generating_basis hv he hf (by rw [hr,hθ])⟩
    refine ⟨⟨W,⟨e,he⟩,⟨f,hf⟩,fun h => hi (congrArg Subtype.val h.symm)⟩,?_⟩
    exact Prod.ext rfl (Subtype.ext hr)

/-- The first vector is any unit, and the ratio can be any element of
degree d. Divide by the number of ordered bases per plane. -/
theorem card_generatingLine [Finite F] (hd : 2 ≤ finrank F K) :
    Nat.card (GeneratingLine F K) =
      ((Nat.card F ^ finrank F K - 1) * fullDegreeCount (Nat.card F) (finrank F K)) /
        ((Nat.card F ^ 2 - 1) * (Nat.card F ^ 2 - Nat.card F)) := by
  have : Finite K := Module.finite_of_finite F
  let := Fintype.ofFinite (GeneratingLine F K)
  have h := frame_count hd
  rw [Nat.card_sigma,Nat.card_prod,Nat.card_units,Module.natCard_eq_pow_finrank (K := F),
    card_full_degree] at h
  have hq := Finite.one_lt_card (α := F)
  have hp : Nat.card F < Nat.card F ^ 2 := by
    simpa using Nat.pow_lt_pow_right hq (show 1 < 2 by decide)
  apply Nat.eq_div_of_mul_eq_left (Nat.mul_ne_zero
    (Nat.sub_pos_of_lt (hq.trans hp)).ne' (Nat.sub_pos_of_lt hp).ne')
  simpa only [fun W : GeneratingLine F K => frames_card W.val W.property.1,
    sum_const,card_univ,smul_eq_mul,← Nat.card_eq_fintype_card] using h

end QuadraticMultiplication
