module

public import R407.ActualDisintegration
public import Mathlib

/-! ## R407.ActualDual -/

@[expose] public section
namespace R407
open MeasureTheory Matrix Set Function
open scoped ENNReal
noncomputable section
variable {d : ℕ} {Γ : Type*} [Group Γ]

def dualRep (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ) : Γ →* SpecialLinearGroup (Fin d) ℝ where
  toFun g := ⟨(ρ g⁻¹).valᵀ, by rw [Matrix.det_transpose]; exact (ρ _).prop⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' g h := by
    apply Subtype.ext
    simp [_root_.mul_inv_rev,Matrix.transpose_mul] <;> rfl

lemma dualRep_injective (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (hρ:Injective ρ) :
    Injective (dualRep ρ) := by
  intro g h he
  have he' := congrArg (fun x:SpecialLinearGroup (Fin d) ℝ=>x.valᵀ) he
  change (ρ g⁻¹).valᵀᵀ=(ρ h⁻¹).valᵀᵀ at he'
  rw [Matrix.transpose_transpose,Matrix.transpose_transpose] at he'
  exact inv_injective (hρ (Subtype.ext he'))

lemma dualRep_range (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) :
    Set.range (matRep (dualRep ρ)) = (transposition d) '' Set.range (matRep ρ) := by
  ext x
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨matRep ρ g⁻¹,mem_range_self _,rfl⟩
  · rintro ⟨y,⟨g,rfl⟩,rfl⟩
    refine ⟨g⁻¹,?_⟩
    change (fun i j => (ρ (g⁻¹)⁻¹).val j i) = fun i j => (ρ g).val j i
    rw [inv_inv]

lemma dualRep_discrete (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ)
    [DiscreteTopology (Set.range (matRep ρ))] :
    DiscreteTopology (Set.range (matRep (dualRep ρ))) := by
  rw [dualRep_range]
  exact ((transposition d).toContinuousLinearEquiv.toHomeomorph.image (Set.range (matRep ρ))).discreteTopology

lemma dualRep_act_eq (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (g:Γ) (x:RealMat d) :
    matrixAction (dualRep ρ) g x = (fun i j => betaAct (ρ g) x i j) := by
  unfold matrixAction
  change (fun i j => rmatMul (ρ g⁻¹).valᵀ x i j) = fun i j => rmatMul ((ρ g)⁻¹).valᵀ x i j
  rw [map_inv]

/-- Actual dual full-measure fundamental domain and disintegration for
all closed discrete determinant-one matrix groups. -/
theorem actual_dual_domain_exists (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ)
    (hρ:Injective ρ) [DiscreteTopology (Set.range (matRep ρ))] :
    ∃ D:Set (RealMat d), MeasurableSet D ∧ D ⊆ nonsingular d ∧
      0 < (volume : Measure (RealMat d)) D ∧
      (∀x ∈ nonsingular d,∃! p:D×Γ,(fun i j=>betaAct (ρ p.2) p.1.val i j)=x) ∧
      ∀ h:RealMat d → ℝ≥0∞, Measurable h →
        ∫⁻ x,h x ∂volume = ∫⁻ x in D,∑' g:Γ,h (fun i j=>betaAct (ρ g) x i j) ∂volume := by
  letI := dualRep_discrete ρ
  simpa only [dualRep_act_eq] using actual_domain_exists (dualRep ρ) (dualRep_injective ρ hρ)

end
end R407

end

/-! ## R407.ActualOrbitIso -/

@[expose] public section
namespace R407
open MeasureTheory Set Function Matrix
open scoped ENNReal
noncomputable section
variable {d : ℕ} {Γ : Type*} [Group Γ] [Countable Γ]
local instance : MeasurableSpace Γ := ⊤
local instance : MeasurableSingletonClass Γ := ⟨fun _=>trivial⟩

def orbitMap (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (D:Set (RealMat d)) :
    D×Γ → RealMat d := fun p=>matrixAction ρ p.2 p.1.val

lemma orbitMap_measurable (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (D:Set (RealMat d)) :
    Measurable (orbitMap ρ D) := by
  apply measurable_from_prod_countable_left
  intro g
  exact (matrixAction_cont ρ g).measurable.comp measurable_subtype_coe

lemma orbitMap_mem (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (D:Set (RealMat d))
    (hDX:D ⊆ nonsingular d) (p:D×Γ) :
    orbitMap ρ D p ∈ nonsingular d := by
  change Matrix.det (matrixAction ρ p.2 p.1.val) ≠ 0
  rw [matrixAction_det]
  exact hDX p.1.property

theorem orbitMap_bijective (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (D:Set (RealMat d))
    (hDX:D ⊆ nonsingular d)
    (hU:∀x ∈ nonsingular d,∃! p:D×Γ,orbitMap ρ D p=x) :
    Bijective (fun p:D×Γ=> (⟨orbitMap ρ D p,orbitMap_mem ρ D hDX p⟩:nonsingular d)) := by
  constructor
  · intro p q hpq
    have he:=congrArg Subtype.val hpq
    obtain ⟨r,hr,huniq⟩:= hU (orbitMap ρ D p) (orbitMap_mem ρ D hDX p)
    exact (huniq p rfl).trans (huniq q he.symm).symm
  · intro x
    obtain ⟨p,hp,_⟩ := hU x x.property
    exact ⟨p,Subtype.ext hp⟩

def orbitMeasEquiv (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (D:Set (RealMat d))
    (hD:MeasurableSet D) (hDX:D ⊆ nonsingular d)
    (hU:∀x ∈ nonsingular d,∃! p:D×Γ,orbitMap ρ D p=x) :
    (D×Γ) ≃ᵐ nonsingular d := by
  let e := Equiv.ofBijective _ (orbitMap_bijective ρ D hDX hU)
  have hmeas : Measurable e :=
    (orbitMap_measurable ρ D).subtype_mk
  letI : StandardBorelSpace D := hD.standardBorel
  letI : StandardBorelSpace (nonsingular d) := (measurableSet_det_ne d).standardBorel
  have hEmb := hmeas.measurableEmbedding e.injective
  refine ⟨e,hmeas,?_⟩
  rw [← hEmb.measurable_comp_iff]
  convert measurable_id
  funext x
  exact e.apply_symm_apply x

/-- The orbit map is measure preserving for actual Lebesgue restricted to
D (subtype comap) and counting measure on Γ. -/
theorem orbitMeasEquiv_preserving (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (D:Set (RealMat d))
    (hD:MeasurableSet D) (hDX:D ⊆ nonsingular d)
    (hU:∀x ∈ nonsingular d,∃! p:D×Γ,orbitMap ρ D p=x)
    (hdis:∀h:RealMat d → ℝ≥0∞,Measurable h → 
      ∫⁻x,h x ∂volume=∫⁻x in D,∑'g:Γ,h (matrixAction ρ g x) ∂volume) :
    MeasurePreserving (orbitMeasEquiv ρ D hD hDX hU)
      ((Measure.comap ((↑):D → RealMat d) volume).prod Measure.count)
      (Measure.comap ((↑):nonsingular d → RealMat d) volume) := by
  let e := orbitMeasEquiv ρ D hD hDX hU
  refine ⟨e.measurable,?_⟩
  apply Measure.ext
  intro S hS
  let T := ((↑):nonsingular d → RealMat d) '' S
  have hT : MeasurableSet T := (MeasurableEmbedding.subtype_coe (measurableSet_det_ne d)).measurableSet_image.mpr hS
  let h : RealMat d → ℝ≥0∞ := T.indicator (fun _=>1)
  have hm : Measurable h := measurable_const.indicator hT
  have hM := hdis h hm
  have hleft : ∫⁻ x,h x ∂volume = volume T := by simp [h,lintegral_indicator hT]
  have hp : Measurable (fun p:D×Γ=>h (orbitMap ρ D p)) := hm.comp (orbitMap_measurable ρ D)
  have hprod := lintegral_prod (μ := Measure.comap ((↑):D → RealMat d) volume) (ν := (Measure.count : Measure Γ)) (fun p:D×Γ=>h (orbitMap ρ D p)) hp.aemeasurable
  simp_rw [lintegral_count] at hprod
  have hsub := lintegral_subtype_comap (μ := volume) hD (fun x=>∑'g:Γ,h (matrixAction ρ g x))
  have hright : ∫⁻ x in D,∑'g:Γ,h (matrixAction ρ g x) ∂volume =
      ∫⁻ p:D×Γ,h (orbitMap ρ D p) ∂((Measure.comap ((↑):D → RealMat d) volume).prod Measure.count) := by
    rw [hprod,← hsub]
    rfl
  have hind : (fun p:D×Γ=>h (orbitMap ρ D p)) =
      (e⁻¹' S).indicator (fun _=> (1:ℝ≥0∞)) := by
    funext p
    have he : (e p).val=orbitMap ρ D p := rfl
    have hiff : orbitMap ρ D p ∈ T ↔ e p ∈ S := by
      rw [←he]
      exact (Subtype.val_injective.mem_set_image)
    by_cases hs:e p ∈ S
    · simp [h,Set.indicator_of_mem (hiff.mpr hs),hs]
    · simp [h,Set.indicator_of_notMem (fun ht=>hs (hiff.mp ht)),hs]
  rw [hleft,hright,hind,lintegral_indicator (e.measurable hS)] at hM
  simp only [lintegral_const,one_mul,Measure.restrict_apply_univ] at hM
  rw [Measure.map_apply e.measurable hS]
  have hc := Measure.comap_apply ((↑):nonsingular d → RealMat d) Subtype.val_injective
    (fun s hs=>(MeasurableEmbedding.subtype_coe (measurableSet_det_ne d)).measurableSet_image.mpr hs) (volume : Measure (RealMat d)) hS
  exact hM.symm.trans hc.symm

/-- Full measure-space version of V6 Lemma 2.1 for the dual action:
    the actual product of the positive Lebesgue transversal with counting
    measure is measurably isomorphic to the nonsingular matrix space. -/
theorem actual_dual_orbit_isomorphism (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ)
    (hρ:Injective ρ) [DiscreteTopology (Set.range (matRep ρ))] :
    ∃ (D:Set (RealMat d)) (e:(D×Γ) ≃ᵐ nonsingular d),
      MeasurableSet D ∧ 0 < (volume : Measure (RealMat d)) D ∧
      (∀ p:D×Γ,(e p).val = (fun i j=>betaAct (ρ p.2) p.1.val i j)) ∧
      MeasurePreserving e
        ((Measure.comap ((↑):D → RealMat d) volume).prod Measure.count)
        (Measure.comap ((↑):nonsingular d → RealMat d) volume) := by
  letI := dualRep_discrete ρ
  obtain ⟨D,hD,hDX,hpos,hU,hdis⟩ := actual_domain_exists (dualRep ρ) (dualRep_injective ρ hρ)
  let hU' : ∀ x∈nonsingular d,∃! p:D×Γ,orbitMap (dualRep ρ) D p=x := hU
  let e := orbitMeasEquiv (dualRep ρ) D hD hDX hU'
  refine ⟨D,e,hD,hpos,?_,orbitMeasEquiv_preserving _ _ _ _ _ hdis⟩
  intro p
  change matrixAction (dualRep ρ) p.2 p.1.val = _
  exact dualRep_act_eq ρ p.2 p.1.val

end
end R407

end

/-! ## R407.LocalOverlap -/

@[expose] public section

/-!
# R407, Section 6: Exact Local Conjugation-Overlap Modulus

Formalizes Section 6 and equation (1.4) of Theorem 1.3 in:
  Peng, Tang, Zheng, "Exact Fourier–Schur Realization and Failure of Noncommutative Restriction"

Key results:
* Finite-set left-translate intersection `⋂_{s ∈ F} s U` (`finIntersect`).
* Reciprocal expansion duality (Theorem 1.3, eq. (1.4)):
    `sup_{∅ ≠ U fin} |⋂_{s ∈ F} s U| / |U| = (inf_{∅ ≠ W fin} |F⁻¹ W| / |W|)⁻¹`.
* Disintegration upper bound (eq. (6.1)): fiberwise bound implies global overlap ratio bound.
* Disjoint symmetric union volume calculation for `W_0 = ⋃_{t ∈ U} (α_t E ∪ -α_t E)` using `-I ∉ Γ`.
* Lower bound with origin ball `W_1 = W_0 ∪ B(0, ρ)` of volume `≤ ε`:
    `δ_F(W_1) ≥ 2 |⋂_{s ∈ F} s U| μ(E) / (2 |U| μ(E) + ε)`.
* Volume scaling invariance under scalar dilations `r W`.
-/

open BigOperators

namespace R407

section FiniteOverlapDuality

variable {Γ : Type*} [Group Γ] [DecidableEq Γ]

/-- Left-translate intersection `⋂_{s ∈ F} s U`. -/
def finIntersect (F U : Finset Γ) : Finset Γ :=
  U.biUnion (fun u => F.biUnion (fun s => {s * u})) |>.filter (fun g => ∀ s ∈ F, s⁻¹ * g ∈ U)

lemma mem_finIntersect {F U : Finset Γ} (hF : F.Nonempty) {g : Γ} :
    g ∈ finIntersect F U ↔ ∀ s ∈ F, s⁻¹ * g ∈ U := by
  unfold finIntersect
  constructor
  · intro hg
    exact (Finset.mem_filter.mp hg).2
  · intro hg
    refine Finset.mem_filter.mpr ⟨?_, hg⟩
    obtain ⟨s₀, hs₀⟩ := hF
    refine Finset.mem_biUnion.mpr ⟨s₀⁻¹ * g, hg s₀ hs₀, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨s₀, hs₀, ?_⟩
    simp

/-- `F⁻¹ W = { s⁻¹ * w | s ∈ F, w ∈ W }`. -/
def invMulSet (F W : Finset Γ) : Finset Γ :=
  F.biUnion (fun s => W.image (fun w => s⁻¹ * w))

lemma mem_invMulSet {F W : Finset Γ} {g : Γ} :
    g ∈ invMulSet F W ↔ ∃ s ∈ F, ∃ w ∈ W, s⁻¹ * w = g := by
  simp only [invMulSet, Finset.mem_biUnion, Finset.mem_image]

/-- If `I = ⋂_{s ∈ F} s U`, then `F⁻¹ I ⊆ U`. -/
lemma invMulSet_finIntersect_subset {F U : Finset Γ} (hF : F.Nonempty) :
    invMulSet F (finIntersect F U) ⊆ U := by
  intro g hg
  rw [mem_invMulSet] at hg
  obtain ⟨s, hs, w, hw, rfl⟩ := hg
  exact (mem_finIntersect hF).mp hw s hs

/-- Conversely, for any finite `W`, setting `U = F⁻¹ W` gives `W ⊆ ⋂_{s ∈ F} s U`. -/
lemma subset_finIntersect_invMulSet {F W : Finset Γ} (hF : F.Nonempty) :
    W ⊆ finIntersect F (invMulSet F W) := by
  intro w hw
  rw [mem_finIntersect hF]
  intro s hs
  rw [mem_invMulSet]
  exact ⟨s, hs, w, hw, rfl⟩

/-- Overlap ratio `|⋂_{s ∈ F} s U| / |U|`. -/
noncomputable def overlapRatio (F U : Finset Γ) : ℝ :=
  ((finIntersect F U).card : ℝ) / (U.card : ℝ)

/-- Expansion ratio `|F⁻¹ W| / |W|`. -/
noncomputable def expansionRatio (F W : Finset Γ) : ℝ :=
  ((invMulSet F W).card : ℝ) / (W.card : ℝ)

lemma overlapRatio_nonneg (F U : Finset Γ) : 0 ≤ overlapRatio F U := by
  unfold overlapRatio
  positivity

lemma expansionRatio_nonneg (F W : Finset Γ) : 0 ≤ expansionRatio F W := by
  unfold expansionRatio
  positivity

lemma expansionRatio_pos {F W : Finset Γ} (hF : F.Nonempty) (hW : W.Nonempty) :
    0 < expansionRatio F W := by
  unfold expansionRatio
  obtain ⟨s, hs⟩ := hF
  obtain ⟨w, hw⟩ := hW
  have hne : (invMulSet F W).Nonempty := ⟨s⁻¹ * w, mem_invMulSet.mpr ⟨s, hs, w, hw, rfl⟩⟩
  exact div_pos (Nat.cast_pos.mpr hne.card_pos) (Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨w, hw⟩))

/-- Forward inequality of (1.4): for every finite nonempty `U`, if `a > 0` is a lower bound
    on `|F⁻¹ W| / |W|` over all finite nonempty `W`, then `|⋂_{s ∈ F} s U| / |U| ≤ a⁻¹`. -/
lemma overlapRatio_le_inv_expansion {F U : Finset Γ} (hF : F.Nonempty) (hU : U.Nonempty)
    {a : ℝ} (ha : 0 < a)
    (hlow : ∀ W : Finset Γ, W.Nonempty → a ≤ expansionRatio F W) :
    overlapRatio F U ≤ a⁻¹ := by
  set I := finIntersect F U
  by_cases hI : I.Nonempty
  · have hsub : invMulSet F I ⊆ U := invMulSet_finIntersect_subset hF
    have hcard : ((invMulSet F I).card : ℝ) ≤ (U.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hIpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
    have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
    have hexp : a ≤ ((invMulSet F I).card : ℝ) / (I.card : ℝ) := hlow I hI
    have haI : a * (I.card : ℝ) ≤ (U.card : ℝ) := by
      have := (le_div_iff₀ hIpos).mp hexp
      linarith
    unfold overlapRatio
    rw [div_le_iff₀ hUpos]
    calc (I.card : ℝ) = a⁻¹ * (a * (I.card : ℝ)) := by field_simp
      _ ≤ a⁻¹ * (U.card : ℝ) := mul_le_mul_of_nonneg_left haI (inv_nonneg.mpr ha.le)
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    simp [overlapRatio, I, hI, inv_nonneg.mpr ha.le]

/-- Reverse inequality of (1.4): for every finite nonempty `W`, taking `U = F⁻¹ W` gives
    `(|F⁻¹ W| / |W|)⁻¹ ≤ |⋂_{s ∈ F} s U| / |U|`. -/
lemma inv_expansion_le_overlapRatio {F W : Finset Γ} (hF : F.Nonempty) :
    (expansionRatio F W)⁻¹ ≤ overlapRatio F (invMulSet F W) := by
  have hsub : W ⊆ finIntersect F (invMulSet F W) := subset_finIntersect_invMulSet hF
  have hcard : (W.card : ℝ) ≤ ((finIntersect F (invMulSet F W)).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  unfold expansionRatio overlapRatio
  rw [inv_div]
  have hpos : (0 : ℝ) ≤ ((invMulSet F W).card : ℝ) := by positivity
  exact div_le_div_of_nonneg_right hcard hpos

/-- Theorem 1.3, equation (1.4) (exact reciprocal duality):
    `sSup { |⋂_{s ∈ F} s U| / |U| } = (sInf { |F⁻¹ W| / |W| })⁻¹`. -/
theorem overlap_eq_inv_expansion {F : Finset Γ} (hF : F.Nonempty)
    {a : ℝ} (ha : 0 < a)
    (hlow : ∀ W : Finset Γ, W.Nonempty → a ≤ expansionRatio F W)
    (hopt : ∀ ε > 0, ∃ W : Finset Γ, W.Nonempty ∧ expansionRatio F W ≤ a + ε) :
    (∀ U : Finset Γ, U.Nonempty → overlapRatio F U ≤ a⁻¹) ∧
    (∀ ε > 0, ∃ U : Finset Γ, U.Nonempty ∧ a⁻¹ - ε ≤ overlapRatio F U) := by
  constructor
  · intro U hU
    exact overlapRatio_le_inv_expansion hF hU ha hlow
  · intro ε hε
    let δ : ℝ := min a (a * a * ε)
    have hδpos : 0 < δ := lt_min ha (by positivity)
    obtain ⟨W, hW, hWle⟩ := hopt δ hδpos
    obtain ⟨s₀, hs₀⟩ := hF
    obtain ⟨w₀, hw₀⟩ := hW
    have hUne : (invMulSet F W).Nonempty :=
      ⟨s₀⁻¹ * w₀, mem_invMulSet.mpr ⟨s₀, hs₀, w₀, hw₀, rfl⟩⟩
    refine ⟨invMulSet F W, hUne, ?_⟩
    have hexp_pos : 0 < expansionRatio F W := expansionRatio_pos ⟨s₀, hs₀⟩ ⟨w₀, hw₀⟩
    have hinv : (a + δ)⁻¹ ≤ (expansionRatio F W)⁻¹ :=
      inv_anti₀ hexp_pos hWle
    have hbound : a⁻¹ - ε ≤ (a + δ)⁻¹ := by
      have haδ_pos : 0 < a + δ := by linarith
      have hδle : δ ≤ a * a * ε := min_le_right _ _
      have hmul : δ ≤ ε * (a * (a + δ)) := by
        nlinarith [sq_nonneg a]
      have hdiff : a⁻¹ - (a + δ)⁻¹ = δ / (a * (a + δ)) := by
        field_simp <;> ring
      have hle : δ / (a * (a + δ)) ≤ ε := by
        rw [div_le_iff₀ (mul_pos ha haδ_pos)]
        exact hmul
      linarith
    exact le_trans hbound (le_trans hinv (inv_expansion_le_overlapRatio ⟨s₀, hs₀⟩))

end FiniteOverlapDuality

section GeometricOverlap

/-- Upper bound step (6.1) from fiber disintegration: if every fiber satisfies
    `interVol x ≤ M * fibVol x` and `fibVol` sums to `μ(W)`, then
    `∑ interVol ≤ M * ∑ fibVol`. -/
lemma disintegration_upper_bound {α : Type*} [Fintype α]
    (interVol fibVol : α → ℝ) (M : ℝ)
    (h : ∀ x : α, interVol x ≤ M * fibVol x) :
    ∑ x : α, interVol x ≤ M * ∑ x : α, fibVol x := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun x _ => h x)

/-- Lower bound step of Section 6: for `W_1 = W_0 ∪ B(0, ρ)` with `μ(B(0, ρ)) ≤ ε`,
    `μ(W_0) = 2 |U| μ(E)`, and `μ(⋂_{s ∈ F} α_s W_0) = 2 |⋂_{s ∈ F} s U| μ(E)`. -/
lemma symmetric_union_overlap_lower_bound
    (cardU cardI volE ε : ℝ)
    (hU : 0 < cardU) (hI : 0 ≤ cardI) (hE : 0 < volE) (hε : 0 ≤ ε) :
    2 * cardI * volE / (2 * cardU * volE + ε) ≤
      2 * cardI * volE / (2 * cardU * volE) := by
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  linarith

/-- As `ε ↓ 0`, the ratio `2 |I| μ(E) / (2 |U| μ(E) + ε)` equals `|I| / |U|` at `ε = 0`. -/
lemma symmetric_union_ratio_exact (cardU cardI volE : ℝ) (hE : volE ≠ 0) :
    2 * cardI * volE / (2 * cardU * volE) = cardI / cardU := by
  have h2E : (2 * volE) ≠ 0 := mul_ne_zero two_ne_zero hE
  calc 2 * cardI * volE / (2 * cardU * volE)
      = (cardI * (2 * volE)) / (cardU * (2 * volE)) := by ring
    _ = cardI / cardU := mul_div_mul_right cardI cardU h2E

/-- Dilation invariance of overlap ratio: scaling every volume by `r^4` (for `r > 0`)
    leaves the ratio unchanged. -/
lemma dilation_ratio_invariant (r : ℝ) (hr : 0 < r) (num den : ℝ) :
    (r ^ 4 * num) / (r ^ 4 * den) = num / den := by
  have hr4 : r ^ 4 ≠ 0 := pow_ne_zero 4 hr.ne'
  exact mul_div_mul_left num den hr4

end GeometricOverlap

end R407

end

/-! ## R407.TreeExpansion -/

@[expose] public section

/-!
# R407, Section 7 & Theorem 1.3: Free Word-Ball Expansion Constant

Formalizes Section 7 and the exact constants in Theorem 1.3 of:
  Peng, Tang, Zheng, "Exact Fourier–Schur Realization and Failure of Noncommutative Restriction"

Key results:
* Forest edge-counting inequality for a finite nonempty subset `U` of a `(q + 1)`-regular tree
  with `k ≥ 1` components and external neighbor set `N`:
    `|N| ≥ (q - 1) |U| + k + 1 ≥ (q - 1) |U| + 2`.
* Iterated ball expansion bound (eq. (7.1)):
    `|B_R U| ≥ q^R |U| + 2 (q^R - 1) / (q - 1)`.
* Exact free-group word ball cardinality in `F_r` (`q = 2r - 1`):
    `|B_n| = 1 + (q + 1) (q^n - 1) / (q - 1)`.
* Exact asymptotic ratio:
    `lim_{n → ∞} |B_{R + n}| / |B_n| = q^R`.
* Specialization to `F_2` (`r = 2, q = 3`):
    `δ_{B_R} = 3^{-R}`, `c(B_R) = 3^{-R/2}`, `c(Γ) = 0`.
-/

open Filter Topology

namespace R407

section TreeExpansion

/-- Forest edge-counting inequality from Section 7:
    In a `(q + 1)`-regular tree, if `U` is a finite nonempty set with `k ≥ 1` induced forest
    components and external neighbor set `N`, then:
    * internal edges = `|U| - k`,
    * boundary edges from `U` to `N` = `(q + 1)|U| - 2(|U| - k) = (q - 1)|U| + 2k`,
    * total edges on `U ∪ N` satisfy `(|U| - k) + ((q - 1)|U| + 2k) ≤ |U| + |N| - 1`,
    giving `|N| ≥ (q - 1)|U| + k + 1 ≥ (q - 1)|U| + 2`. -/
lemma tree_external_neighbor_bound (q cardU cardN k : ℕ)
    (hk : 1 ≤ k) (hforest : (cardU - k) + ((q - 1) * cardU + 2 * k) ≤ cardU + cardN - 1)
    (hUk : k ≤ cardU) (hN_pos : 1 ≤ cardU + cardN) :
    (q - 1) * cardU + 2 ≤ cardN := by
  omega

/-- Single-step ball expansion: `|B_1 U| = |U| + |N| ≥ q |U| + 2`. -/
lemma tree_ball_one_step (q cardU cardN : ℕ)
    (hq : 1 ≤ q) (hN : (q - 1) * cardU + 2 ≤ cardN) :
    q * cardU + 2 ≤ cardU + cardN := by
  have h1 : q * cardU = cardU + (q - 1) * cardU := by
    cases q with
    | zero => omega
    | succ q' => simp [add_mul, add_comm]
  omega

/-- Iterated ball expansion inequality (eq. (7.1)) in exact integer form:
    `(q - 1) * b R ≥ q^R * (q - 1) * b 0 + 2 * (q^R - 1)`
    whenever `b (R + 1) ≥ q * b R + 2` for all `R`. -/
theorem tree_ball_expansion_iter (q : ℕ) (hq : 2 ≤ q) (b : ℕ → ℕ)
    (hstep : ∀ R : ℕ, q * b R + 2 ≤ b (R + 1)) :
    ∀ R : ℕ, q ^ R * (q - 1) * b 0 + 2 * (q ^ R - 1) ≤ (q - 1) * b R := by
  intro R
  induction R with
  | zero => simp
  | succ R ih =>
    have hs : q * b R + 2 ≤ b (R + 1) := hstep R
    have hmul : (q - 1) * (q * b R + 2) ≤ (q - 1) * b (R + 1) :=
      Nat.mul_le_mul_left (q - 1) hs
    have hqpow : 1 ≤ q ^ R := Nat.one_le_pow R q (by omega)
    have hqpow1 : 1 ≤ q ^ (R + 1) := Nat.one_le_pow (R + 1) q (by omega)
    calc q ^ (R + 1) * (q - 1) * b 0 + 2 * (q ^ (R + 1) - 1)
        = q * (q ^ R * (q - 1) * b 0 + 2 * (q ^ R - 1)) + 2 * (q - 1) := by
            have hpow : q ^ (R + 1) = q * q ^ R := by rw [pow_succ']
            rw [hpow]
            zify [hqpow, show 1 ≤ q * q ^ R by nlinarith, show 1 ≤ q by omega]
            ring
      _ ≤ q * ((q - 1) * b R) + 2 * (q - 1) := by
            exact Nat.add_le_add_right (Nat.mul_le_mul_left q ih) _
      _ = (q - 1) * (q * b R + 2) := by ring
      _ ≤ (q - 1) * b (R + 1) := hmul

/-- Real-valued version of eq. (7.1):
    `|B_R U| ≥ q^R |U| + 2 (q^R - 1) / (q - 1)`. -/
theorem tree_ball_expansion_real (q : ℕ) (hq : 2 ≤ q) (b : ℕ → ℕ)
    (hstep : ∀ R : ℕ, q * b R + 2 ≤ b (R + 1)) (R : ℕ) :
    (q : ℝ) ^ R * (b 0 : ℝ) + 2 * ((q : ℝ) ^ R - 1) / ((q : ℝ) - 1) ≤ (b R : ℝ) := by
  have h := tree_ball_expansion_iter q hq b hstep R
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hpow : 1 ≤ q ^ R := Nat.one_le_pow R q (by omega)
  have hr : ((q : ℝ) ^ R) * ((q : ℝ) - 1) * (b 0 : ℝ) + 2 * ((q : ℝ) ^ R - 1) ≤
      ((q : ℝ) - 1) * (b R : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr h
    simpa [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_sub hpow] using this
  have hcalc : ((q : ℝ) - 1) * ((q : ℝ) ^ R * (b 0 : ℝ) + 2 * ((q : ℝ) ^ R - 1) / ((q : ℝ) - 1)) ≤
      ((q : ℝ) - 1) * (b R : ℝ) := by
    calc ((q : ℝ) - 1) * ((q : ℝ) ^ R * (b 0 : ℝ) + 2 * ((q : ℝ) ^ R - 1) / ((q : ℝ) - 1))
        = (q : ℝ) ^ R * ((q : ℝ) - 1) * (b 0 : ℝ) + 2 * ((q : ℝ) ^ R - 1) := by
            field_simp [hq1_pos.ne'] <;> ring
      _ ≤ ((q : ℝ) - 1) * (b R : ℝ) := hr
  exact le_of_mul_le_mul_left hcalc hq1_pos

/-- Corollary of eq. (7.1): `q^R ≤ |B_R U| / |U|` for every finite nonempty `U`. -/
lemma tree_ball_expansion_ratio_ge (q : ℕ) (hq : 2 ≤ q) (b : ℕ → ℕ)
    (hb0 : 0 < b 0) (hstep : ∀ R : ℕ, q * b R + 2 ≤ b (R + 1)) (R : ℕ) :
    (q : ℝ) ^ R ≤ (b R : ℝ) / (b 0 : ℝ) := by
  have hb0_pos : (0 : ℝ) < (b 0 : ℝ) := Nat.cast_pos.mpr hb0
  have h1 := tree_ball_expansion_real q hq b hstep R
  have hnonneg : 0 ≤ 2 * ((q : ℝ) ^ R - 1) / ((q : ℝ) - 1) := by
    apply div_nonneg
    · have : (1 : ℝ) ≤ (q : ℝ) ^ R := one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega))
      linarith
    · have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
  rw [le_div_iff₀ hb0_pos]
  linarith

/-- Exact cardinality of the word ball `B_n` in the free group `F_r` with `q = 2r - 1`:
    `|B_n| = 1 + (q + 1) (q^n - 1) / (q - 1)`. -/
noncomputable def freeBallCard (q n : ℕ) : ℝ :=
  1 + ((q : ℝ) + 1) * ((q : ℝ) ^ n - 1) / ((q : ℝ) - 1)

lemma freeBallCard_zero (q : ℕ) : freeBallCard q 0 = 1 := by
  simp [freeBallCard]

lemma freeBallCard_one (q : ℕ) (hq : 2 ≤ q) : freeBallCard q 1 = (q : ℝ) + 2 := by
  unfold freeBallCard
  have hq1 : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  field_simp [hq1]
  ring

/-- For `F_2` (`q = 3`): `|B_n| = 2 * 3^n - 1`. -/
lemma freeBallCard_three (n : ℕ) : freeBallCard 3 n = 2 * (3 : ℝ) ^ n - 1 := by
  unfold freeBallCard
  ring

/-- Exact asymptotic ratio in Section 7: `|B_{R + n}| / |B_n| → q^R` as `n → ∞`. -/
theorem tendsto_freeBallCard_ratio (q R : ℕ) (hq : 2 ≤ q) :
    Tendsto (fun n : ℕ => freeBallCard q (R + n) / freeBallCard q n) atTop (𝓝 ((q : ℝ) ^ R)) := by
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hinv_zero : Tendsto (fun n : ℕ => ((q : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hq_gt1)
  have hrewrite : ∀ n : ℕ,
      freeBallCard q (R + n) / freeBallCard q n =
        ((q : ℝ) ^ R * ((q : ℝ) + 1) - 2 * ((q : ℝ) ^ n)⁻¹) /
          (((q : ℝ) + 1) - 2 * ((q : ℝ) ^ n)⁻¹) := by
    intro n
    unfold freeBallCard
    have hpow_ne : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n (by linarith)
    rw [pow_add]
    field_simp [hq1_ne, hpow_ne]
    ring
  simp_rw [hrewrite]
  have hnum : Tendsto (fun n : ℕ => (q : ℝ) ^ R * ((q : ℝ) + 1) - 2 * ((q : ℝ) ^ n)⁻¹)
      atTop (𝓝 ((q : ℝ) ^ R * ((q : ℝ) + 1) - 2 * 0)) :=
    tendsto_const_nhds.sub (hinv_zero.const_mul 2)
  have hden : Tendsto (fun n : ℕ => ((q : ℝ) + 1) - 2 * ((q : ℝ) ^ n)⁻¹)
      atTop (𝓝 (((q : ℝ) + 1) - 2 * 0)) :=
    tendsto_const_nhds.sub (hinv_zero.const_mul 2)
  have hdiv := hnum.div hden (by linarith)
  change Tendsto (fun n : ℕ => ((q : ℝ)^R * ((q : ℝ)+1) - 2*((q : ℝ)^n)⁻¹) /
    ((q : ℝ)+1 - 2*((q : ℝ)^n)⁻¹)) atTop _ at hdiv
  simpa [mul_div_cancel_right₀ _ (show (q : ℝ) + 1 ≠ 0 by linarith)] using hdiv

/-- Exact constants in Theorem 1.3 for `F_2` (`r = 2, q = 3`):
    `δ_{B_R} = 3^{-R}`, `c(B_R) = 3^{-R/2}`, and `c(Γ) = lim_{R → ∞} 3^{-R/2} = 0`. -/
noncomputable def deltaBR (R : ℕ) : ℝ := ((3 : ℝ) ^ R)⁻¹

noncomputable def cBR (R : ℕ) : ℝ := Real.sqrt (deltaBR R)

lemma deltaBR_eq (R : ℕ) : deltaBR R = ((3 : ℝ) ^ R)⁻¹ := rfl

lemma cBR_eq (R : ℕ) : cBR R = (3 : ℝ) ^ (-(R : ℝ) / 2) := by
  unfold cBR deltaBR
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (3 : ℝ) R, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1
  ring

lemma deltaBR_antitone {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) : deltaBR R₂ ≤ deltaBR R₁ := by
  unfold deltaBR
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) h

lemma cBR_tendsto_zero : Tendsto cBR atTop (𝓝 0) := by
  have h0 : Tendsto (fun R : ℕ => ((3 : ℝ) ^ R)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3))
  have h1 : Tendsto (fun R : ℕ => Real.sqrt (((3 : ℝ) ^ R)⁻¹)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp h0
  rw [Real.sqrt_zero] at h1
  exact h1

/-- Theorem 1.3 (exact expansion constant on `F_2`, `q = 3`):
    `a_{B_R} = 3^R`, so `δ_{B_R} = 3^{-R}`, `c(B_R) = 3^{-R/2}`, and `c(Γ) = 0`. -/
theorem theorem_1_3_constants (R : ℕ) :
    (∀ n : ℕ, freeBallCard 3 n = 2 * (3 : ℝ) ^ n - 1) ∧
    Tendsto (fun n : ℕ => freeBallCard 3 (R + n) / freeBallCard 3 n) atTop (𝓝 ((3 : ℝ) ^ R)) ∧
    deltaBR R = ((3 : ℝ) ^ R)⁻¹ ∧
    cBR R = (3 : ℝ) ^ (-(R : ℝ) / 2) ∧
    Tendsto cBR atTop (𝓝 0) :=
  ⟨freeBallCard_three,
   tendsto_freeBallCard_ratio 3 R (by norm_num),
   deltaBR_eq R,
   cBR_eq R,
   cBR_tendsto_zero⟩

end TreeExpansion

end R407

end

/-! ## R407.ActualTree -/

@[expose] public section

/-! Actual reduced-word balls and expansion, rather than prescribed cardinalities. -/
namespace R407
open FreeGroup Finset
noncomputable section

abbrev Letter := Fin 2 × Bool
def flipLetter (a : Letter) : Letter := (a.1,!a.2)
def letter (a : Letter) : FreeRankTwo := FreeGroup.mk [a]

lemma flipLetter_flip (a : Letter) : flipLetter (flipLetter a) = a := by
  rcases a with ⟨a,b⟩
  cases b <;> rfl

lemma letter_inv (a : Letter) : (letter a)⁻¹ = letter (flipLetter a) := by
  rcases a with ⟨a,b⟩
  cases b <;> rfl

lemma toWord_letter (a : Letter) : (letter a).toWord = [a] := by
  simp [letter,FreeGroup.toWord_mk,FreeGroup.reduce_singleton]

def goodLetter (a : Letter) (u : FreeRankTwo) : Prop :=
  u.toWord.head? ≠ some (flipLetter a)

instance (a : Letter) (u : FreeRankTwo) : Decidable (goodLetter a u) := by
  unfold goodLetter
  infer_instance

lemma goodLetter_iff (a : Letter) (u : FreeRankTwo) :
    goodLetter a u ↔ (letter a*u).toWord = a::u.toWord := by
  rw [FreeGroup.toWord_mul,toWord_letter]
  simp only [List.singleton_append,FreeGroup.reduce.cons,FreeGroup.reduce_toWord]
  unfold goodLetter
  cases h : u.toWord with
  | nil => simp
  | cons b l =>
    rcases a with ⟨a,e⟩
    rcases b with ⟨b,f⟩
    cases e <;> cases f <;> by_cases hab : a=b <;> simp_all [flipLetter] <;>
      first | exact Ne.symm hab | (intro hh; have := congrArg List.length hh; simp at this; omega)

lemma goodLetter_norm {a : Letter} {u : FreeRankTwo} (h : goodLetter a u) :
    (letter a*u).norm = u.norm+1 := by
  simp only [FreeGroup.norm,(goodLetter_iff a u).mp h,List.length_cons]

lemma norm_letter (a : Letter) : (letter a).norm = 1 := by
  simp [FreeGroup.norm,toWord_letter]

def children (u : FreeRankTwo) : Finset FreeRankTwo :=
  (Finset.univ.filter (fun a : Letter => goodLetter a u)).image (fun a => letter a*u)

lemma mem_children {u v : FreeRankTwo} :
    v ∈ children u ↔ ∃ a : Letter, goodLetter a u ∧ letter a*u=v := by
  simp [children]

lemma children_card (u : FreeRankTwo) :
    (children u).card = if u=1 then 4 else 3 := by
  unfold children
  rw [Finset.card_image_of_injective]
  · by_cases hu : u=1
    · subst u
      simp [goodLetter,toWord_one,Fintype.card_prod]
    · obtain ⟨b,l,hl⟩ : ∃ b l, u.toWord=b::l := by
        cases h : u.toWord with
        | nil => exact (hu (toWord_eq_nil_iff.mp h)).elim
        | cons b l => exact ⟨b,l,rfl⟩
      have hf : Finset.univ.filter (fun a : Letter => goodLetter a u) =
          (Finset.univ : Finset Letter).erase (flipLetter b) := by
        ext a
        simp [goodLetter,hl]
        constructor
        · intro h he
          subst a
          exact h (flipLetter_flip b).symm
        · intro h he
          apply h
          rw [he,flipLetter_flip]
      rw [hf,Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp [hu,Fintype.card_prod]
  · intro a b hab
    have he := mul_right_cancel hab
    have hw := congrArg FreeGroup.toWord he
    simpa [toWord_letter] using hw

lemma child_parent_unique {u v w : FreeRankTwo}
    (hu : w ∈ children u) (hv : w ∈ children v) : u=v := by
  obtain ⟨a,ha,hwa⟩ := mem_children.mp hu
  obtain ⟨b,hb,hwb⟩ := mem_children.mp hv
  have he : a::u.toWord=b::v.toWord := by
    rw [← (goodLetter_iff a u).mp ha,← (goodLetter_iff b v).mp hb,hwa,hwb]
  exact FreeGroup.toWord_injective (List.cons.inj he).2

lemma child_norm {u w : FreeRankTwo} (hw : w∈children u) :
    w.norm=u.norm+1 := by
  obtain ⟨a,ha,rfl⟩ := mem_children.mp hw
  exact goodLetter_norm ha

lemma parent_exists {w : FreeRankTwo} (hw : w≠1) :
    ∃ u, w∈children u := by
  have hw' : w.toWord≠[] := fun h => hw (toWord_eq_nil_iff.mp h)
  cases h : w.toWord with
  | nil => exact (hw' h).elim
  | cons a l =>
    have hr : FreeGroup.reduce l=l := by
      have he := FreeGroup.reduce_toWord w
      rw [h,FreeGroup.reduce.cons] at he
      cases hh : FreeGroup.reduce l with
      | nil =>
        rw [hh] at he
        simp at he
        simp [← he]
      | cons b L =>
        rw [hh] at he
        simp only [List.casesOn] at he
        split_ifs at he with hc
        · have hlen : L.length + 1 ≤ l.length := by
            simpa [hh] using (FreeGroup.reduce.red (L:=l)).length_le
          have hh' := congrArg List.length he
          simp at hh'
          omega
        · exact (List.cons.inj he).2
    let u := FreeGroup.mk l
    have hu : u.toWord=l := by simp [u,FreeGroup.toWord_mk,hr]
    have ht : (letter a*u).toWord=w.toWord := by
      simp [FreeGroup.toWord_mul,toWord_letter,hu,← h,FreeGroup.reduce_toWord]
    refine ⟨u,mem_children.mpr ⟨a,?_,FreeGroup.toWord_injective ht⟩⟩
    apply (goodLetter_iff a u).mpr
    rw [ht,h,hu]

def allChildren (U : Finset FreeRankTwo) := U.biUnion children

lemma mem_allChildren {U : Finset FreeRankTwo} {w : FreeRankTwo} :
    w∈allChildren U ↔ ∃ u∈U,w∈children u := by
  simp [allChildren]

lemma allChildren_card (U : Finset FreeRankTwo) :
    (allChildren U).card = 3*U.card+(if 1∈U then 1 else 0) := by
  unfold allChildren
  rw [Finset.card_biUnion]
  · simp_rw [children_card]
    have h : (fun u : FreeRankTwo => if u=1 then (4:ℕ) else 3) =
        fun u => 3+if u=1 then 1 else 0 := by
      funext u
      split_ifs <;> omega
    rw [h,Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq',mul_comm]
  · intro u hu v hv huv
    change Disjoint (children u) (children v)
    rw [Finset.disjoint_left]
    intro w hw h'
    exact huv (child_parent_unique hw h')

def closedNeighbors (U : Finset FreeRankTwo) :=
  U ∪ (U.biUnion (fun u => Finset.univ.image (fun a : Letter => letter a*u)))

lemma mem_closedNeighbors {U : Finset FreeRankTwo} {w : FreeRankTwo} :
    w∈closedNeighbors U ↔ w∈U ∨ ∃ u∈U,∃ a : Letter,letter a*u=w := by
  simp [closedNeighbors]

lemma allChildren_subset_neighbors (U : Finset FreeRankTwo) :
    allChildren U ⊆ closedNeighbors U := by
  intro w hw
  obtain ⟨u,hu,hc⟩ := mem_allChildren.mp hw
  obtain ⟨a,_,rfl⟩ := mem_children.mp hc
  exact mem_closedNeighbors.mpr (Or.inr ⟨u,hu,a,rfl⟩)

lemma parent_mem_neighbors {U : Finset FreeRankTwo} {u w : FreeRankTwo}
    (hw : w∈U) (h : w∈children u) : u∈closedNeighbors U := by
  obtain ⟨a,ha,he⟩ := mem_children.mp h
  refine mem_closedNeighbors.mpr (Or.inr ⟨w,hw,flipLetter a,?_⟩)
  rw [← he,← letter_inv,← mul_assoc,inv_mul_cancel,one_mul]

/-- Actual free-rank-two tree expansion by the left-child orientation. -/
theorem closedNeighbors_card (U : Finset FreeRankTwo) (hU : U.Nonempty) :
    3*U.card+2 ≤ (closedNeighbors U).card := by
  have hsub := allChildren_subset_neighbors U
  by_cases h1 : 1∈U
  · have hnot : (1:FreeRankTwo) ∉ allChildren U := by
      intro hw
      obtain ⟨u,hu,hc⟩ := mem_allChildren.mp hw
      have := child_norm hc
      simp at this
    have hi : insert 1 (allChildren U) ⊆ closedNeighbors U := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact mem_closedNeighbors.mpr (Or.inl h1)
      · exact hsub hw
    have hcard := Finset.card_le_card hi
    rw [Finset.card_insert_of_notMem hnot,allChildren_card,if_pos h1] at hcard
    omega
  · obtain ⟨w,hw,hm⟩ := Finset.exists_min_image U FreeGroup.norm hU
    have hw1 : w≠1 := fun he => h1 (he ▸ hw)
    obtain ⟨u,hu⟩ := parent_exists hw1
    have hnorm := child_norm hu
    have hnot (x : FreeRankTwo) (hx : x.norm≤w.norm) : x∉allChildren U := by
      intro h
      obtain ⟨v,hv,hc⟩ := mem_allChildren.mp h
      have h' := child_norm hc
      have h'' := hm v hv
      omega
    have hw' := hnot w le_rfl
    have hu' := hnot u (by omega)
    have huw : u≠w := by
      intro he
      rw [he] at hnorm
      omega
    have hi : insert u (insert w (allChildren U)) ⊆ closedNeighbors U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact parent_mem_neighbors hw hu
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact mem_closedNeighbors.mpr (Or.inl hw)
      · exact hsub hx
    have hcard := Finset.card_le_card hi
    rw [Finset.card_insert_of_notMem (by simp [huw,hu']),Finset.card_insert_of_notMem hw',
      allChildren_card,if_neg h1] at hcard
    omega

end
end R407

end

/-! ## R407.ActualWordBall -/

@[expose] public section
open scoped Pointwise
open Filter Topology
namespace R407
open FreeGroup Finset
noncomputable section

def wordShell : ℕ → Finset FreeRankTwo
  | 0 => {1}
  | n+1 => allChildren (wordShell n)

lemma mem_wordShell (n : ℕ) (w : FreeRankTwo) :
    w∈wordShell n ↔ w.norm=n := by
  induction n generalizing w with
  | zero => simp [wordShell,FreeGroup.norm_eq_zero]
  | succ n ih =>
    change w∈allChildren (wordShell n) ↔ w.norm=n+1
    rw [mem_allChildren]
    constructor
    · rintro ⟨u,hu,h⟩
      rw [child_norm h,(ih u).mp hu]
    · intro hw
      have hne : w≠1 := by
        intro he
        rw [he,FreeGroup.norm_one] at hw
        omega
      obtain ⟨u,hu⟩ := parent_exists hne
      have hn := child_norm hu
      exact ⟨u,(ih u).mpr (by omega),hu⟩

def wordBall : ℕ → Finset FreeRankTwo
  | 0 => {1}
  | n+1 => wordBall n ∪ wordShell (n+1)

lemma mem_wordBall (n : ℕ) (w : FreeRankTwo) :
    w∈wordBall n ↔ w.norm≤n := by
  induction n with
  | zero => simp [wordBall,FreeGroup.norm_eq_zero]
  | succ n ih =>
    simp only [wordBall,Finset.mem_union,ih,mem_wordShell]
    omega

lemma wordShell_card_succ (n : ℕ) :
    (wordShell (n+1)).card=4*3^n := by
  induction n with
  | zero =>
    change (allChildren {1}).card=_
    simp [allChildren_card]
  | succ n ih =>
    change (allChildren (wordShell (n+1))).card=_
    rw [allChildren_card,ih]
    have h : (1:FreeRankTwo) ∉ wordShell (n+1) := by simp [mem_wordShell]
    rw [if_neg h,add_zero,pow_succ]
    ring

theorem actual_wordBall_card (n : ℕ) :
    (wordBall n).card=2*3^n-1 := by
  induction n with
  | zero => simp [wordBall]
  | succ n ih =>
    change (wordBall n ∪ wordShell (n+1)).card=_
    rw [Finset.card_union_of_disjoint,ih,wordShell_card_succ,pow_succ]
    · have : 0<3^n := by positivity
      omega
    · rw [Finset.disjoint_left]
      intro w hw hw'
      have h := (mem_wordBall n w).mp hw
      have h' := (mem_wordShell (n+1) w).mp hw'
      omega

lemma wordBall_nonempty (n : ℕ) : (wordBall n).Nonempty := ⟨1,(mem_wordBall n 1).mpr (by simp)⟩

lemma wordBall_mul (R n : ℕ) : wordBall R * wordBall n = wordBall (R+n) := by
  ext w
  rw [Finset.mem_mul,mem_wordBall]
  constructor
  · rintro ⟨u,hu,v,hv,rfl⟩
    have h := (mem_wordBall R u).mp hu
    have h' := (mem_wordBall n v).mp hv
    exact (FreeGroup.norm_mul_le _ _).trans (by omega)
  · intro hw
    let L := w.toWord
    refine ⟨FreeGroup.mk (L.take R),?_,FreeGroup.mk (L.drop R),?_,?_⟩
    · rw [mem_wordBall]
      exact (FreeGroup.norm_mk_le).trans (by simp)
    · rw [mem_wordBall]
      apply (FreeGroup.norm_mk_le).trans
      simp [L]
      change w.toWord.length≤R+n at hw
      omega
    · rw [FreeGroup.mul_mk,List.take_append_drop,FreeGroup.mk_toWord]

lemma wordBall_one_mem (w : FreeRankTwo) :
    w∈wordBall 1 ↔ w=1 ∨ ∃ a : Letter,w=letter a := by
  rw [mem_wordBall]
  constructor
  · intro h
    cases hw : w.toWord with
    | nil => exact Or.inl (toWord_eq_nil_iff.mp hw)
    | cons a l =>
      have h' : l.length=0 := by
        unfold FreeGroup.norm at h
        rw [hw] at h
        simp only [List.length_cons] at h
        omega
      have hl : l=[] := List.length_eq_zero_iff.mp h'
      exact Or.inr ⟨a,FreeGroup.toWord_injective (by rw [hw,hl,toWord_letter])⟩
  · rintro (rfl | ⟨a,rfl⟩)
    · simp
    · rw [norm_letter]

lemma closedNeighbors_eq (U : Finset FreeRankTwo) :
    closedNeighbors U = wordBall 1 * U := by
  ext w
  rw [mem_closedNeighbors,Finset.mem_mul]
  constructor
  · rintro (h | ⟨u,hu,a,rfl⟩)
    · exact ⟨1,(wordBall_one_mem 1).mpr (Or.inl rfl),w,h,one_mul _⟩
    · exact ⟨letter a,(wordBall_one_mem _).mpr (Or.inr ⟨a,rfl⟩),u,hu,rfl⟩
  · rintro ⟨a,ha,u,hu,rfl⟩
    rcases (wordBall_one_mem _).mp ha with rfl | ⟨a,rfl⟩
    · exact Or.inl (by simpa using hu)
    · exact Or.inr ⟨u,hu,a,rfl⟩

theorem actual_wordBall_expansion (R : ℕ) (U : Finset FreeRankTwo) (hU: U.Nonempty) :
    3^R*U.card+3^R-1≤(wordBall R*U).card := by
  induction R with
  | zero =>
    simp [wordBall]
  | succ R ih =>
    have hnon : (wordBall R*U).Nonempty := by
      obtain ⟨u,hu⟩ := hU
      exact ⟨u,Finset.mem_mul.mpr ⟨1,(mem_wordBall _ 1).mpr (by simp),u,hu,by simp⟩⟩
    have hstep := closedNeighbors_card (wordBall R*U) hnon
    rw [closedNeighbors_eq,← mul_assoc,wordBall_mul] at hstep
    rw [Nat.add_comm 1 R] at hstep
    have hpow : 0<3^R := by positivity
    rw [pow_succ,show 3^R*3*U.card = 3*(3^R*U.card) by ring]
    omega

lemma invMulSet_wordBall (R:ℕ) (U : Finset FreeRankTwo) :
    invMulSet (wordBall R) U = wordBall R * U := by
  ext w
  rw [mem_invMulSet,Finset.mem_mul]
  constructor
  · rintro ⟨s,hs,u,hu,rfl⟩
    exact ⟨s⁻¹,(mem_wordBall _ _).mpr (by rwa [norm_inv_eq,← mem_wordBall]),u,hu,rfl⟩
  · rintro ⟨s,hs,u,hu,rfl⟩
    exact ⟨s⁻¹,(mem_wordBall _ _).mpr (by rwa [norm_inv_eq,← mem_wordBall]),u,hu,by simp⟩

lemma actual_expansionRatio_ge (R : ℕ) (U : Finset FreeRankTwo) (hU: U.Nonempty) :
    (3:ℝ)^R≤expansionRatio (wordBall R) U := by
  have h := actual_wordBall_expansion R U hU
  have hpow : 0<3^R := by positivity
  have h' : 3^R*U.card≤(wordBall R*U).card := by omega
  rw [expansionRatio,invMulSet_wordBall,le_div_iff₀ (by exact_mod_cast hU.card_pos)]
  exact_mod_cast h'

lemma actual_wordBall_ratio (R n : ℕ) :
    expansionRatio (wordBall R) (wordBall n) = freeBallCard 3 (R+n) / freeBallCard 3 n := by
  rw [expansionRatio,invMulSet_wordBall,wordBall_mul,actual_wordBall_card,actual_wordBall_card,
    freeBallCard_three,freeBallCard_three]
  have h (i : ℕ) : 1≤2*3^i := by
    have : 0<3^i := by positivity
    omega
  simp only [Nat.cast_sub (h _),Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]

theorem actual_wordBall_expansion_inf (R : ℕ) :
    sInf {a : ℝ | ∃ U:Finset FreeRankTwo,U.Nonempty ∧ a=expansionRatio (wordBall R) U} = (3:ℝ)^R := by
  have hnon : ({a : ℝ | ∃ U:Finset FreeRankTwo,U.Nonempty ∧ a=expansionRatio (wordBall R) U}:Set ℝ).Nonempty :=
    ⟨_,wordBall 0,wordBall_nonempty 0,rfl⟩
  have hb : BddBelow ({a : ℝ | ∃ U:Finset FreeRankTwo,U.Nonempty ∧ a=expansionRatio (wordBall R) U}:Set ℝ) := by
    refine ⟨3^R,?_⟩
    rintro x ⟨U,hU,rfl⟩
    exact actual_expansionRatio_ge R U hU
  apply le_antisymm
  · apply ge_of_tendsto (tendsto_freeBallCard_ratio 3 R (by norm_num))
    apply Filter.Eventually.of_forall
    intro n
    rw [← actual_wordBall_ratio]
    exact csInf_le hb ⟨wordBall n,wordBall_nonempty n,rfl⟩
  · apply le_csInf hnon
    rintro x ⟨U,hU,rfl⟩
    exact actual_expansionRatio_ge R U hU

theorem actual_wordBall_overlap_sup (R : ℕ) :
    sSup {a : ℝ | ∃ U:Finset FreeRankTwo,U.Nonempty ∧ a=overlapRatio (wordBall R) U} = ((3:ℝ)^R)⁻¹ := by
  have hpos : 0<(3:ℝ)^R := by positivity
  have hopt : ∀ ε>0,∃ W:Finset FreeRankTwo,W.Nonempty ∧ expansionRatio (wordBall R) W ≤ 3^R+ε := by
    intro ε hε
    have ht := tendsto_freeBallCard_ratio 3 R (by norm_num)
    have he := (tendsto_order.mp ht).2 _ (show (3:ℝ)^R<3^R+ε by linarith)
    obtain ⟨n,hn⟩ := he.exists
    exact ⟨wordBall n,wordBall_nonempty n,by rw [actual_wordBall_ratio]; exact hn.le⟩
  have hr := overlap_eq_inv_expansion (wordBall_nonempty R) hpos (actual_expansionRatio_ge R) hopt
  have hs : BddAbove ({a : ℝ | ∃ U:Finset FreeRankTwo,U.Nonempty ∧ a=overlapRatio (wordBall R) U}:Set ℝ) := by
    refine ⟨(3^R:ℝ)⁻¹,?_⟩
    rintro x ⟨U,hU,rfl⟩
    exact hr.1 U hU
  have hn : ({a : ℝ | ∃ U:Finset FreeRankTwo,U.Nonempty ∧ a=overlapRatio (wordBall R) U}:Set ℝ).Nonempty :=
    ⟨_,wordBall 0,wordBall_nonempty 0,rfl⟩
  apply le_antisymm
  · apply csSup_le hn
    rintro x ⟨U,hU,rfl⟩
    exact hr.1 U hU
  · by_contra! h
    obtain ⟨V,hV,hV'⟩ := hr.2 ((((3:ℝ)^R)⁻¹-sSup {a : ℝ | ∃ U:Finset FreeRankTwo,U.Nonempty ∧ a=overlapRatio (wordBall R) U})/2) (by linarith)
    have hV'' := le_csSup hs (show overlapRatio (wordBall R) V ∈ {a:ℝ|∃ W:Finset FreeRankTwo,W.Nonempty ∧ a=overlapRatio (wordBall R) W} from ⟨V,hV,rfl⟩)
    linarith

end
end R407

end

/-! ## R407.ActualOverlapUpper -/

@[expose] public section

namespace R407
open MeasureTheory Set Matrix
open scoped ENNReal
noncomputable section
variable {d : ℕ} {Γ : Type*} [Group Γ] [DecidableEq Γ] [Countable Γ]
local instance : MeasurableSpace Γ := ⊤
local instance : MeasurableSingletonClass Γ := ⟨fun _=>trivial⟩

def geometricInter (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (F:Finset Γ) (W:Set (RealMat d)) : Set (RealMat d) :=
  ⋂ s ∈ F, matrixAction ρ s '' W

def orbitFiber (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (W:Set (RealMat d)) (x:RealMat d) : Set Γ :=
  {g | matrixAction ρ g x ∈ W}

lemma geomInter_measurable (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ)
    (F:Finset Γ) (W:Set (RealMat d)) (hW:MeasurableSet W) :
    MeasurableSet (geometricInter ρ F W) :=
  MeasurableSet.biInter F.finite_toSet.countable (fun s _=>(matrixAction_measEmbedding ρ s).measurableSet_image.mpr hW)

lemma orbitFiber_mass (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (W:Set (RealMat d)) (x:RealMat d) :
    (∑' g:Γ,W.indicator (fun _=>(1:ℝ≥0∞)) (matrixAction ρ g x)) = (Measure.count : Measure Γ) (orbitFiber ρ W x) := by
  have he : (fun g:Γ=>W.indicator (fun _=>(1:ℝ≥0∞)) (matrixAction ρ g x)) =
      (orbitFiber ρ W x).indicator (fun _=> (1:ℝ≥0∞)) := rfl
  rw [← lintegral_count,he,lintegral_indicator (show MeasurableSet (orbitFiber ρ W x) from trivial)]
  simp

lemma orbitFiber_inter_iff (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (F:Finset Γ)
    (W:Set (RealMat d)) (x:RealMat d) (g:Γ) :
    g ∈ orbitFiber ρ (geometricInter ρ F W) x ↔ ∀ s ∈ F,s⁻¹*g ∈ orbitFiber ρ W x := by
  simp only [orbitFiber,geometricInter,mem_setOf_eq,mem_iInter]
  constructor
  · intro h s hs
    obtain ⟨y,hy,he⟩ := h s hs
    have h' := congrArg (matrixAction ρ s⁻¹) he
    rw [← matrixAction_mul,inv_mul_cancel,matrixAction_one,←matrixAction_mul] at h'
    exact h' ▸ hy
  · intro h s hs
    exact ⟨matrixAction ρ (s⁻¹*g) x,h s hs,by rw [←matrixAction_mul,←mul_assoc,mul_inv_cancel,one_mul]⟩

lemma orbitFiber_inter_finset (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ)
    (F:Finset Γ) (W:Set (RealMat d)) (x:RealMat d) (hF:F.Nonempty)
    (hfin:(orbitFiber ρ W x).Finite) :
    orbitFiber ρ (geometricInter ρ F W) x = ↑(finIntersect F hfin.toFinset) := by
  ext g
  simp only [Finset.mem_coe,mem_finIntersect hF,Set.Finite.mem_toFinset]
  exact orbitFiber_inter_iff ρ F W x g

/-- True Lebesgue upper bound on the overlap of any measurable finite-volume
set, from the finite-group overlap bound; no asserted fiber finiteness. -/
theorem geometric_overlap_upper (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ)
    (hρ:Function.Injective ρ) [DiscreteTopology (Set.range (matRep ρ))]
    (F:Finset Γ) (hF:F.Nonempty) (W:Set (RealMat d)) (hW:MeasurableSet W)
    (hWfin:(volume : Measure (RealMat d)) W < ∞)
    (C:ℝ) (hC:0 ≤ C) (hCfin:∀ U:Finset Γ,U.Nonempty → overlapRatio F U ≤ C) :
    (volume : Measure (RealMat d)) (geometricInter ρ F W) ≤ ENNReal.ofReal C * volume W := by
  obtain ⟨D,hD,_,_,_,hdis⟩ := actual_domain_exists ρ hρ
  let f : RealMat d → ℝ≥0∞ := fun x=>∑' g:Γ,W.indicator (fun _=>(1:ℝ≥0∞)) (matrixAction ρ g x)
  let l : RealMat d → ℝ≥0∞ := fun x=>∑' g:Γ,(geometricInter ρ F W).indicator (fun _=>(1:ℝ≥0∞)) (matrixAction ρ g x)
  have hf : Measurable f := Measurable.tsum (fun g=>(measurable_const.indicator hW).comp (matrixAction_cont ρ g).measurable)
  have h1 := hdis (W.indicator (fun _=>(1:ℝ≥0∞))) (measurable_const.indicator hW)
  have h2 := hdis ((geometricInter ρ F W).indicator (fun _=>(1:ℝ≥0∞))) (measurable_const.indicator (geomInter_measurable ρ F W hW))
  rw [lintegral_indicator hW] at h1
  rw [lintegral_indicator (geomInter_measurable ρ F W hW)] at h2
  simp only [lintegral_const,one_mul,Measure.restrict_apply_univ] at h1 h2
  change volume W = ∫⁻ x in D,f x ∂volume at h1
  change volume (geometricInter ρ F W) = ∫⁻x in D,l x ∂volume at h2
  have hfinite : ∀ᵐ x ∂((volume : Measure (RealMat d)).restrict D),f x < ∞ := ae_lt_top hf (by rw [←h1]; exact hWfin.ne)
  have hbound : ∀ᵐ x ∂((volume : Measure (RealMat d)).restrict D),l x ≤ ENNReal.ofReal C*f x := by
    filter_upwards [hfinite] with x hx
    have hfval : f x = (Measure.count : Measure Γ) (orbitFiber ρ W x) := orbitFiber_mass ρ W x
    have hfin : (orbitFiber ρ W x).Finite := by
      rw [hfval,Measure.count_apply (show MeasurableSet (orbitFiber ρ W x) from trivial)] at hx
      exact encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp hx.ne)
    let U := hfin.toFinset
    have hUval : f x = (U.card:ℝ≥0∞) := hfval.trans (Measure.count_apply_finite _ hfin)
    have hIval : l x = ((finIntersect F U).card:ℝ≥0∞) := by
      change (∑'g:Γ,(geometricInter ρ F W).indicator (fun _=>(1:ℝ≥0∞)) (matrixAction ρ g x))=_
      rw [orbitFiber_mass,orbitFiber_inter_finset ρ F W x hF hfin,Measure.count_apply_finset]
    rw [hUval,hIval]
    by_cases hU:U.Nonempty
    · have h := hCfin U hU
      unfold overlapRatio at h
      rw [div_le_iff₀ (by exact_mod_cast hU.card_pos : (0:ℝ)<U.card)] at h
      have h' := ENNReal.ofReal_le_ofReal h
      simpa [ENNReal.ofReal_mul hC] using h'
    · have he:U=∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      simp [he,finIntersect]
  rw [h2,h1,← lintegral_const_mul _ hf]
  exact lintegral_mono_ae hbound

end
end R407

end

/-! ## R407.ActualFreeMinus -/

@[expose] public section
namespace R407
open Matrix Set
noncomputable section

def modFourRep : FreeRankTwo →* SpecialLinearGroup (Fin 2) (ZMod 4) :=
  (SpecialLinearGroup.map (Int.castRingHom (ZMod 4))).comp rankTwoEmbedding

def even4 (x:ZMod 4) : Prop := x=0∨x=2

lemma even4_mul_zero (x y:ZMod 4) (hx:even4 x) (hy:even4 y) : x*y=0 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | (unfold even4; decide) | decide

lemma even4_add (x y:ZMod 4) (hx:even4 x) (hy:even4 y) : even4 (x+y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | (unfold even4; decide) | decide

lemma even4_neg (x:ZMod 4) (hx:even4 x) : even4 (-x) := by
  rcases hx with rfl | rfl <;> unfold even4 <;> decide

def diagOdd (M:Matrix (Fin 2) (Fin 2) (ZMod 4)) : Prop :=
  M 0 0=1 ∧ M 1 1=1 ∧ even4 (M 0 1) ∧ even4 (M 1 0)

lemma diagOdd_mul (M N:Matrix (Fin 2) (Fin 2) (ZMod 4)) (hM:diagOdd M) (hN:diagOdd N) :
    diagOdd (M*N) := by
  rcases hM with ⟨h1,h2,h3,h4⟩
  rcases hN with ⟨k1,k2,k3,k4⟩
  unfold diagOdd
  simp only [Matrix.mul_apply,Fin.sum_univ_two,h1,h2,k1,k2,one_mul,mul_one,
    even4_mul_zero _ _ h3 k4,even4_mul_zero _ _ h4 k3,add_zero,zero_add]
  exact ⟨trivial,trivial,even4_add _ _ k3 h3,even4_add _ _ h4 k4⟩

lemma modFourRep_diagOdd (g:FreeRankTwo) : diagOdd (modFourRep g).val := by
  refine FreeGroup.induction_on g ?_ ?_ ?_ ?_
  · rw [map_one]
    unfold diagOdd even4
    decide
  · intro i
    fin_cases i
    · change diagOdd (modFourRep (FreeGroup.of 0)).val
      change diagOdd (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 4))
      unfold diagOdd even4
      decide
    · change diagOdd (modFourRep (FreeGroup.of 1)).val
      change diagOdd (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) (ZMod 4))
      unfold diagOdd even4
      decide
  · intro i hi
    rw [map_inv]
    change diagOdd (Matrix.adjugate (modFourRep (FreeGroup.of i)).val)
    rw [Matrix.adjugate_fin_two]
    rcases hi with ⟨h1,h2,h3,h4⟩
    unfold diagOdd
    simp [h1,h2,even4_neg _ h3,even4_neg _ h4]
  · intro x y hx hy
    rw [map_mul]
    exact diagOdd_mul _ _ hx hy

theorem rankTwo_not_minus_identity (g:FreeRankTwo) :
    (realRankTwoEmbedding g).val ≠ -(1:Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have h00 := congrArg (fun A:Matrix (Fin 2) (Fin 2) ℝ=>A 0 0) h
  change ((rankTwoEmbedding g).val 0 0:ℝ)=(-1:ℝ) at h00
  have hint : (rankTwoEmbedding g).val 0 0=(-1:ℤ) := by exact_mod_cast h00
  have hmod := (modFourRep_diagOdd g).1
  change ((rankTwoEmbedding g).val 0 0:ZMod 4)=1 at hmod
  rw [hint] at hmod
  exact (by decide : (-1:ZMod 4)≠1) hmod

lemma explicit_rep_range_discrete :
    DiscreteTopology (Set.range (matRep realRankTwoEmbedding)) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  apply Metric.isOpen_singleton_iff.mpr
  refine ⟨1,by norm_num,?_⟩
  intro y hy
  have hx : x.val∈Set.range rankTwoRealCoordinates := by
    obtain ⟨g,hg⟩:=x.property
    exact ⟨g,hg⟩
  have hy' : y.val∈Set.range rankTwoRealCoordinates := by
    obtain ⟨g,hg⟩:=y.property
    exact ⟨g,hg⟩
  obtain ⟨g,hg⟩ := hx
  apply Subtype.ext
  exact rankTwoRealCoordinates_isolated g _ hy' (by rw [hg]; exact hy) |>.trans hg

end
end R407

end

/-! ## R407.ActualOverlapPieces -/

@[expose] public section
namespace R407
open MeasureTheory Set Matrix
open scoped ENNReal Pointwise
noncomputable section

abbrev SignedWord := FreeRankTwo × Bool
def signedAct (p:SignedWord) (x:RealMat 2) : RealMat 2 :=
  if p.2 then matrixAction realRankTwoEmbedding p.1 x else -matrixAction realRankTwoEmbedding p.1 x

def signedCenter (p:SignedWord) : RealMat 2 := signedAct p (fun i j => (1:Matrix (Fin 2) (Fin 2) ℝ) i j)

def signedInt (p:SignedWord) (i j:Fin 2) : ℤ :=
  if p.2 then (rankTwoEmbedding p.1).val i j else -(rankTwoEmbedding p.1).val i j

lemma signedCenter_int (p:SignedWord) (i j:Fin 2) : signedCenter p i j = (signedInt p i j:ℝ) := by
  rcases p with ⟨g,b⟩
  cases b <;> simp [signedCenter,signedAct,signedInt,matrixAction,alphaAct,realRankTwoEmbedding]

lemma signedCenter_injective : Function.Injective signedCenter := by
  intro p q h
  rcases p with ⟨g,b⟩
  rcases q with ⟨h',c⟩
  have he (i j:Fin 2) : signedInt (g,b) i j=signedInt (h',c) i j := by
    exact_mod_cast (show ((signedInt (g,b) i j):ℝ)=((signedInt (h',c) i j):ℝ) by rw [←signedCenter_int,←signedCenter_int,h])
  cases b <;> cases c
  · have hgh : rankTwoEmbedding g=rankTwoEmbedding h' := by
      apply Subtype.ext; ext i j
      simpa [signedInt] using he i j
    exact Prod.ext (rankTwoEmbedding_injective hgh) rfl
  · have hm := he 0 0
    change -(rankTwoEmbedding g).val 0 0 = (rankTwoEmbedding h').val 0 0 at hm
    have hg := (modFourRep_diagOdd g).1
    have hh := (modFourRep_diagOdd h').1
    change ((rankTwoEmbedding g).val 0 0:ZMod 4)=1 at hg
    change ((rankTwoEmbedding h').val 0 0:ZMod 4)=1 at hh
    have hz := congrArg (fun x:ℤ=>(x:ZMod 4)) hm
    simp only [Int.cast_neg,hg,hh] at hz
    exact ((by decide : (-1:ZMod 4) ≠ 1) hz).elim
  · have hm := he 0 0
    change (rankTwoEmbedding g).val 0 0 = -(rankTwoEmbedding h').val 0 0 at hm
    have hg := (modFourRep_diagOdd g).1
    have hh := (modFourRep_diagOdd h').1
    change ((rankTwoEmbedding g).val 0 0:ZMod 4)=1 at hg
    change ((rankTwoEmbedding h').val 0 0:ZMod 4)=1 at hh
    have hz := congrArg (fun x:ℤ=>(x:ZMod 4)) hm
    simp only [Int.cast_neg,hg,hh] at hz
    exact ((by decide : (-1:ZMod 4) ≠ 1) hz.symm).elim
  · have hgh : rankTwoEmbedding g=rankTwoEmbedding h' := by
      apply Subtype.ext; ext i j
      simpa [signedInt] using he i j
    exact Prod.ext (rankTwoEmbedding_injective hgh) rfl

lemma signedCenter_separated {p q:SignedWord} (hne:p ≠ q) :
    1 ≤ dist (signedCenter p) (signedCenter q) := by
  by_contra! h
  have he := (dist_pi_lt_iff (by norm_num:0 < (1:ℝ))).mp h
  apply hne
  apply signedCenter_injective
  funext i j
  have hh := (dist_pi_lt_iff (by norm_num:0 < (1:ℝ))).mp (he i) j
  rw [signedCenter_int,signedCenter_int,Real.dist_eq] at hh
  by_contra! hne'
  have hi : signedInt p i j ≠ signedInt q i j := by
    intro hz
    apply hne'
    simpa [signedCenter_int,hz]
  have habs := Int.one_le_abs (sub_ne_zero.mpr hi)
  have habs' : (1:ℝ) ≤ |((signedInt p i j:ℤ):ℝ)-((signedInt q i j:ℤ):ℝ)| := by exact_mod_cast habs
  linarith

lemma signedAct_cont (p:SignedWord) : Continuous (signedAct p) := by
  unfold signedAct
  split_ifs
  · exact matrixAction_cont _ _
  · exact (matrixAction_cont _ _).neg

lemma signedAct_neg (p:SignedWord) (x:RealMat 2) :
    signedAct (p.1,!p.2) x = -signedAct p x := by
  rcases p with ⟨g,b⟩
  cases b <;> simp [signedAct]

lemma matrixAction_neg (g:FreeRankTwo) (x:RealMat 2) :
    matrixAction realRankTwoEmbedding g (-x) = -matrixAction realRankTwoEmbedding g x := by
  change rmatMul (realRankTwoEmbedding g).val (-x) = -(rmatMul (realRankTwoEmbedding g).val x)
  let A : Matrix (Fin 2) (Fin 2) ℝ := (realRankTwoEmbedding g).val
  let X : Matrix (Fin 2) (Fin 2) ℝ := x
  change A * (-X) = -(A * X)
  exact Matrix.mul_neg A X

lemma signedAct_comp (s:FreeRankTwo) (p:SignedWord) (x:RealMat 2) :
    matrixAction realRankTwoEmbedding s (signedAct p x) = signedAct (s*p.1,p.2) x := by
  rcases p with ⟨g,b⟩
  cases b <;> simp [signedAct,matrixAction_neg,matrixAction_mul]

lemma signedAct_homeo (p:SignedWord) : ∃e:RealMat 2 ≃ₜ RealMat 2,
    (e:RealMat 2 → RealMat 2)=signedAct p := by
  refine ⟨{ toFun:=signedAct p
            invFun:=signedAct (p.1⁻¹,p.2)
            left_inv:=?_
            right_inv:=?_
            continuous_toFun:=signedAct_cont p
            continuous_invFun:=signedAct_cont _},rfl⟩
  · intro x
    rcases p with ⟨g,b⟩
    cases b <;> simp [signedAct,matrixAction_neg,←matrixAction_mul,matrixAction_one]
  · intro x
    rcases p with ⟨g,b⟩
    cases b <;> simp [signedAct,matrixAction_neg,←matrixAction_mul,matrixAction_one]

lemma signedAct_image_open (p:SignedWord) (E:Set (RealMat 2)) (hE:IsOpen E) :
    IsOpen (signedAct p '' E) := by
  obtain ⟨e,he⟩ := signedAct_homeo p
  rw [←he]
  exact e.isOpenMap _ hE

lemma signedAct_preserving (p:SignedWord) : MeasurePreserving (signedAct p) volume volume := by
  letI : (volume : Measure (RealMat 2)).IsAddHaarMeasure := by
    change (volume : Measure (Fin 2 → Fin 2 → ℝ)).IsAddHaarMeasure
    rw [volume_pi]
    letI : (volume : Measure (Fin 2 → ℝ)).IsAddHaarMeasure := by rw [volume_pi]; infer_instance
    infer_instance
  unfold signedAct
  split_ifs
  · exact matrixAction_measurePreserving _ _
  · exact (Measure.measurePreserving_neg volume).comp (matrixAction_measurePreserving _ _)

lemma signedAct_image_volume (p:SignedWord) (E:Set (RealMat 2)) (hE:IsOpen E) :
    (volume : Measure (RealMat 2)) (signedAct p '' E)=volume E := by
  have h := signedAct_preserving p
  have hm := (signedAct_image_open p E hE).measurableSet
  obtain ⟨e,he⟩ := signedAct_homeo p
  have hinj : Function.Injective (signedAct p) := by rw [←he]; exact e.injective
  have h' := h.measure_preimage hm.nullMeasurableSet
  rw [hinj.preimage_image] at h'
  exact h'.symm

/-- A genuinely open, positive finite seed with disjoint signed translates
on any finite index set. The seed need not contain the origin. -/
theorem signed_seed (L:Finset SignedWord) :
    ∃ E:Set (RealMat 2), IsOpen E ∧ 0 < (volume : Measure (RealMat 2)) E ∧ volume E < ∞ ∧
      (∀ p ∈ L,signedAct p '' E ⊆ Metric.ball (signedCenter p) (1/3)) ∧
      (↑L:Set SignedWord).PairwiseDisjoint (fun p=>signedAct p '' E) := by
  let x0 : RealMat 2 := fun i j=>(1:Matrix (Fin 2) (Fin 2) ℝ) i j
  let E := Metric.ball x0 1 ∩ ⋂ p ∈ L,signedAct p ⁻¹' Metric.ball (signedCenter p) (1/3)
  have hE : IsOpen E := Metric.isOpen_ball.inter (isOpen_biInter_finset (fun p _=> Metric.isOpen_ball.preimage (signedAct_cont p)))
  have hx : x0 ∈ E := by
    simp [E,x0,signedCenter]
  have hpos := hE.measure_pos volume ⟨x0,hx⟩
  have hfinite : (volume : Measure (RealMat 2)) E < ∞ :=
    (measure_mono (show E ⊆ Metric.ball x0 1 from inter_subset_left)).trans_lt (measure_ball_lt_top)
  have hsub : ∀p ∈ L,signedAct p '' E ⊆ Metric.ball (signedCenter p) (1/3) := by
    rintro p hp y ⟨z,hz,rfl⟩
    exact mem_iInter.mp (mem_iInter.mp hz.2 p) hp
  refine ⟨E,hE,hpos,hfinite,hsub,?_⟩
  intro p hp q hq hpq
  apply Disjoint.mono (hsub p hp) (hsub q hq)
  apply Metric.ball_disjoint_ball
  linarith [signedCenter_separated hpq]

end
end R407

end

/-! ## R407.ActualOverlapLower -/

@[expose] public section

namespace R407
open MeasureTheory Set Matrix
open scoped Pointwise ENNReal
noncomputable section

def signedUnion (U:Finset FreeRankTwo) (E:Set (RealMat 2)) : Set (RealMat 2) :=
  ⋃ p ∈ (U ×ˢ (Finset.univ:Finset Bool)),signedAct p '' E

lemma mem_signedUnion (U:Finset FreeRankTwo) (E:Set (RealMat 2)) (y:RealMat 2) :
    y ∈ signedUnion U E ↔ ∃g ∈ U,∃b:Bool,∃x ∈ E,signedAct (g,b) x=y := by
  simp only [signedUnion,mem_iUnion,mem_image,Finset.mem_product,Finset.mem_univ,and_true]
  constructor
  · rintro ⟨⟨g,b⟩,hg,x,hx,rfl⟩
    exact ⟨g,hg,b,x,hx,rfl⟩
  · rintro ⟨g,hg,b,x,hx,rfl⟩
    exact ⟨(g,b),hg,x,hx,rfl⟩

lemma signedUnion_open (U:Finset FreeRankTwo) (E:Set (RealMat 2)) (hE:IsOpen E) :
    IsOpen (signedUnion U E) :=
  isOpen_iUnion (fun p=>isOpen_iUnion (fun _=>signedAct_image_open p E hE))

lemma signedUnion_symmetric (U:Finset FreeRankTwo) (E:Set (RealMat 2)) :
    ∀ y:RealMat 2,y ∈ signedUnion U E → -y ∈ signedUnion U E := by
  intro y hy
  obtain ⟨g,hg,b,x,hx,rfl⟩ := (mem_signedUnion U E y).mp hy
  exact (mem_signedUnion U E _).mpr ⟨g,hg,!b,x,hx,signedAct_neg (g,b) x⟩

lemma signedUnion_volume (U:Finset FreeRankTwo) (E:Set (RealMat 2)) (hE:IsOpen E)
    (hd:(↑(U×ˢ(Finset.univ:Finset Bool)):Set SignedWord).PairwiseDisjoint (fun p=>signedAct p '' E)) :
    (volume : Measure (RealMat 2)) (signedUnion U E) = 2*U.card*volume E := by
  unfold signedUnion
  rw [measure_biUnion_finset hd (fun p _=>(signedAct_image_open p E hE).measurableSet)]
  simp_rw [signedAct_image_volume _ E hE]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_product]
  simp [mul_comm,mul_left_comm,mul_assoc]

lemma image_signedUnion (s:FreeRankTwo) (U:Finset FreeRankTwo) (E:Set (RealMat 2)) :
    matrixAction realRankTwoEmbedding s '' signedUnion U E =
      signedUnion (U.image (fun g=>s*g)) E := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨g,hg,b,x,hx,rfl⟩ := (mem_signedUnion U E z).mp hz
    exact (mem_signedUnion _ _ _).mpr ⟨s*g,Finset.mem_image.mpr ⟨g,hg,rfl⟩,b,x,hx,(signedAct_comp s (g,b) x).symm⟩
  · intro hy
    obtain ⟨g,hg,b,x,hx,rfl⟩ := (mem_signedUnion _ _ _).mp hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hg
    exact ⟨signedAct (u,b) x,(mem_signedUnion _ _ _).mpr ⟨u,hu,b,x,hx,rfl⟩,signedAct_comp s (u,b) x⟩

lemma finIntersect_subset_mul (F U:Finset FreeRankTwo) (hF:F.Nonempty) :
    finIntersect F U ⊆ F*U := by
  intro g hg
  have hf := hF
  obtain ⟨s,hs⟩:=hf
  exact Finset.mem_mul.mpr ⟨s,hs,s⁻¹*g,(mem_finIntersect hF).mp hg s hs,by group⟩

lemma signedUnion_intersection (F U:Finset FreeRankTwo) (hF:F.Nonempty) (E:Set (RealMat 2))
    (hd:(↑((F*U)×ˢ(Finset.univ:Finset Bool)):Set SignedWord).PairwiseDisjoint (fun p=>signedAct p '' E)) :
    geometricInter realRankTwoEmbedding F (signedUnion U E) = signedUnion (finIntersect F U) E := by
  ext y
  simp only [geometricInter,mem_iInter,image_signedUnion]
  constructor
  · intro hy
    have hf := hF
    obtain ⟨s0,hs0⟩:=hf
    obtain ⟨g,hg,b,x,hx,hyx⟩ := (mem_signedUnion _ _ _).mp (hy s0 hs0)
    have hg' : g ∈ F*U := by
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hg
      exact Finset.mem_mul.mpr ⟨s0,hs0,u,hu,rfl⟩
    refine (mem_signedUnion _ _ _).mpr ⟨g,(mem_finIntersect hF).mpr ?_,b,x,hx,hyx⟩
    intro s hs
    obtain ⟨w,hw,c,z,hz,hzy⟩ := (mem_signedUnion _ _ _).mp (hy s hs)
    have hw' : w ∈ F*U := by
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hw
      exact Finset.mem_mul.mpr ⟨s,hs,u,hu,rfl⟩
    have he : (g,b)=(w,c) := by
      by_cases he : (g,b)=(w,c)
      · exact he
      · exfalso
        have hp1 : (g,b) ∈ (↑((F*U)×ˢ(Finset.univ:Finset Bool)):Set SignedWord) := by
          simp only [Finset.mem_coe,Finset.mem_product,Finset.mem_univ,and_true]
          exact hg'
        have hp2 : (w,c) ∈ (↑((F*U)×ˢ(Finset.univ:Finset Bool)):Set SignedWord) := by
          simp only [Finset.mem_coe,Finset.mem_product,Finset.mem_univ,and_true]
          exact hw'
        have hd' := hd hp1 hp2 he
        exact Set.disjoint_left.mp hd' (show y ∈ signedAct (g,b) '' E from ⟨x,hx,hyx⟩)
          (show y ∈ signedAct (w,c) '' E from ⟨z,hz,hzy⟩)
    have hgw : g=w := congrArg Prod.fst he
    obtain ⟨u,hu,hh⟩:=Finset.mem_image.mp hw
    rw [hgw,←hh,←mul_assoc,inv_mul_cancel,one_mul]
    exact hu
  · intro hy s hs
    obtain ⟨g,hg,b,x,hx,hyx⟩ := (mem_signedUnion _ _ _).mp hy
    exact (mem_signedUnion _ _ _).mpr ⟨g,Finset.mem_image.mpr ⟨s⁻¹*g,(mem_finIntersect hF).mp hg s hs,by group⟩,b,x,hx,hyx⟩

/-- Exact open symmetric finite-volume orbit-piece realization of the
finite overlap ratio; no formal scalar volumes. -/
theorem signedUnion_exact_overlap (F U:Finset FreeRankTwo) (hF:F.Nonempty) (hU:U.Nonempty) :
    ∃ E W:Set (RealMat 2),IsOpen E ∧ 0 < (volume : Measure (RealMat 2)) E ∧ volume E < ∞ ∧
      IsOpen W ∧ (∀ y ∈ W,-y ∈ W) ∧ Bornology.IsBounded W ∧
      (volume : Measure (RealMat 2)) W=2*U.card*volume E ∧
      volume (geometricInter realRankTwoEmbedding F W)=2*(finIntersect F U).card*volume E := by
  let L := (U ∪ (F*U))×ˢ(Finset.univ:Finset Bool)
  obtain ⟨E,hE,hEp,hEf,hballs,hdis⟩:=signed_seed L
  have hsub : (↑(U×ˢ(Finset.univ:Finset Bool)):Set SignedWord) ⊆ ↑L := by
    rintro ⟨g,b⟩ hg
    simp [L] at *
    exact Or.inl hg
  have hsub' : (↑((F*U)×ˢ(Finset.univ:Finset Bool)):Set SignedWord) ⊆ ↑L := by
    rintro ⟨g,b⟩ hg
    simp [L] at *
    exact Or.inr hg
  have hsub'' : (↑((finIntersect F U)×ˢ(Finset.univ:Finset Bool)):Set SignedWord) ⊆ ↑L := by
    rintro ⟨g,b⟩ hg
    simp at hg
    exact hsub' (by simp only [Finset.mem_coe,Finset.mem_product,Finset.mem_univ,and_true]; exact finIntersect_subset_mul F U hF hg)
  let W := signedUnion U E
  have hbound : Bornology.IsBounded W := by
    have hb : W ⊆ ⋃ p ∈ L,Metric.ball (signedCenter p) (1/3) := by
      intro y hy
      obtain ⟨g,hg,b,x,hx,rfl⟩ := (mem_signedUnion _ _ _).mp hy
      exact mem_iUnion.mpr ⟨(g,b),mem_iUnion.mpr ⟨hsub (by simp [hg]),hballs _ (hsub (by simp [hg])) ⟨x,hx,rfl⟩⟩⟩
    apply Bornology.IsBounded.subset _ hb
    exact (Bornology.isBounded_biUnion_finset L).mpr (fun p _=>Metric.isBounded_ball)
  refine ⟨E,W,hE,hEp,hEf,signedUnion_open U E hE,signedUnion_symmetric U E,hbound,
    signedUnion_volume U E hE (fun p hp q hq hpq=>hdis (hsub hp) (hsub hq) hpq),?_⟩
  rw [signedUnion_intersection F U hF E (fun p hp q hq hpq=>hdis (hsub' hp) (hsub' hq) hpq)]
  exact signedUnion_volume _ E hE (fun p hp q hq hpq=>hdis (hsub'' hp) (hsub'' hq) hpq)

end
end R407

end

/-! ## R407.ActualFiniteRatios -/

@[expose] public section
namespace R407
open Set Finset
noncomputable section
open Classical
variable {Γ : Type*} [Group Γ] [DecidableEq Γ]

def finiteOverlap (F:Finset Γ) : ℝ := sSup {a:ℝ | ∃ U:Finset Γ,U.Nonempty ∧ a=overlapRatio F U}
def finiteExpansion (F:Finset Γ) : ℝ := sInf {a:ℝ | ∃ U:Finset Γ,U.Nonempty ∧ a=expansionRatio F U}

lemma overlapRatio_le_one (F U:Finset Γ) (hF:F.Nonempty) (hU:U.Nonempty) :
    overlapRatio F U ≤ 1 := by
  obtain ⟨s,hs⟩ := hF
  have hF' : F.Nonempty := ⟨s,hs⟩
  have hsub : (finIntersect F U).image (fun g=>s⁻¹*g) ⊆ U := by
    rintro g hg
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hg
    exact (mem_finIntersect hF').mp hw s hs
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b h=>mul_left_cancel h)] at hc
  unfold overlapRatio
  rw [div_le_one (by exact_mod_cast hU.card_pos)]
  exact_mod_cast hc

lemma one_le_expansionRatio (F U:Finset Γ) (hF:F.Nonempty) (hU:U.Nonempty) :
    1 ≤ expansionRatio F U := by
  obtain ⟨s,hs⟩ := hF
  have hsub : U.image (fun g=>s⁻¹*g) ⊆ invMulSet F U := by
    rintro g hg
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hg
    exact mem_invMulSet.mpr ⟨s,hs,w,hw,rfl⟩
  have hc:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b h=>mul_left_cancel h)] at hc
  unfold expansionRatio
  rw [one_le_div (by exact_mod_cast hU.card_pos)]
  exact_mod_cast hc

lemma finiteOverlap_bdd (F:Finset Γ) (hF:F.Nonempty) :
    BddAbove {a:ℝ | ∃ U:Finset Γ,U.Nonempty ∧ a=overlapRatio F U} :=
  ⟨1,by rintro _ ⟨U,hU,rfl⟩; exact overlapRatio_le_one F U hF hU⟩

lemma finiteExpansion_bdd (F:Finset Γ) (hF:F.Nonempty) :
    BddBelow {a:ℝ | ∃ U:Finset Γ,U.Nonempty ∧ a=expansionRatio F U} :=
  ⟨1,by rintro _ ⟨U,hU,rfl⟩; exact one_le_expansionRatio F U hF hU⟩

lemma finiteOverlap_ge (F U:Finset Γ) (hF:F.Nonempty) (hU:U.Nonempty) :
    overlapRatio F U ≤ finiteOverlap F :=
  le_csSup (finiteOverlap_bdd F hF) ⟨U,hU,rfl⟩

lemma finiteOverlap_nonneg (F:Finset Γ) (hF:F.Nonempty) : 0 ≤ finiteOverlap F :=
  (overlapRatio_nonneg F {1}).trans (finiteOverlap_ge F {1} hF (singleton_nonempty _))

lemma finiteExpansion_positive (F:Finset Γ) (hF:F.Nonempty) : 0<finiteExpansion F := by
  have h : 1 ≤ finiteExpansion F := by
    unfold finiteExpansion
    apply le_csInf
      (show ({a:ℝ | ∃ U:Finset Γ,U.Nonempty ∧ a=expansionRatio F U}:Set ℝ).Nonempty from ⟨_,{1},singleton_nonempty _,rfl⟩)
    rintro _ ⟨U,hU,rfl⟩
    exact one_le_expansionRatio F U hF hU
  linarith

lemma finiteExpansion_le (F U:Finset Γ) (hF:F.Nonempty) (hU:U.Nonempty) :
    finiteExpansion F ≤ expansionRatio F U :=
  csInf_le (finiteExpansion_bdd F hF) ⟨U,hU,rfl⟩

lemma finiteExpansion_approx (F:Finset Γ) (hF:F.Nonempty) (ε:ℝ) (hε:0<ε) :
    ∃ U:Finset Γ,U.Nonempty ∧ expansionRatio F U ≤ finiteExpansion F+ε := by
  by_contra! h
  have hl : finiteExpansion F+ε ≤ finiteExpansion F := by
    unfold finiteExpansion
    apply le_csInf
      (show ({a:ℝ | ∃ U:Finset Γ,U.Nonempty ∧ a=expansionRatio F U}:Set ℝ).Nonempty from ⟨_,{1},singleton_nonempty _,rfl⟩)
    rintro _ ⟨U,hU,rfl⟩
    exact (h U hU).le
  linarith

theorem finiteOverlap_reciprocal (F:Finset Γ) (hF:F.Nonempty) :
    finiteOverlap F=(finiteExpansion F)⁻¹ := by
  have h:=overlap_eq_inv_expansion hF (finiteExpansion_positive F hF)
    (fun U hU=>finiteExpansion_le F U hF hU) (fun ε hε=>finiteExpansion_approx F hF ε hε)
  apply le_antisymm
  · unfold finiteOverlap
    apply csSup_le
      (show ({a:ℝ | ∃ U:Finset Γ,U.Nonempty ∧ a=overlapRatio F U}:Set ℝ).Nonempty from ⟨_,{1},singleton_nonempty _,rfl⟩)
    rintro _ ⟨U,hU,rfl⟩
    exact h.1 U hU
  · by_contra! he
    obtain ⟨U,hU,hbound⟩ := h.2 (((finiteExpansion F)⁻¹-finiteOverlap F)/2) (by linarith)
    have := finiteOverlap_ge F U hF hU
    linarith

end
end R407

end

/-! ## R407.ActualNeighborhood -/

@[expose] public section
namespace R407
open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal Pointwise
noncomputable section

local instance realMatTwoHaar : (volume : Measure (RealMat 2)).IsAddHaarMeasure := by
  change (volume : Measure (Fin 2 → Fin 2 → ℝ)).IsAddHaarMeasure
  rw [volume_pi]
  letI : (volume : Measure (Fin 2 → ℝ)).IsAddHaarMeasure := by rw [volume_pi]; infer_instance
  infer_instance

def neighborhoodOK (W:Set (RealMat 2)) : Prop :=
  IsOpen W ∧ (0:RealMat 2) ∈ W ∧ Bornology.IsBounded W ∧ ∀x ∈ W,-x ∈ W

def geoRatio (F:Finset FreeRankTwo) (W:Set (RealMat 2)) : ℝ :=
  ((volume : Measure (RealMat 2)) (geometricInter realRankTwoEmbedding F W)).toReal /
    ((volume : Measure (RealMat 2)) W).toReal

lemma neighborhood_volume_pos {W:Set (RealMat 2)} (h:neighborhoodOK W) :
    0 < (volume : Measure (RealMat 2)) W := h.1.measure_pos volume ⟨0,h.2.1⟩
lemma neighborhood_volume_fin {W:Set (RealMat 2)} (h:neighborhoodOK W) :
    (volume : Measure (RealMat 2)) W < ∞ := h.2.2.1.measure_lt_top

lemma geometricInter_le {F:Finset FreeRankTwo} {W Z:Set (RealMat 2)} (h:W ⊆ Z) :
    geometricInter realRankTwoEmbedding F W ⊆ geometricInter realRankTwoEmbedding F Z := by
  intro x hx
  simp only [geometricInter,mem_iInter] at hx ⊢
  intro s hs
  exact image_mono h (hx s hs)

lemma geometricInter_volume_finite {F:Finset FreeRankTwo} (hF:F.Nonempty)
    {W:Set (RealMat 2)} (hW:IsOpen W) (hfin:volume W < ∞) :
    (volume : Measure (RealMat 2)) (geometricInter realRankTwoEmbedding F W) < ∞ := by
  obtain ⟨s,hs⟩:=hF
  have hsub : geometricInter realRankTwoEmbedding F W ⊆ matrixAction realRankTwoEmbedding s '' W := by
    intro x hx
    exact mem_iInter.mp (mem_iInter.mp hx s) hs
  have h:= measure_mono (μ := (volume : Measure (RealMat 2))) hsub
  have he := signedAct_image_volume (s,true) W hW
  change volume (matrixAction realRankTwoEmbedding s '' W)=volume W at he
  exact h.trans_lt (he.symm ▸ hfin)

lemma geoRatio_le_finite {F:Finset FreeRankTwo} (hF:F.Nonempty) {W:Set (RealMat 2)} (hW:neighborhoodOK W) :
    geoRatio F W ≤ finiteOverlap F := by
  letI := explicit_rep_range_discrete
  have hb := geometric_overlap_upper realRankTwoEmbedding realRankTwoEmbedding_injective F hF W
    hW.1.measurableSet (neighborhood_volume_fin hW) (finiteOverlap F) (finiteOverlap_nonneg F hF)
    (fun U hU=>finiteOverlap_ge F U hF hU)
  have hi := geometricInter_volume_finite hF hW.1 (neighborhood_volume_fin hW)
  have hfin := neighborhood_volume_fin hW
  have hp := neighborhood_volume_pos hW
  have hreal := (ENNReal.toReal_le_toReal hi.ne (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin).ne).mpr hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (finiteOverlap_nonneg F hF)] at hreal
  unfold geoRatio
  rw [div_le_iff₀ (ENNReal.toReal_pos hp.ne' hfin.ne)]
  exact hreal

lemma tiny_ball (ε:ℝ) (hε:0<ε) :
    ∃ r>0,((volume : Measure (RealMat 2)) (Metric.ball 0 r)).toReal ≤ ε := by
  let a := ((volume : Measure (RealMat 2)) (Metric.ball 0 1)).toReal
  have ha:0 ≤ a:=ENNReal.toReal_nonneg
  let r := min 1 (ε/(a+1))
  have hr:0<r := lt_min (by norm_num) (div_pos hε (by linarith))
  have hr1:r ≤ 1:=min_le_left _ _
  have hre:r ≤ ε/(a+1):=min_le_right _ _
  refine ⟨r,hr,?_⟩
  have hd : Module.finrank ℝ (RealMat 2)=4 := by
    change Module.finrank ℝ (Fin 2 → Fin 2 → ℝ)=4
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_pi]
  rw [Measure.addHaar_ball volume (0:RealMat 2) hr.le,hd,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  change r^4*a ≤ ε
  have hr4:r^4 ≤ r := by nlinarith [pow_le_pow_left₀ hr.le hr1 3,mul_le_mul_of_nonneg_left (show r^3 ≤ 1 by simpa using pow_le_pow_left₀ hr.le hr1 3) hr.le]
  have hm := mul_le_mul_of_nonneg_right hr4 ha
  have hc := (le_div_iff₀ (by linarith : 0<a+1)).mp hre
  nlinarith

/-- Adding a genuinely arbitrarily small origin ball converts the exact
finite orbit union into a symmetric bounded open neighborhood. -/
theorem geometric_overlap_approx (F U:Finset FreeRankTwo) (hF:F.Nonempty) (hU:U.Nonempty)
    (ε:ℝ) (hε:0<ε) :
    ∃ W:Set (RealMat 2),neighborhoodOK W ∧ overlapRatio F U-ε ≤ geoRatio F W := by
  obtain ⟨E,W0,hE,hEp,hEf,hW0,hWs,hWb,hWv,hIv⟩:=signedUnion_exact_overlap F U hF hU
  let e := ((volume : Measure (RealMat 2)) E).toReal
  let a := 2*(U.card:ℝ)*e
  let b := 2*((finIntersect F U).card:ℝ)*e
  have he:0<e:=ENNReal.toReal_pos hEp.ne' hEf.ne
  have hu:0<(U.card:ℝ):=by exact_mod_cast hU.card_pos
  have ha:0<a:=by dsimp [a]; positivity
  have hb:0 ≤ b:=by dsimp [b]; positivity
  have ha0 : ((volume : Measure (RealMat 2)) W0).toReal=a := by
    rw [hWv,ENNReal.toReal_mul,ENNReal.toReal_mul]; simp [a,e]
  have hb0 : ((volume : Measure (RealMat 2)) (geometricInter realRankTwoEmbedding F W0)).toReal=b := by
    rw [hIv,ENNReal.toReal_mul,ENNReal.toReal_mul]; simp [b,e]
  have hratio : overlapRatio F U=b/a := by
    unfold overlapRatio a b
    field_simp [hu.ne',he.ne'] <;> ring
  let δ := ε*a*a/(b+1)
  have hδ:0<δ:=by dsimp [δ]; positivity
  obtain ⟨r,hr,hsmall⟩:=tiny_ball δ hδ
  let W:=W0∪Metric.ball (0:RealMat 2) r
  have hW:neighborhoodOK W := by
    refine ⟨hW0.union Metric.isOpen_ball,Or.inr (by simp [hr]),hWb.union Metric.isBounded_ball,?_⟩
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (hWs x hx)
    · right
      simpa [Metric.mem_ball,dist_zero_right] using hx
  have hnum : b ≤ ((volume : Measure (RealMat 2)) (geometricInter realRankTwoEmbedding F W)).toReal := by
    rw [←hb0]
    apply (ENNReal.toReal_le_toReal (geometricInter_volume_finite hF hW0 hWb.measure_lt_top).ne
      (geometricInter_volume_finite hF hW.1 (neighborhood_volume_fin hW)).ne).mpr
    exact measure_mono (geometricInter_le (show W0 ⊆ W from subset_union_left))
  have hden : ((volume : Measure (RealMat 2)) W).toReal ≤ a+δ := by
    have hden0 := measure_union_le W0 (Metric.ball (0:RealMat 2) r) (μ:=volume)
    have hden1 := (ENNReal.toReal_le_toReal (neighborhood_volume_fin hW).ne
      (ENNReal.add_lt_top.mpr ⟨hWb.measure_lt_top,measure_ball_lt_top⟩).ne).mpr hden0
    rw [ENNReal.toReal_add hWb.measure_lt_top.ne (measure_ball_lt_top (μ:=volume)).ne,ha0] at hden1
    linarith
  have hdenpos : 0<((volume : Measure (RealMat 2)) W).toReal :=
    ENNReal.toReal_pos (neighborhood_volume_pos hW).ne' (neighborhood_volume_fin hW).ne
  have hδbound : b*δ ≤ ε*a*(a+δ) := by
    have hδeq : δ*(b+1)=ε*a*a := by dsimp [δ]; field_simp
    nlinarith [mul_nonneg hε.le (mul_nonneg ha.le hδ.le)]
  have hdif : b/a-ε ≤ b/(a+δ) := by
    rw [le_div_iff₀ (by linarith:0<a+δ)]
    have hba : b/a*a=b := div_mul_cancel₀ _ ha.ne'
    have hh : b*δ/a ≤ ε*(a+δ) := by
      rw [div_le_iff₀ ha]
      nlinarith
    nlinarith
  refine ⟨W,hW,?_⟩
  rw [hratio]
  exact hdif.trans (div_le_div_of_nonneg_left hb hdenpos hden |>.trans (div_le_div_of_nonneg_right hnum hdenpos.le))

end
end R407

end

/-! ## R407.ActualLocalModulus -/

@[expose] public section
namespace R407
open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal Pointwise
noncomputable section
open Classical

local instance realMatTwoHaar2 : (volume : Measure (RealMat 2)).IsAddHaarMeasure := by
  change (volume : Measure (Fin 2 → Fin 2 → ℝ)).IsAddHaarMeasure
  rw [volume_pi]
  letI : (volume : Measure (Fin 2 → ℝ)).IsAddHaarMeasure := by rw [volume_pi]; infer_instance
  infer_instance

lemma act_smul_real (s:FreeRankTwo) (r:ℝ) (x:RealMat 2) :
    matrixAction realRankTwoEmbedding s (r•x)=r•matrixAction realRankTwoEmbedding s x :=
  alphaAct_smul _ _ _

lemma geometricInter_smul (F:Finset FreeRankTwo) (r:ℝ) (hr:r ≠ 0)
    (W:Set (RealMat 2)) :
    geometricInter realRankTwoEmbedding F (r•W)=r•geometricInter realRankTwoEmbedding F W := by
  ext x
  constructor
  · intro hx
    refine mem_smul_set.mpr ⟨r⁻¹•x,?_,by simp [smul_smul,hr]⟩
    simp only [geometricInter,mem_iInter] at hx ⊢
    intro s hs
    obtain ⟨y,hy,hyx⟩:=hx s hs
    obtain ⟨z,hz,rfl⟩:=mem_smul_set.mp hy
    refine ⟨z,hz,?_⟩
    rw [←hyx,act_smul_real,smul_smul,inv_mul_cancel₀ hr,one_smul]
  · rintro ⟨y,hy,rfl⟩
    simp only [geometricInter,mem_iInter] at hy ⊢
    intro s hs
    obtain ⟨z,hz,rfl⟩:=hy s hs
    exact ⟨r•z,smul_mem_smul_set hz,act_smul_real _ _ _⟩

lemma geoRatio_smul (F:Finset FreeRankTwo) (r:ℝ) (hr:0<r) (W:Set (RealMat 2)) :
    geoRatio F (r•W)=geoRatio F W := by
  unfold geoRatio
  rw [geometricInter_smul F r hr.ne',Measure.addHaar_smul volume r _,Measure.addHaar_smul volume r _,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  apply mul_div_mul_left
  exact (abs_pos.mpr (pow_ne_zero _ hr.ne')).ne'

lemma neighborhoodOK_smul {W:Set (RealMat 2)} (h:neighborhoodOK W) (r:ℝ) (hr:0<r) :
    neighborhoodOK (r•W) := by
  refine ⟨h.1.smul₀ hr.ne',?_,?_,?_⟩
  · exact mem_smul_set.mpr ⟨0,h.2.1,smul_zero _⟩
  · obtain ⟨R,hR⟩ := h.2.2.1.subset_ball 0
    apply Metric.isBounded_ball (x:=0) (r:=r*R) |>.subset
    rintro y ⟨x,hx,rfl⟩
    have hx' := hR hx
    simp only [Metric.mem_ball,dist_zero_right] at hx' ⊢
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_lt_mul_of_pos_left hx' hr
  · rintro y ⟨x,hx,rfl⟩
    exact ⟨-x,h.2.2.2 x hx,by simp⟩

def isLocalBasis (B:ℕ → Set (RealMat 2)) : Prop :=
  (∀n,neighborhoodOK (B n)) ∧ Antitone B ∧
    ∀r:ℝ,0<r → ∀ᶠ n in atTop,B n ⊆ Metric.ball 0 r

/-- Any admissible neighborhood dilates to a true nested symmetric
neighborhood basis, and each member has exactly the same overlap ratio. -/
theorem actual_scaled_basis (W:Set (RealMat 2)) (hW:neighborhoodOK W) :
    ∃ B:ℕ → Set (RealMat 2),isLocalBasis B ∧ ∀F n,geoRatio F (B n)=geoRatio F W := by
  obtain ⟨R,hR⟩ := hW.2.2.1.subset_ball 0
  have hRp:0<R := by simpa using hR hW.2.1
  obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp hW.1 0 hW.2.1
  let t:=min (1/2:ℝ) (ε/(2*R))
  have ht:0<t:=lt_min (by norm_num) (div_pos hε (by positivity))
  have ht2:t ≤ 1/2:=min_le_left _ _
  have ht1:t<1:=by linarith
  have htε:t*R<ε := by
    have hh := (le_div_iff₀ (by positivity : 0<2*R)).mp (min_le_right (1/2:ℝ) (ε/(2*R)))
    nlinarith
  have hsub : t•W ⊆ W := by
    rintro y ⟨x,hx,rfl⟩
    apply hball
    have hx' := hR hx
    simp only [Metric.mem_ball,dist_zero_right] at hx' ⊢
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    exact (mul_lt_mul_of_pos_left hx' ht).trans htε
  let B:ℕ → Set (RealMat 2):=fun n=>t^n•W
  refine ⟨B,⟨fun n=>neighborhoodOK_smul hW _ (pow_pos ht n),?_,?_⟩,?_⟩
  · apply antitone_nat_of_succ_le
    intro n
    change t^(n+1)•W ⊆ t^n•W
    rw [pow_succ,←smul_smul]
    exact smul_set_mono hsub
  · intro r hr
    have htend : Tendsto (fun n:ℕ=>t^n*R) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ht.le ht1).mul_const R
    filter_upwards [(tendsto_order.mp htend).2 r hr] with n hn
    rintro y ⟨x,hx,rfl⟩
    have hx' := hR hx
    simp only [Metric.mem_ball,dist_zero_right] at hx' ⊢
    rw [norm_smul,Real.norm_of_nonneg (pow_nonneg ht.le _)]
    exact (mul_lt_mul_of_pos_left hx' (pow_pos ht n)).trans hn
  · intro F n
    exact geoRatio_smul F _ (pow_pos ht n) W

/-- Definition using general shrinking filters, which includes arbitrary
neighborhood bases. Shrinking is expressed by eventual containment in each
open origin ball. The reverse bound is achieved by nested sequences. -/
def localOverlap (F:Finset FreeRankTwo) : ℝ :=
  sSup {a:ℝ | ∃ l:Filter (Set (RealMat 2)), l.NeBot ∧
      (∀ᶠ W in l, neighborhoodOK W) ∧
      (∀r:ℝ,0<r → ∀ᶠ W in l,W ⊆ Metric.ball 0 r) ∧ a=liminf (geoRatio F) l}

lemma localOverlap_upper_filter (F:Finset FreeRankTwo) (hF:F.Nonempty)
    (l:Filter (Set (RealMat 2))) (hne:l.NeBot) (hL:∀ᶠ W in l,neighborhoodOK W) :
    liminf (geoRatio F) l ≤ finiteOverlap F := by
  letI:=hne
  apply liminf_le_of_le
  · exact ⟨0,Filter.eventually_map.mpr (Eventually.of_forall (fun W=>div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))⟩
  · intro b hb
    obtain ⟨W,hW,hbW⟩ := (hL.and hb).exists
    exact hbW.trans (geoRatio_le_finite hF hW)

lemma actual_scaled_filter (W:Set (RealMat 2)) (hW:neighborhoodOK W) (F:Finset FreeRankTwo) :
    ∃ l:Filter (Set (RealMat 2)),l.NeBot ∧ (∀ᶠ V in l,neighborhoodOK V) ∧
      (∀r:ℝ,0<r → ∀ᶠ V in l,V ⊆ Metric.ball 0 r) ∧
      liminf (geoRatio F) l=geoRatio F W := by
  obtain ⟨B,hB,he⟩:=actual_scaled_basis W hW
  let l:=Filter.map B atTop
  have hne:l.NeBot:=Filter.NeBot.map (by infer_instance : (atTop : Filter ℕ).NeBot) B
  refine ⟨l,hne,Filter.eventually_map.mpr (Eventually.of_forall hB.1),
    fun r hr=>Filter.eventually_map.mpr (hB.2.2 r hr),?_⟩
  letI:=hne
  have h : ∀ᶠ V in l,geoRatio F V=geoRatio F W :=
    Filter.eventually_map.mpr (Eventually.of_forall (he F))
  have hcon := liminf_congr h
  simpa only [liminf_const] using hcon
/-- Eq. (1.4) of V6: actual Lebesgue local conjugation overlap, with
no hypothetical volume/counting disintegration or cardinality inputs. -/
theorem localOverlap_eq_finite (F:Finset FreeRankTwo) (hF:F.Nonempty) :
    localOverlap F=finiteOverlap F := by
  have hbounded : BddAbove {a:ℝ | ∃ l:Filter (Set (RealMat 2)),l.NeBot ∧
      (∀ᶠ W in l,neighborhoodOK W) ∧ (∀r:ℝ,0<r → ∀ᶠ W in l,W ⊆ Metric.ball 0 r) ∧
      a=liminf (geoRatio F) l} :=
    ⟨finiteOverlap F,by rintro a ⟨l,hne,hL,_,rfl⟩; exact localOverlap_upper_filter F hF l hne hL⟩
  have hb : neighborhoodOK (Metric.ball (0:RealMat 2) 1) := by
    refine ⟨Metric.isOpen_ball,by simp,Metric.isBounded_ball,?_⟩
    intro x hx
    simpa [Metric.mem_ball,dist_zero_right] using hx
  have hnon : ({a:ℝ | ∃ l:Filter (Set (RealMat 2)),l.NeBot ∧
      (∀ᶠ W in l,neighborhoodOK W) ∧ (∀r:ℝ,0<r → ∀ᶠ W in l,W ⊆ Metric.ball 0 r) ∧
      a=liminf (geoRatio F) l}:Set ℝ).Nonempty := by
    obtain ⟨l,hne,hL,hshr,he⟩:=actual_scaled_filter _ hb F
    exact ⟨_,l,hne,hL,hshr,rfl⟩
  apply le_antisymm
  · unfold localOverlap
    apply csSup_le hnon
    rintro a ⟨l,hne,hL,_,rfl⟩
    exact localOverlap_upper_filter F hF l hne hL
  · unfold finiteOverlap
    apply csSup_le
    · exact ⟨overlapRatio F {1},{1},Finset.singleton_nonempty _,rfl⟩
    · rintro a ⟨U,hU,rfl⟩
      by_contra! h
      obtain ⟨W,hW,hnear⟩ := geometric_overlap_approx F U hF hU ((overlapRatio F U-localOverlap F)/2) (by linarith)
      obtain ⟨l,hne,hL,hshr,he⟩:=actual_scaled_filter W hW F
      have hbound : geoRatio F W ≤ localOverlap F := le_csSup hbounded ⟨l,hne,hL,hshr,he.symm⟩
      linarith

theorem localOverlap_eq_inv_expansion (F:Finset FreeRankTwo) (hF:F.Nonempty) :
    localOverlap F=(finiteExpansion F)⁻¹ := by rw [localOverlap_eq_finite F hF,finiteOverlap_reciprocal F hF]

end
end R407

end

/-! ## R407.ActualOverlapFinal -/

@[expose] public section
namespace R407
open Set Filter Topology
noncomputable section
open Classical
lemma finiteOverlap_antitone {F H:Finset FreeRankTwo} (hF:F.Nonempty) (hFH:F ⊆ H) :
    finiteOverlap H ≤ finiteOverlap F := by
  unfold finiteOverlap
  apply csSup_le
  · exact ⟨_,{1},Finset.singleton_nonempty _,rfl⟩
  · rintro _ ⟨U,hU,rfl⟩
    have hH:F.Nonempty:=hF
    have hH':H.Nonempty:=hF.mono hFH
    have hs:finIntersect H U ⊆ finIntersect F U := by
      intro g hg
      rw [mem_finIntersect hF]
      exact fun s hs=>(mem_finIntersect hH').mp hg s (hFH hs)
    have hb : overlapRatio H U ≤ overlapRatio F U := by
      unfold overlapRatio
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hs) (by positivity)
    exact hb.trans (finiteOverlap_ge F U hF hU)

def localC (U:Set FreeRankTwo) : ℝ :=
  sInf {a:ℝ|∃ F:Finset FreeRankTwo,F.Nonempty ∧ (↑F:Set FreeRankTwo) ⊆ U ∧ a=Real.sqrt (localOverlap F)}

lemma localC_bdd (U:Set FreeRankTwo) :
    BddBelow {a:ℝ|∃ F:Finset FreeRankTwo,F.Nonempty ∧ (↑F:Set FreeRankTwo) ⊆ U ∧ a=Real.sqrt (localOverlap F)} :=
  ⟨0,by rintro _ ⟨F,hF,hFU,rfl⟩; exact Real.sqrt_nonneg _⟩

lemma localOverlap_wordBall (R:ℕ) : localOverlap (wordBall R)=((3:ℝ)^R)⁻¹ := by
  rw [localOverlap_eq_finite (wordBall R) (wordBall_nonempty R)]
  exact actual_wordBall_overlap_sup R

theorem localC_wordBall (R:ℕ) :
    localC (wordBall R:Set FreeRankTwo) = (3:ℝ)^(-(R:ℝ)/2) := by
  have h : localC (wordBall R:Set FreeRankTwo)=Real.sqrt (localOverlap (wordBall R)) := by
    apply le_antisymm
    · exact csInf_le (localC_bdd _) ⟨wordBall R,wordBall_nonempty R,subset_rfl,rfl⟩
    · unfold localC
      apply le_csInf
      · exact ⟨_,wordBall R,wordBall_nonempty R,subset_rfl,rfl⟩
      · rintro _ ⟨F,hF,hsub,rfl⟩
        apply Real.sqrt_le_sqrt
        rw [localOverlap_eq_finite _ (wordBall_nonempty R),localOverlap_eq_finite _ hF]
        exact finiteOverlap_antitone hF hsub
  rw [h,localOverlap_wordBall]
  exact cBR_eq R

theorem localC_univ : localC (univ:Set FreeRankTwo)=0 := by
  apply le_antisymm
  · have hab : ∀R:ℕ,localC (univ:Set FreeRankTwo) ≤ cBR R := by
      intro R
      have hh := csInf_le (localC_bdd (univ:Set FreeRankTwo)) (show Real.sqrt (localOverlap (wordBall R)) ∈ 
        {a:ℝ | ∃ F:Finset FreeRankTwo,F.Nonempty ∧ (↑F:Set FreeRankTwo) ⊆ univ ∧ a=Real.sqrt (localOverlap F)} from
        ⟨wordBall R,wordBall_nonempty R,subset_univ _,rfl⟩)
      rw [localOverlap_wordBall] at hh
      exact hh
    exact ge_of_tendsto cBR_tendsto_zero (Eventually.of_forall hab)
  · unfold localC
    apply le_csInf
    · exact ⟨_,{1},Finset.singleton_nonempty _,subset_univ _,rfl⟩
    · rintro _ ⟨F,hF,hsub,rfl⟩
      exact Real.sqrt_nonneg _

/-- All exact numerical constants in V6 Theorem 1.3, on the actual real
matrix action of the explicit free subgroup and actual reduced-word balls. -/
theorem paper_R407_overlap :
    (∀F:Finset FreeRankTwo,F.Nonempty → 
       localOverlap F=finiteOverlap F ∧ localOverlap F=(finiteExpansion F)⁻¹) ∧
    (∀R:ℕ,localOverlap (wordBall R)=((3:ℝ)^R)⁻¹ ∧
      localC (wordBall R:Set FreeRankTwo)=(3:ℝ)^(-(R:ℝ)/2)) ∧
    localC (univ:Set FreeRankTwo)=0 :=
  ⟨fun F hF=>⟨localOverlap_eq_finite F hF,localOverlap_eq_inv_expansion F hF⟩,
    fun R=>⟨localOverlap_wordBall R,localC_wordBall R⟩,localC_univ⟩

end
end R407

end
