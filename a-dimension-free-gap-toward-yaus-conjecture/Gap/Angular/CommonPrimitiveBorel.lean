module

public import Gap.Angular.CommonScaleJetContinuity

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- Borel representative of the first spatial jet on the positive common
time strip. -/
theorem common_scale_gradient_borel (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s) :
    Measurable (fun z : ℝ × Amb n ↦ if z.1 ∈ Ioc 0 Q.U then gradS (Q.scale z.1) z.2 else 0) := by
  let S := (univ : Set (Amb n)) ×ˢ Ioc 0 Q.U
  let F (z : Amb n × ℝ) := gradS (Q.scale z.2) z.1
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioc
  have hF : ContinuousOn F S := by
    intro z hz
    let a := z.2/2
    have ha : 0 < a := half_pos hz.2.1
    have hal : a < z.2 := half_lt_self hz.2.1
    have hG : ContinuousOn F (univ ×ˢ Icc a Q.U) := continuous_snd.comp_continuousOn
      (common_moving_scale_jet_continuousOn Q hs ha (hal.le.trans hz.2.2))
    have hNear : (univ : Set (Amb n)) ×ˢ Icc a Q.U ∈ 𝓝[S] z := by
      have hlo : ∀ᶠ y : Amb n × ℝ in 𝓝[S] z, a < y.2 :=
        (continuous_snd.continuousAt.eventually (lt_mem_nhds hal)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hlo,self_mem_nhdsWithin] with y hy hym
      exact ⟨mem_univ _,hy.le,hym.2.2⟩
    exact (hG z ⟨mem_univ _,hal.le,hz.2.2⟩).mono_of_mem_nhdsWithin hNear
  have hM := hF.measurable_piecewise (g := fun _ ↦ (0:Amb n)) continuous_const.continuousOn hS
  have hJ := hM.comp (measurable_swap (α := ℝ) (β := Amb n))
  have he : S.piecewise F (fun _ ↦ (0:Amb n)) ∘ Prod.swap =
      fun z : ℝ × Amb n ↦ if z.1 ∈ Ioc 0 Q.U then gradS (Q.scale z.1) z.2 else 0 := by
    funext z
    change S.piecewise F (fun _ ↦ (0:Amb n)) (z.2,z.1) = _
    simp [S,F,Set.piecewise]
  rwa [← he]

/-- The primitive and its true time-integrated gradient have joint Borel
representatives on all positive times up to the common heat ceiling. -/
theorem common_primitive_borel (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s) :
    Measurable (fun z : ℝ × Amb n ↦ scalePrimitive Q.scale z.1 z.2/s) ∧
      Measurable (fun z : ℝ × Amb n ↦ if z.1 ≤ Q.U then s⁻¹ • scalePrimitiveGradient Q.scale z.1 z.2 else 0) := by
  let S := {z : (ℝ × Amb n) × ℝ | z.2 ∈ Ioo 0 z.1.1}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst.fst)
  let L (z : (ℝ × Amb n) × ℝ) := (z.2,z.1.2)
  have hL : Measurable L := measurable_snd.prodMk measurable_fst.snd
  let F (z : (ℝ × Amb n) × ℝ) := Q.scale z.2 z.1.2/z.2
  have hF : Measurable F := ((Q.scale_joint_measurable hs.le).comp hL).div measurable_snd
  have hfInt := ((hF.indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hV (z : ℝ × Amb n) : (∫ l,S.indicator F (z,l)) = scalePrimitive Q.scale z.1 z.2 := by
    unfold scalePrimitive
    rw [← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    refine ae_of_all _ (fun l ↦ ?_)
    change S.indicator F (z,l) = (Ioo 0 z.1).indicator (fun l ↦ Q.scale l z.2/l) l
    by_cases hl : l ∈ Ioo (0:ℝ) z.1
    · rw [indicator_of_mem (show (z,l) ∈ S from hl),indicator_of_mem hl]
    · rw [indicator_of_notMem (show (z,l) ∉ S from hl),indicator_of_notMem hl]
  refine ⟨?_,?_⟩
  · have he := funext hV
    change Measurable (fun z : ℝ × Amb n ↦ scalePrimitive Q.scale z.1 z.2 / s)
    exact (he ▸ hfInt).div_const _
  · let G (z : (ℝ × Amb n) × ℝ) := z.2⁻¹ • (if z.2 ∈ Ioc 0 Q.U then gradS (Q.scale z.2) z.1.2 else 0)
    have hG : Measurable G := measurable_snd.inv.smul ((common_scale_gradient_borel Q hs).comp hL)
    have hdInt := ((hG.indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    have hdV (z : ℝ × Amb n) (hz : z.1 ≤ Q.U) : (∫ l,S.indicator G (z,l)) = scalePrimitiveGradient Q.scale z.1 z.2 := by
      unfold scalePrimitiveGradient
      rw [← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      refine ae_of_all _ (fun l ↦ ?_)
      change S.indicator G (z,l) = (Ioo 0 z.1).indicator (fun l ↦ l⁻¹ • gradS (Q.scale l) z.2) l
      by_cases hl : l ∈ Ioo (0:ℝ) z.1
      · have hl' : l ∈ Ioc (0:ℝ) Q.U := ⟨hl.1,hl.2.le.trans hz⟩
        rw [indicator_of_mem (show (z,l) ∈ S from hl),indicator_of_mem hl]
        change l⁻¹ • (if l ∈ Ioc 0 Q.U then gradS (Q.scale l) z.2 else 0) = _
        rw [if_pos hl']
      · rw [indicator_of_notMem (show (z,l) ∉ S from hl),indicator_of_notMem hl]
    have hh : Measurable (fun z : ℝ × Amb n ↦ if z.1 ≤ Q.U then s⁻¹ • (∫ l,S.indicator G (z,l)) else 0) :=
      Measurable.ite (measurableSet_le measurable_fst measurable_const) ((measurable_const (a := s⁻¹)).smul hdInt) measurable_const
    have he : (fun z : ℝ × Amb n ↦ if z.1 ≤ Q.U then s⁻¹ • (∫ l,S.indicator G (z,l)) else 0) =
        (fun z ↦ if z.1 ≤ Q.U then s⁻¹ • scalePrimitiveGradient Q.scale z.1 z.2 else 0) := by
      funext z
      by_cases hz : z.1 ≤ Q.U <;> simp [hz,hdV]
    exact he ▸ hh
end YauGap.Geometry
