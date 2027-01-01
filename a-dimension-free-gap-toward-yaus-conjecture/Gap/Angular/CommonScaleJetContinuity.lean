module

public import Gap.Moving.ActualScaleSmoothApprox
public import Gap.Moving.JointTimeIntegral
public import Gap.Endpoint.CommonLogDisplacement
public import Gap.Moving.ActualPrimitiveGradient

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Joint continuity of the true common positive-time scalar and tangential
jets on compact time strips. -/
theorem common_moving_scale_jet_continuousOn {hn : 0 < n} {p : RoundDensityBounds ρ}
    {h : SmoothPair ρ A} {s : ℝ} {ι : Type*} (Q : CommonPhysicalSources hn p h s ι)
    (hs : 0 < s) {a : ℝ} (ha : 0 < a) (haU : a ≤ Q.U) :
    ContinuousOn (fun z : Amb n × ℝ ↦ (Q.scale z.2 z.1,gradS (Q.scale z.2) z.1))
      (univ ×ˢ Icc a Q.U) := by
  let U := Q.U
  let H := Q.raw
  let G l x := activeSaturation s H l x/l^97
  let β := ∫ l in Ioi U, scaleCeiling s l/l^97
  let α (l : ℝ) := 96*l^96
  let v := Q.scale
  let S := (univ : Set (Amb n)) ×ˢ Icc a U
  have hJ := Q.cutoff_jets hs ha
  have hV : ContinuousOn (fun z : Amb n × ℝ ↦ ∫ l in z.2..U, G l z.1) S :=
    continuousOn_joint_time_integral haU hJ.2.1
  let D := (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv
  have hGrad : ContinuousOn (fun z : Amb n × ℝ ↦ gradS (G z.2) z.1) S :=
    (contDiff_roundProj.continuous.comp_continuousOn continuousOn_fst).clm_apply
      (D.continuous.comp_continuousOn hJ.2.2.1)
  have hG : ContinuousOn (fun z : Amb n × ℝ ↦ ∫ l in z.2..U, gradS (G l) z.1) S :=
    continuousOn_joint_time_integral haU hGrad
  have hA : Continuous (fun z : Amb n × ℝ ↦ α z.2) := (continuous_snd.pow _).const_mul _
  have h₀ : ContinuousOn (fun z : Amb n × ℝ ↦ v z.2 z.1) S := by
    apply (hA.continuousOn.mul (hV.add continuousOn_const)).congr
    intro z hz
    have h := Q.scale_formula hs (ha.trans_le hz.2.1) hz.2.2
    exact congrFun h z.1
  have h₁ : ContinuousOn (fun z : Amb n × ℝ ↦ gradS (v z.2) z.1) S := by
    apply (hA.continuousOn.smul hG).congr
    intro z hz
    have hsub : (univ : Set (Amb n)) ×ˢ Icc z.2 U ⊆ S :=
      prod_mono subset_rfl (Icc_subset_Icc_left hz.2.1)
    have h := Q.scale_formula hs (ha.trans_le hz.2.1) hz.2.2
    change gradS (v z.2) z.1 = (α z.2) • (∫ l in z.2..U, gradS (G l) z.1)
    rw [show v z.2 = (fun y ↦ α z.2*((∫ l in z.2..U, G l y)+β)) from h]
    exact (round_time_integral_affine hz.2.2 (fun l hl ↦ hJ.1 l ⟨hz.2.1.trans hl.1,hl.2⟩)
      (hJ.2.1.mono hsub) (hJ.2.2.1.mono hsub) (hJ.2.2.2.mono hsub)
      (α z.2) β z.1).1
  exact h₀.prodMk h₁

end YauGap.Geometry
