module
public import R532.ActualOscillationIBPBoundary

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualFullFracPhase (α δ y:ℝ):ℝ:=y^α+δ*α*y
def actualFullFracSlope (α δ y:ℝ):ℝ:=α*y^(α-1)+δ*α
def actualFullFracCurvature (α y:ℝ):ℝ:=α*(α-1)*y^(α-2)

theorem actualFullFracPhase_continuous {α:ℝ}(hα:0<α)(δ:ℝ):
    Continuous (actualFullFracPhase α δ):=by
  unfold actualFullFracPhase
  exact (Real.continuous_rpow_const hα.le).add (continuous_const.mul continuous_id)

theorem actualFullFracPhase_hasDeriv (α δ:ℝ){y:ℝ}(hy:0<y):
    HasDerivAt (actualFullFracPhase α δ) (actualFullFracSlope α δ y) y:=by
  rw [show actualFullFracPhase α δ = (fun y:ℝ=>y^α)+(fun y:ℝ=>δ*α*y) from rfl]
  simpa [actualFullFracSlope] using (Real.hasDerivAt_rpow_const (p:=α) (Or.inl hy.ne')).add
    ((hasDerivAt_id y).const_mul (δ*α))

theorem actualFullFracSlope_hasDeriv (α δ:ℝ){y:ℝ}(hy:0<y):
    HasDerivAt (actualFullFracSlope α δ) (actualFullFracCurvature α y) y:=by
  unfold actualFullFracSlope actualFullFracCurvature
  have H:=((Real.hasDerivAt_rpow_const (p:=α-1) (Or.inl hy.ne')).const_mul α).add_const (δ*α)
  convert H using 1
  rw [show α-1-1=α-2 by ring,mul_assoc]

theorem actualFullFracSlope_continuousOn (α δ:ℝ){R S:ℝ}(hR:0<R):
    ContinuousOn (actualFullFracSlope α δ) (Icc R S):=
  (continuousOn_const.mul (actualRpow_continuousOn_positive hR _)).add continuousOn_const

theorem actualFullFracCurvature_continuousOn (α:ℝ){R S:ℝ}(hR:0<R):
    ContinuousOn (actualFullFracCurvature α) (Icc R S):=
  continuousOn_const.mul (actualRpow_continuousOn_positive hR _)

theorem actualFullFracCurvature_nonpos {α y:ℝ}(hα:0<α)(hα1:α<1)(hy:0<y):
    actualFullFracCurvature α y≤0:=
  mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hα.le (sub_nonpos.mpr hα1.le))
    (Real.rpow_nonneg hy.le _)

theorem actualFullFracCurvature_abs {α y:ℝ}(hα:0<α)(hα1:α<1)(hy:0<y):
    |actualFullFracCurvature α y|=α*(1-α)*y^(α-2):=by
  rw [abs_of_nonpos (actualFullFracCurvature_nonpos hα hα1 hy),actualFullFracCurvature]
  ring

def actualFullFracLow (α:ℝ):ℝ:=α*(1-(3/4:ℝ)^(1-α))
def actualFullFracHigh (α:ℝ):ℝ:=α*(1-(5/4:ℝ)^(α-1))

theorem actualFullFracLow_pos {α:ℝ}(hα:0<α)(hα1:α<1):0<actualFullFracLow α:=by
  unfold actualFullFracLow
  have H:(3/4:ℝ)^(1-α)<1:=Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hα1)
  positivity

theorem actualFullFracHigh_pos {α:ℝ}(hα:0<α)(hα1:α<1):0<actualFullFracHigh α:=by
  unfold actualFullFracHigh
  have H:(5/4:ℝ)^(α-1)<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hα1)
  positivity

theorem actualFullFracLow_le_alpha {α:ℝ}(hα:0<α):actualFullFracLow α≤α:=by
  unfold actualFullFracLow
  nlinarith [mul_nonneg hα.le (Real.rpow_nonneg (by norm_num : (0:ℝ)≤3/4) (1-α))]

theorem actualFullFracHigh_le_alpha {α:ℝ}(hα:0<α):actualFullFracHigh α≤α:=by
  unfold actualFullFracHigh
  nlinarith [mul_nonneg hα.le (Real.rpow_nonneg (by norm_num : (0:ℝ)≤5/4) (α-1))]

theorem actualFullFracSlope_low {α y δ:ℝ}(hα:0<α)(hα1:α<1)(hy:0<y)(hy1:y≤3/4)
    (hδ:δ=1∨δ= -1):
    actualFullFracLow α*y^(α-1)≤actualFullFracSlope α δ y:=by
  have hP:(3/4:ℝ)^(1-α)≥y^(1-α):=Real.rpow_le_rpow hy.le hy1 (sub_nonneg.mpr hα1.le)
  have hQ:y^(α-1)*y^(1-α)=1:=by rw [←Real.rpow_add hy,show α-1+(1-α)=0 by ring,Real.rpow_zero]
  have hL:0<y^(α-1):=Real.rpow_pos_of_pos hy _
  unfold actualFullFracLow actualFullFracSlope
  have H:=mul_le_mul_of_nonneg_left (sub_le_sub_left hP 1) (mul_nonneg hα.le hL.le)
  rcases hδ with rfl|rfl <;> nlinarith only [H,hQ,hα.le,mul_nonneg hα.le hL.le,
    congrArg (α*·) hQ]

theorem actualFullFracSlope_high {α y δ:ℝ}(hα:0<α)(hα1:α<1)(hy:5/4≤y)
    (hδ:δ=1∨δ= -1):
    actualFullFracHigh α≤|actualFullFracSlope α δ y|:=by
  have hy0:0<y:= (show (0:ℝ)<5/4 by norm_num).trans_le hy
  have hP:y^(α-1)≤(5/4:ℝ)^(α-1):=Real.rpow_le_rpow_of_nonpos (by norm_num) hy (sub_nonpos.mpr hα1.le)
  have hQ:=mul_le_mul_of_nonneg_left hP hα.le
  rcases hδ with rfl|rfl
  · exact (actualFullFracHigh_le_alpha hα).trans ((by
      unfold actualFullFracSlope;nlinarith [mul_nonneg hα.le (Real.rpow_nonneg hy0.le (α-1))] :
      α≤actualFullFracSlope α 1 y).trans (le_abs_self _))
  · refine le_trans ?_ (neg_le_abs _)
    unfold actualFullFracHigh actualFullFracSlope
    nlinarith only [hQ]

theorem actualFullFracSlope_plus {α y:ℝ}(hα:0<α)(hy:0<y):
    α≤|actualFullFracSlope α 1 y|:=by
  apply le_trans _ (le_abs_self _)
  unfold actualFullFracSlope
  nlinarith [mul_nonneg hα.le (Real.rpow_nonneg hy.le (α-1))]

end
end R532
