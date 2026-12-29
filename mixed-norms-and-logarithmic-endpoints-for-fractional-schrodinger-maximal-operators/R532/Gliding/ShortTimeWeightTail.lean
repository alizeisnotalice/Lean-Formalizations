module
public import R532.Gliding.ShortTimeLogTail

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval
noncomputable section

def shortInverseWeight (γ x:ℝ):ℝ:=(actualJapanese x)⁻¹*(actualLogLevel 1 x)^(-γ)

theorem shortInverseWeight_pos (γ x:ℝ):0<shortInverseWeight γ x:=by
  unfold shortInverseWeight
  positivity [actualJapanese_ge_one x,actualLogLevel_pos 1 x]

theorem shortInverseWeight_even (γ x:ℝ):shortInverseWeight γ (-x)=shortInverseWeight γ x:=by
  unfold shortInverseWeight
  have H:actualJapanese (-x)=actualJapanese x:=by unfold actualJapanese;rw [neg_sq]
  have H':actualLogLevel 1 (-x)=actualLogLevel 1 x:=by change actualLogStep (actualJapanese (-x))=actualLogStep (actualJapanese x);rw [H]
  rw [H,H']

theorem shortInverseWeight_continuous (γ:ℝ):Continuous (shortInverseWeight γ):=by
  unfold shortInverseWeight
  exact (actualJapanese_smooth.continuous.inv₀ (fun x=>(zero_lt_one.trans_le (actualJapanese_ge_one x)).ne')).mul
    ((actualLogLevel_smooth 1).continuous.rpow_const (fun x=>Or.inl (actualLogLevel_pos 1 x).ne'))

theorem shortInverseWeight_compare {γ:ℝ}(hγ:0≤γ):
    ∃c>0,∀x≥Real.exp 1,c*shortLogDensity γ x≤shortInverseWeight γ x ∧ shortInverseWeight γ x≤shortLogDensity γ x:=by
  let C:=1+Real.log (Real.exp 1+2)
  have hC:1≤C:=by unfold C;have H:0≤Real.log (Real.exp 1+2):=Real.log_nonneg (by linarith [Real.exp_pos 1]);linarith
  refine ⟨(1/2)*C^(-γ),by positivity,?_⟩
  intro x hx
  have hx₁:1<x:= (Real.one_lt_exp_iff.mpr (by norm_num:0<(1:ℝ))).trans_le hx
  have hx₀:0<x:=zero_lt_one.trans hx₁
  obtain ⟨hL,hU⟩:=glideLogLevel_one_bounds hx₁.le
  have hLog:1≤Real.log x:=by rw [← Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hx
  have hL':actualLogLevel 1 x≤C*Real.log x:=by
    have Hp:0≤Real.log (Real.exp 1+2):=Real.log_nonneg (by linarith [Real.exp_pos 1])
    unfold C; nlinarith only [hU,mul_le_mul_of_nonneg_left hLog Hp]
  have hJ: x≤actualJapanese x:=(le_abs_self x).trans (actualJapanese_abs_le x)
  have hJ':actualJapanese x≤2*x:=glideJapanese_upper hx₁.le
  have hP:0<actualJapanese x:=zero_lt_one.trans_le (actualJapanese_ge_one x)
  have hLo:0<Real.log x:=zero_lt_one.trans_le hLog
  have hL₀:0<actualLogLevel 1 x:=actualLogLevel_pos 1 x
  unfold shortInverseWeight shortLogDensity
  constructor
  · calc
      _=(2*x)⁻¹*((C*Real.log x)^(-γ)):=by rw [Real.mul_rpow (zero_le_one.trans hC) hLo.le,mul_inv_rev];norm_num;ring
      _≤_:=mul_le_mul (inv_le_inv₀ (by positivity) hP |>.mpr hJ') (Real.rpow_le_rpow_of_nonpos hL₀ hL' (by linarith)) (by positivity) (by positivity)
  · exact mul_le_mul ((inv_le_inv₀ hP hx₀).mpr hJ) (Real.rpow_le_rpow_of_nonpos hLo hL (by linarith)) (by positivity) (by positivity)

theorem shortInverseWeight_tail {γ:ℝ}(hγ:1<γ):
    ∃c>0,∀A≥Real.exp 1,IntegrableOn (shortInverseWeight γ) (Ioi A) ∧
      c*((Real.log A)^(1-γ)/(γ-1))≤(∫x in Ioi A,shortInverseWeight γ x) ∧
      (∫x in Ioi A,shortInverseWeight γ x)≤(Real.log A)^(1-γ)/(γ-1):=by
  obtain ⟨c,hc,hComp⟩:=shortInverseWeight_compare (γ:=γ) (by linarith)
  refine ⟨c,hc,?_⟩
  intro A hA
  have hA₁:1<A:=(Real.one_lt_exp_iff.mpr (by norm_num:0<(1:ℝ))).trans_le hA
  obtain ⟨hInt,hEq⟩:=shortLogDensity_tail hγ hA₁
  have hMeas:AEStronglyMeasurable (shortInverseWeight γ) (volume.restrict (Ioi A)):=(shortInverseWeight_continuous γ).aestronglyMeasurable
  have hI:IntegrableOn (shortInverseWeight γ) (Ioi A):=hInt.mono' hMeas (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (shortInverseWeight_pos γ x).le]
    exact (hComp x (hA.trans hx.le)).2)
  refine ⟨hI,?_,?_⟩
  · rw [←hEq,←integral_const_mul]
    apply integral_mono_ae (hInt.const_mul c) hI
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    exact (hComp x (hA.trans hx.le)).1
  · rw [←hEq]
    apply integral_mono_ae hI hInt
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    exact (hComp x (hA.trans hx.le)).2

end
end R532
