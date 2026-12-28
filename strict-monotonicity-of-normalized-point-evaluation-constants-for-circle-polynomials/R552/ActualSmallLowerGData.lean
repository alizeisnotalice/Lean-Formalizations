module
public import R552.ActualSmallComparisonLowerFunctions
public import R552.ActualSmallMiddleD3Budget
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators

theorem smallMiddleLowerG_diff (n:ℕ) (x:ℝ) : DifferentiableAt ℝ (smallMiddleLowerG n) x := by
  by_cases he:n=2
  · have hF : smallMiddleLowerG n=fun x=>Real.sinh (Real.pi*x/2)/(Real.cosh (Real.pi*x/2)+Real.sqrt 2/2) := by funext x; simp [smallMiddleLowerG,he]
    rw [hF]
    exact (smallMiddleD3_fraction_deriv (show 0≤Real.sqrt 2/2 by positivity) (Real.pi*x/2)).differentiableAt.comp x
      (((hasDerivAt_id x).const_mul Real.pi).div_const 2).differentiableAt
  · have hF:smallMiddleLowerG n=fun x=>smallTanh (Real.pi*x/(n+2:ℝ)) := by funext x; simp [smallMiddleLowerG,he]
    rw [hF]
    exact (smallTanh_deriv _).differentiableAt.comp x (((hasDerivAt_id x).const_mul Real.pi).div_const (n+2:ℝ)).differentiableAt

theorem smallMiddleLowerG_mono (n:ℕ) : Monotone (smallMiddleLowerG n) := by
  intro x y hxy
  unfold smallMiddleLowerG
  by_cases he:n=2
  · simp only [if_pos he]
    exact smallMiddleD3_fraction_mono (show 0≤Real.sqrt 2/2 by positivity) (by gcongr)
  · simp only [if_neg he]
    exact smallTanh_mono (by gcongr)

theorem smallMiddleLowerG_zero (n:ℕ) : smallMiddleLowerG n 0=0 := by
  unfold smallMiddleLowerG
  split <;> simp [smallTanh_zero]

theorem smallFraction_atTop {c:ℝ} (hc:0≤c) :
    Tendsto (fun y=>Real.sinh y/(Real.cosh y+c)) atTop (𝓝 1) := by
  have hE : Tendsto (fun y:ℝ=>Real.exp (-y)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have H := ((tendsto_const_nhds (x:=(1:ℝ))).sub (hE.pow 2)).div
    (((tendsto_const_nhds (x:=(1:ℝ))).add (hE.pow 2)).add (hE.const_mul (2*c))) (by norm_num)
  have H' : Tendsto (fun y:ℝ=>(1-Real.exp (-y)^2)/(1+Real.exp (-y)^2+2*c*Real.exp (-y))) atTop (𝓝 1) := by
    convert H using 1 <;> simp [Pi.div_apply]
  apply H'.congr'
  filter_upwards with y
  rw [Real.sinh_eq,Real.cosh_eq]
  have he : Real.exp y*Real.exp (-y)=1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hd : 0<1+Real.exp (-y)^2+2*c*Real.exp (-y) := by positivity
  have hd' : 0<(Real.exp y+Real.exp (-y))/2+c := by positivity
  field_simp [hd.ne',hd'.ne']
  nlinarith [congrArg (fun x:ℝ=>x*Real.exp (-y)) he]

theorem smallMiddleLowerG_atTop (n:ℕ) : Tendsto (smallMiddleLowerG n) atTop (𝓝 1) := by
  by_cases he:n=2
  · have hF:smallMiddleLowerG n=fun x=>Real.sinh (Real.pi*x/2)/(Real.cosh (Real.pi*x/2)+Real.sqrt 2/2) := by funext x; simp [smallMiddleLowerG,he]
    rw [hF]
    have H := (smallFraction_atTop (show 0≤Real.sqrt 2/2 by positivity)).comp (tendsto_id.const_mul_atTop (by positivity : 0<Real.pi/2))
    apply H.congr'
    filter_upwards with x
    simp only [Function.comp_apply,id_eq]
    rw [show Real.pi/2*x=Real.pi*x/2 by ring]
  · have hF:smallMiddleLowerG n=fun x=>smallTanh (Real.pi*x/(n+2:ℝ)) := by funext x; simp [smallMiddleLowerG,he]
    rw [hF]
    have H := (smallFraction_atTop (c:=0) (by norm_num)).comp (tendsto_id.const_mul_atTop (by positivity : 0<Real.pi/(n+2:ℝ)))
    apply H.congr'
    filter_upwards with x
    simp only [Function.comp_apply,id_eq,add_zero,smallTanh]
    rw [show Real.pi/(n+2:ℝ)*x=Real.pi*x/(n+2:ℝ) by ring]

end R552
