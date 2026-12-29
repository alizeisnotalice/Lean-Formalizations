module
public import R532.Gliding.ShortTimeInfinityRate

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorWeight (s γ x:ℝ):ℝ:=(actualJapanese x)^(-s)*(actualLogLevel 1 x)^(-γ)

theorem shortInteriorWeight_pos (s γ x:ℝ):0<shortInteriorWeight s γ x:=by
  unfold shortInteriorWeight
  positivity [actualJapanese_ge_one x,actualLogLevel_pos 1 x]

theorem shortInteriorWeight_symbol (s γ η:ℝ):
    glidePaperSymbol (-s) (-γ) 0 0 η=(shortInteriorWeight s γ (2*Real.pi*η):ℝ):=by
  simp [glidePaperSymbol,actualLogWeight,shortInteriorWeight]

theorem shortInteriorJapanese_bounds {A x:ℝ}(hA:1≤A)(hx:A/4≤|x|∧|x|≤2*A):
    A/4≤actualJapanese x ∧ actualJapanese x≤4*A:=by
  refine ⟨hx.1.trans (actualJapanese_abs_le x),?_⟩
  unfold actualJapanese
  apply (Real.sqrt_le_iff).2
  refine ⟨by linarith,?_⟩
  have hSq: x^2≤(2*A)^2:=by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg x) hx.2 2
  nlinarith [sq_nonneg (A-1)]

theorem shortInteriorLog_bounds {A x:ℝ}(hA:1≤A)(hx:A/4≤|x|∧|x|≤2*A):
    actualLogLevel 1 A/4≤actualLogLevel 1 x ∧ actualLogLevel 1 x≤4*actualLogLevel 1 A:=by
  have hJ:=shortInteriorJapanese_bounds hA hx
  have hAA:=shortInteriorJapanese_bounds hA (x:=A) (by rw [abs_of_nonneg (by linarith)];constructor <;> linarith)
  have hAupper:=glideJapanese_upper hA
  have hlow:Real.exp 1+actualJapanese A≤8*(Real.exp 1+actualJapanese x):=by linarith [Real.exp_pos 1,hJ.1]
  have hupp:Real.exp 1+actualJapanese x≤4*(Real.exp 1+actualJapanese A):=by linarith [Real.exp_pos 1,hJ.2,(le_abs_self A).trans (actualJapanese_abs_le A)]
  have hLx:=actualLogLevel_ge_one 1 x
  have hLA:=actualLogLevel_ge_one 1 A
  have H1:=Real.log_le_log (show 0<Real.exp 1+actualJapanese A by positivity [actualJapanese_ge_one A]) hlow
  have H2:=Real.log_le_log (show 0<Real.exp 1+actualJapanese x by positivity [actualJapanese_ge_one x]) hupp
  rw [Real.log_mul (by norm_num) (by positivity [actualJapanese_ge_one x])] at H1
  rw [Real.log_mul (by norm_num) (by positivity [actualJapanese_ge_one A])] at H2
  change actualLogLevel 1 A≤Real.log 8+actualLogLevel 1 x at H1
  change actualLogLevel 1 x≤Real.log 4+actualLogLevel 1 A at H2
  have hLog8:Real.log 8≤3:=by
    rw [show (8:ℝ)=(2:ℝ)^3 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
  have hLog4:Real.log 4≤2:=by
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
  constructor <;> linarith

theorem shortInterior_rpow_compare {u v:ℝ}(hv:0<v)(h: v/4≤u∧u≤4*v)(r:ℝ):
    4^(-|r|)*v^r≤u^r ∧ u^r≤4^|r| *v^r:=by
  have hu:0<u:=by linarith [h.1]
  by_cases hr:0≤r
  · rw [abs_of_nonneg hr]
    constructor
    · have H:(v/4)^r=4^(-r)*v^r:=by
        rw [Real.div_rpow hv.le (by norm_num),Real.rpow_neg (by norm_num:0≤(4:ℝ)),div_eq_mul_inv,mul_comm]
      rw [←H]
      exact Real.rpow_le_rpow (by positivity) h.1 hr
    · rw [←Real.mul_rpow (by norm_num:0≤(4:ℝ)) hv.le]
      exact Real.rpow_le_rpow hu.le h.2 hr
  · have hr':r≤0:=le_of_not_ge hr
    rw [abs_of_nonpos hr',neg_neg,←Real.mul_rpow (by norm_num:0≤(4:ℝ)) hv.le]
    constructor
    · exact Real.rpow_le_rpow_of_nonpos hu h.2 hr'
    · have H: (v/4)^r=4^(-r)*v^r:=by
        rw [Real.div_rpow hv.le (by norm_num),Real.rpow_neg (by norm_num:0≤(4:ℝ)),div_eq_mul_inv,mul_comm]
      rw [←H]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) h.1 hr'

theorem shortInteriorWeight_compare {A x:ℝ}(hA:1≤A)(hx:A/4≤|x|∧|x|≤2*A)(s γ:ℝ):
    (4^(-|s|)*4^(-|γ|))*(A^(-s)*(actualLogLevel 1 A)^(-γ))≤shortInteriorWeight s γ x ∧
      shortInteriorWeight s γ x≤(4^|s| *4^|γ|)*(A^(-s)*(actualLogLevel 1 A)^(-γ)):=by
  have H:=shortInterior_rpow_compare (by linarith:0<A) (shortInteriorJapanese_bounds hA hx) (-s)
  have J:=shortInterior_rpow_compare (actualLogLevel_pos 1 A) (shortInteriorLog_bounds hA hx) (-γ)
  simp only [abs_neg] at H J
  have hA0:0≤A:=by linarith
  unfold shortInteriorWeight
  constructor
  · calc
      _=(4^(-|s|)*A^(-s))*(4^(-|γ|)*(actualLogLevel 1 A)^(-γ)):=by ring
      _≤_:=mul_le_mul H.1 J.1 (by positivity [actualLogLevel_pos 1 A]) (by positivity [actualJapanese_ge_one x])
  · calc
      _≤(4^|s| *A^(-s))*(4^|γ| *(actualLogLevel 1 A)^(-γ)):=mul_le_mul H.2 J.2 (by positivity [actualLogLevel_pos 1 x]) (by positivity)
      _=_:=by ring

end
end R532
