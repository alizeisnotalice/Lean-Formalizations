module
public import R532.Gliding.AngularVariation
public import R532.Gliding.FirstEndpointNorm

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

def glideStationaryPoint (α N t d:ℝ):ℝ:=N*(α*t/|d|)^(1/(1-α))

theorem glideStationaryPoint_pos {α N t d:ℝ}(hα:0<α)(hN:0<N)(ht:0<t)(hd:0 < |d|):
    0<glideStationaryPoint α N t d:=by unfold glideStationaryPoint;positivity

theorem glideStationaryPoint_equation {α N t d:ℝ}(hα:0<α)(hα₁:α<1)(hN:0<N)(ht:0<t)(hd:0 < |d|):
    α*t*(glideStationaryPoint α N t d)^(α-1)=glidePhysicalStep α N*|d|:=by
  have hp:0<α*t/|d|:=by positivity
  unfold glideStationaryPoint glidePhysicalStep
  rw [Real.mul_rpow hN.le (Real.rpow_nonneg hp.le _),← Real.rpow_mul hp.le]
  have he:1/(1-α)*(α-1)= -1:=by field_simp;ring
  rw [he,Real.rpow_neg_one]
  field_simp

theorem glideStationaryPoint_constant {α N t d:ℝ}(hα:0<α)(hα₁:α<1)(hN:0<N)(ht:0<t)(hd:0 < |d|):
    glidePhysicalStep α N*(glideStationaryPoint α N t d)^(1-α)=α*t/|d|:=by
  have hM:=glideStationaryPoint_pos hα hN ht hd
  have H:=glideStationaryPoint_equation hα hα₁ hN ht hd
  have he:(glideStationaryPoint α N t d)^(1-α)*(glideStationaryPoint α N t d)^(α-1)=1:=by rw [← Real.rpow_add hM,show 1-α+(α-1)=0 by ring,Real.rpow_zero]
  apply (eq_div_iff hd.ne').mpr
  calc
    _=glidePhysicalStep α N*|d| *(glideStationaryPoint α N t d)^(1-α):=by ring
    _=α*t:=by rw [← H,mul_assoc,mul_comm ((glideStationaryPoint α N t d)^(α-1)),he,mul_one]

def glideStationaryGap (α:ℝ):ℝ:=
  min 1 (min ((3/4:ℝ)^(α-1)-1) (1-(5/4:ℝ)^(α-1)))

theorem glideStationaryGap_pos {α:ℝ}(hα₁:α<1):0<glideStationaryGap α:=by
  unfold glideStationaryGap
  refine lt_min zero_lt_one (lt_min ?_ ?_)
  · exact sub_pos.mpr (Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by norm_num) (by norm_num) (by linarith))
  · exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

theorem glideAngularSlope_plus_lower {α t M r:ℝ}(hα:0<α)(ht:0<t)(hM:0<M)(hr:0<r):
    t*α*M^(α-1)≤ |glideAngularSlope α t (t*α*M^(α-1)) r|:=by
  unfold glideAngularSlope
  rw [abs_of_nonneg (by positivity)]
  exact le_add_of_nonneg_left (by positivity)

theorem glideAngularSlope_minus_left {α t M r:ℝ}(hα:0<α)(hα₁:α<1)(ht:0<t)(hM:0<M)(hr:0<r)(hrM:r≤(3/4)*M):
    glideStationaryGap α*(t*α*M^(α-1))≤ |glideAngularSlope α t (-(t*α*M^(α-1))) r|:=by
  have hC:0<t*α*M^(α-1):=by positivity
  have hP:=Real.rpow_le_rpow_of_nonpos hr hrM (by linarith : α-1≤0)
  rw [Real.mul_rpow (by norm_num) hM.le] at hP
  have H:=mul_le_mul_of_nonneg_left hP (mul_nonneg ht.le hα.le)
  have hgap:glideStationaryGap α≤(3/4:ℝ)^(α-1)-1:=(min_le_right _ _).trans (min_le_left _ _)
  have H':=mul_le_mul_of_nonneg_right hgap hC.le
  unfold glideAngularSlope
  exact H'.trans ((by nlinarith only [H] : ((3/4:ℝ)^(α-1)-1)*(t*α*M^(α-1))≤t*α*r^(α-1)+ -(t*α*M^(α-1))).trans (le_abs_self _))

theorem glideAngularSlope_minus_right {α t M r:ℝ}(hα:0<α)(hα₁:α<1)(ht:0<t)(hM:0<M)(hrM:(5/4)*M≤r):
    glideStationaryGap α*(t*α*M^(α-1))≤ |glideAngularSlope α t (-(t*α*M^(α-1))) r|:=by
  have hC:0<t*α*M^(α-1):=by positivity
  have hP:=Real.rpow_le_rpow_of_nonpos (show 0<(5/4)*M by positivity) hrM (by linarith : α-1≤0)
  rw [Real.mul_rpow (by norm_num) hM.le] at hP
  have H:=mul_le_mul_of_nonneg_left hP (mul_nonneg ht.le hα.le)
  have hgap:glideStationaryGap α≤1-(5/4:ℝ)^(α-1):=(min_le_right _ _).trans (min_le_right _ _)
  have H':=mul_le_mul_of_nonneg_right hgap hC.le
  unfold glideAngularSlope
  exact H'.trans ((by nlinarith only [H] : (1-(5/4:ℝ)^(α-1))*(t*α*M^(α-1))≤ -(t*α*r^(α-1)+ -(t*α*M^(α-1)))).trans (neg_le_abs _))

theorem glideAngularCurvature_local {α t M r:ℝ}(hα:0<α)(hα₁:α<1)(ht:0<t)(hM:0<M)
    (hrM:r∈Icc ((3/4)*M) ((5/4)*M)):
    glideAngularCurvature α t r≤ -(t*α*(1-α)*(5/4:ℝ)^(α-2)*M^(α-2)):=by
  have hP:=Real.rpow_le_rpow_of_nonpos (show 0<r from (show 0<(3/4)*M by positivity).trans_le hrM.1) hrM.2 (by linarith : α-2≤0)
  rw [Real.mul_rpow (by norm_num) hM.le] at hP
  have H:=mul_le_mul_of_nonneg_left hP (show 0≤t*α*(1-α) by positivity)
  unfold glideAngularCurvature
  nlinarith only [H]

theorem glideStationaryPoint_bounds {α a c:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a)(hc:0<c)(hc₁:c≤1)
    (D:ℝ)(hD:0<D)(D':ℝ)(hD':0<D'):
    ∀ᶠ N:ℝ in atTop,∀t d:ℝ,a≤t→t≤2*a→D≤ |d|→|d|≤D'*((glideRecurrenceM c N:ℝ)+1)→
      N^(3/4:ℝ)≤glideStationaryPoint α N t d ∧ glideStationaryPoint α N t d≤N^(3/2:ℝ):=by
  let r:ℝ:=1/(1-α)
  let A:ℝ:=(α*a/(2*D'))^r
  let B:ℝ:=(α*(2*a)/D)^r
  have hr:0<r:=by unfold r;positivity
  have hA:0<A:=by unfold A;positivity
  have hB:0<B:=by unfold B;positivity
  have hRatio:= (isLittleO_log_rpow_rpow_atTop r (s:=1/4) (by norm_num)).bound hA
  filter_upwards [hRatio,glideRecurrenceM_upper hc hc₁,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop (show 0<(1/2:ℝ) by norm_num)).eventually_ge_atTop B,eventually_gt_atTop (0:ℝ)] with N hRat hM hLog hUpper hN
  intro t d ht ht' hd hd'
  have hdp:0 < |d|:=hD.trans_le hd
  have htp:0<t:=ha.trans_le ht
  have hlog:0<Real.log N:=zero_lt_one.trans_le hLog
  have hRat':Real.log N^r≤A*N^(1/4:ℝ):=by simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hlog.le _),Real.norm_of_nonneg (Real.rpow_nonneg hN.le _)] using hRat
  have hL:α*a/(2*D'*Real.log N)≤α*t/|d|:=by
    apply div_le_div₀ (by positivity) _ hdp _
    · gcongr
    · nlinarith [mul_le_mul_of_nonneg_left (show (glideRecurrenceM c N:ℝ)+1≤2*Real.log N by linarith) hD'.le]
  have hU':α*t/|d|≤α*(2*a)/D:=div_le_div₀ (by positivity) (by gcongr) hD hd
  have hLpow:((α*a/(2*D'*Real.log N))^r)≤(α*t/|d|)^r:=Real.rpow_le_rpow (by positivity) hL hr.le
  have hUpow:((α*t/|d|)^r)≤B:=Real.rpow_le_rpow (by positivity) hU' hr.le
  have he:(α*a/(2*D'*Real.log N))^r=A/(Real.log N)^r:=by
    rw [show α*a/(2*D'*Real.log N)=α*a/(2*D')/Real.log N by ring,Real.div_rpow (by positivity) hlog.le]
  rw [he] at hLpow
  unfold glideStationaryPoint
  change _≤N*(α*t/|d|)^r ∧ N*(α*t/|d|)^r≤_
  constructor
  · calc
      _≤N*(A/(Real.log N)^r):=by
        rw [← mul_div_assoc]
        apply (le_div_iff₀ (Real.rpow_pos_of_pos hlog _)).mpr
        have H:=mul_le_mul_of_nonneg_left hRat' (Real.rpow_nonneg hN.le (3/4))
        rw [show N^(3/4:ℝ)*(A*N^(1/4:ℝ))=N^(3/4:ℝ)*N^(1/4:ℝ)*A by ring,← Real.rpow_add hN,show (3/4:ℝ)+1/4=1 by norm_num,Real.rpow_one] at H
        exact H
      _≤_:=mul_le_mul_of_nonneg_left hLpow hN.le
  · calc
      _≤N*B:=mul_le_mul_of_nonneg_left hUpow hN.le
      _≤N*N^(1/2:ℝ):=mul_le_mul_of_nonneg_left hUpper hN.le
      _=_:=by
        conv_lhs => lhs;rw [← Real.rpow_one N]
        rw [← Real.rpow_add hN];norm_num

end
end R532
