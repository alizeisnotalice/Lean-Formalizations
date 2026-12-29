module
public import R532.Gliding.ScaledAngular
public import R532.Gliding.StationaryMainTerm

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

def glideLocalCurvatureCoefficient (α:ℝ):ℝ:=α*(1-α)*(5/4:ℝ)^(α-2)
def glideLocalVariationConstant (α γ κ:ℝ):ℝ:=
  2*(3/4:ℝ)^(-α/2)*(1+glideVariationConstant (α/2) γ κ*Real.log (5/3))
def glideMediumBound (α a γ κ:ℝ):ℝ:=
  10*glideLocalVariationConstant α γ κ*α*Real.sqrt (2*a)/(2*Real.pi*Real.sqrt (glideLocalCurvatureCoefficient α))

theorem glideLocalCurvatureCoefficient_pos {α:ℝ}(hα:0<α)(hα₁:α<1):
    0<glideLocalCurvatureCoefficient α:=by unfold glideLocalCurvatureCoefficient;positivity

theorem glideLocalVariationConstant_nonneg (α γ κ:ℝ):
    0≤glideLocalVariationConstant α γ κ:=by
  unfold glideLocalVariationConstant
  exact mul_nonneg (by positivity) (by linarith [mul_nonneg (glideVariationConstant_nonneg (α/2) γ κ) (Real.log_nonneg (by norm_num : (1:ℝ)≤5/3))])

theorem glideMediumBound_nonneg {α a γ κ:ℝ}(hα:0<α)(ha:0<a):
    0≤glideMediumBound α a γ κ:=by
  unfold glideMediumBound
  exact div_nonneg (by positivity [glideLocalVariationConstant_nonneg α γ κ]) (by positivity)

theorem glideLocalVariation_eq {α γ κ M:ℝ}(hM:0<M):
    glideAngularVariation (glideVariationConstant (α/2) γ κ) ((3/4)*M) (α/2) ((3/4)*M) ((5/4)*M)=
      glideLocalVariationConstant α γ κ*M^(-α/2):=by
  unfold glideAngularVariation glideLocalVariationConstant
  rw [show (5/4)*M/((3/4)*M)=(5/3:ℝ) by field_simp,Real.mul_rpow (by norm_num) hM.le,
    show -(α/2)= -α/2 by ring]
  ring

theorem glideLocal_curvatureScale {α N t d:ℝ}(hα:0<α)(hα₁:α<1)(hN:0<N)(ht:0<t)(hd:0 < |d|):
    let M:=glideStationaryPoint α N t d
    glidePhysicalStep α N*(M^(-α/2)/Real.sqrt (t*glideLocalCurvatureCoefficient α*M^(α-2)))=
      α*Real.sqrt t/(|d| *Real.sqrt (glideLocalCurvatureCoefficient α)):=by
  let M:=glideStationaryPoint α N t d
  let K:=glideLocalCurvatureCoefficient α
  have hM:0<M:=glideStationaryPoint_pos hα hN ht hd
  have hK:0<K:=glideLocalCurvatureCoefficient_pos hα hα₁
  have hS:Real.sqrt (t*K*M^(α-2))=Real.sqrt t*Real.sqrt K*M^((α-2)/2):=by
    rw [Real.sqrt_mul (show 0≤t*K by positivity),Real.sqrt_mul ht.le,Real.sqrt_eq_rpow (M^(α-2)),← Real.rpow_mul hM.le]
    congr 2;ring
  have hP:M^(-α/2)/M^((α-2)/2)=M^(1-α):=by
    rw [← Real.rpow_sub hM];congr 1;ring
  change _*(M^(-α/2)/Real.sqrt (t*K*M^(α-2)))=_
  rw [hS,show M^(-α/2)/(Real.sqrt t*Real.sqrt K*M^((α-2)/2))=
    (M^(-α/2)/M^((α-2)/2))/(Real.sqrt t*Real.sqrt K) by ring,hP,← mul_div_assoc,glideStationaryPoint_constant hα hα₁ hN ht hd]
  change α*t/|d|/(Real.sqrt t*Real.sqrt K)=α*Real.sqrt t/(|d| *Real.sqrt K)
  have ht':0<Real.sqrt t:=by positivity
  have hK':0<Real.sqrt K:=by positivity
  field_simp [ht'.ne',hK'.ne',hd.ne']
  nlinarith [Real.sq_sqrt ht.le]

theorem glideLocal_medium_bound {α a γ κ U V N t d:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a)(hN:0<N)
    (ht:a≤t)(ht':t≤2*a)(hd:0 < |d|)
    (hW:∀x∈Icc ((3/4)*glideStationaryPoint α N t d) ((5/4)*glideStationaryPoint α N t d),
      actualLogWeight 0 γ κ N/actualLogWeight 0 γ κ x≤2):
    let M:=glideStationaryPoint α N t d
    ‖((glidePhysicalStep α N/(2*Real.pi):ℝ):ℂ)*
      glideAngularIntegral α t (-(glidePhysicalStep α N*|d|)) (α/2) γ κ U V N ((3/4)*M) ((5/4)*M)‖≤
      glideMediumBound α a γ κ/|d|:=by
  let M:=glideStationaryPoint α N t d
  let K:=glideLocalCurvatureCoefficient α
  let A:=glideLocalVariationConstant α γ κ
  have ht₀:0<t:=ha.trans_le ht
  have hM:0<M:=glideStationaryPoint_pos hα hN ht₀ hd
  have hK:0<K:=glideLocalCurvatureCoefficient_pos hα hα₁
  have hA:0≤A:=glideLocalVariationConstant_nonneg _ _ _
  have hlam:0<t*K*M^(α-2):=by positivity
  have H:=glideAngularIntegral_second (α:=α) (t:=t) (X:=-(glidePhysicalStep α N*|d|)) (U:=U) (V:=V)
    (s:=α/2) (γ:=γ) (κ:=κ) (N:=N) (D:=(3/4)*M) (a:=(3/4)*M) (b:=(5/4)*M)
    (by positivity) (by positivity) le_rfl (by linarith) hlam hW
    (fun r hr=>by simpa only [K,glideLocalCurvatureCoefficient,mul_assoc] using glideAngularCurvature_local hα hα₁ ht₀ hM hr)
  rw [← show glideVariationConstant (α/2) γ κ= |α/2|+|γ|+|κ|+2*glideCutoffConstant from rfl,glideLocalVariation_eq hM] at H
  have hScale:=glideLocal_curvatureScale hα hα₁ hN ht₀ hd
  change _*(M^(-α/2)/Real.sqrt (t*K*M^(α-2)))=_ at hScale
  change ‖((glidePhysicalStep α N/(2*Real.pi):ℝ):ℂ)*glideAngularIntegral α t (-(glidePhysicalStep α N*|d|)) (α/2) γ κ U V N ((3/4)*M) ((5/4)*M)‖≤_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold glidePhysicalStep;positivity)]
  calc
    _≤(glidePhysicalStep α N/(2*Real.pi))*((10/Real.sqrt (t*K*M^(α-2)))*(A*M^(-α/2))):=
      mul_le_mul_of_nonneg_left H (by unfold glidePhysicalStep;positivity)
    _=(10*A/(2*Real.pi))*(glidePhysicalStep α N*(M^(-α/2)/Real.sqrt (t*K*M^(α-2)))):=by ring
    _=(10*A/(2*Real.pi))*(α*Real.sqrt t/(|d| *Real.sqrt K)):=by rw [hScale]
    _≤(10*A/(2*Real.pi))*(α*Real.sqrt (2*a)/(|d| *Real.sqrt K)):=by
      gcongr
    _=_:=by unfold glideMediumBound K A;ring

end
end R532
