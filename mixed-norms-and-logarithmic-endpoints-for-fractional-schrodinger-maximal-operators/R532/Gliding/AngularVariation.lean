module
public import R532.Gliding.AngularAmplitudeMin

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

def glideAngularWeighted (s γ κ U V N x:ℝ):ℂ:=
  (actualLogWeight 0 γ κ N*glideAngularAmplitude s γ κ U V x:ℝ)

theorem glideAngularWeighted_smooth(s γ κ U V N:ℝ):ContDiff ℝ (⊤:ℕ∞) (glideAngularWeighted s γ κ U V N):=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (glideAngularAmplitude_smooth s γ κ U V))

def glideAngularVariation (C D s a b:ℝ):ℝ:=2*D^(-s)*(1+C*Real.log (b/a))

theorem glideAngularWeighted_deriv (s γ κ U V N x:ℝ):
    deriv (glideAngularWeighted s γ κ U V N) x=(actualLogWeight 0 γ κ N*deriv (glideAngularAmplitude s γ κ U V) x:ℝ):=by
  have H:=(((glideAngularAmplitude_smooth s γ κ U V).differentiable (by norm_num) x).hasDerivAt.const_mul (actualLogWeight 0 γ κ N)).ofReal_comp
  exact H.deriv

theorem glideAngularWeighted_variation_bound {s γ κ U V N a b D:ℝ}
    (hs:0≤s)(hD:0<D)(ha:D≤a)(hab:a≤b)
    (hW:∀x∈Icc a b,actualLogWeight 0 γ κ N/actualLogWeight 0 γ κ x≤2):
    ‖glideAngularWeighted s γ κ U V N b‖+
      ∫x in a..b,‖deriv (glideAngularWeighted s γ κ U V N) x‖ ≤
      glideAngularVariation (|s|+|γ|+|κ|+2*glideCutoffConstant) D s a b:=by
  let C:=|s|+|γ|+|κ|+2*glideCutoffConstant
  have ha₀:0<a:=hD.trans_le ha
  have hb₀:0<b:=ha₀.trans_le hab
  have hC:0≤C:=by unfold C;linarith [abs_nonneg s,abs_nonneg γ,abs_nonneg κ,glideCutoffConstant_nonneg]
  have hB:‖glideAngularWeighted s γ κ U V N b‖≤2*D^(-s):=by
    unfold glideAngularWeighted
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (actualLogWeight_pos _ _ _ _)]
    exact glideAngularAmplitude_bound_of_min hs hb₀ hD (ha.trans hab) (hW b ⟨hab,le_rfl⟩)
  have hInt:IntervalIntegrable (fun x=>‖deriv (glideAngularWeighted s γ κ U V N) x‖) volume a b:=
    ((glideAngularWeighted_smooth s γ κ U V N).continuous_deriv (by norm_num)).norm.intervalIntegrable _ _
  have hInv:ContinuousOn (fun x:ℝ=>C*(2*D^(-s))/x) (Icc a b):=
    continuousOn_const.div continuousOn_id (fun x hx=>(ha₀.trans_le hx.1).ne')
  have hI:(∫x in a..b,‖deriv (glideAngularWeighted s γ κ U V N) x‖)≤
      C*(2*D^(-s))*Real.log (b/a):=by
    have H:=intervalIntegral.integral_mono_on hab hInt (hInv.intervalIntegrable_of_Icc hab) (fun x hx=>?_ )
    · rw [show (fun x:ℝ=>C*(2*D^(-s))/x)=fun x=>C*(2*D^(-s))*x⁻¹ by funext x;ring,
        intervalIntegral.integral_const_mul,integral_inv_of_pos ha₀ hb₀] at H
      exact H
    · rw [glideAngularWeighted_deriv,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (actualLogWeight_pos _ _ _ _)]
      exact glideAngularAmplitude_deriv_bound_of_min hs (ha₀.trans_le hx.1) hD (ha.trans hx.1) (hW x hx)
  unfold glideAngularVariation
  change _≤2*D^(-s)*(1+C*Real.log (b/a))
  nlinarith only [hI,hB]

def glideAngularPhase (α t X x:ℝ):ℝ:=t*x^α+X*x
def glideAngularSlope (α t X x:ℝ):ℝ:=t*α*x^(α-1)+X
def glideAngularCurvature (α t x:ℝ):ℝ:=t*α*(α-1)*x^(α-2)

theorem glideAngularPhase_continuousOn (α t X:ℝ){a b:ℝ}(ha:0<a):ContinuousOn (glideAngularPhase α t X) (Icc a b):=by
  unfold glideAngularPhase
  exact (continuousOn_const.mul ((continuous_id.continuousOn (s:=Icc a b)).rpow_const (fun x hx=>Or.inl (ha.trans_le hx.1).ne'))).add (continuousOn_const.mul continuousOn_id)

theorem glideAngularSlope_continuousOn (α t X:ℝ){a b:ℝ}(ha:0<a):ContinuousOn (glideAngularSlope α t X) (Icc a b):=by
  unfold glideAngularSlope
  exact (continuousOn_const.mul ((continuous_id.continuousOn (s:=Icc a b)).rpow_const (fun x hx=>Or.inl (ha.trans_le hx.1).ne'))).add continuousOn_const

theorem glideAngularCurvature_continuousOn (α t:ℝ){a b:ℝ}(ha:0<a):ContinuousOn (glideAngularCurvature α t) (Icc a b):=by
  unfold glideAngularCurvature
  exact continuousOn_const.mul ((continuous_id.continuousOn (s:=Icc a b)).rpow_const (fun x hx=>Or.inl (ha.trans_le hx.1).ne'))

theorem glideAngularPhase_derivative (α t X:ℝ){x:ℝ}(hx:0<x):
    HasDerivAt (glideAngularPhase α t X) (glideAngularSlope α t X x) x:=by
  unfold glideAngularPhase glideAngularSlope
  have H:=((Real.hasDerivAt_rpow_const (p:=α) (Or.inl hx.ne')).const_mul t).add ((hasDerivAt_id x).const_mul X)
  change HasDerivAt ((fun y:ℝ=>t*y^α)+(fun y:ℝ=>X*y)) (t*α*x^(α-1)+X) x
  simpa only [id_eq,mul_one,mul_assoc] using H

theorem glideAngularSlope_derivative (α t X:ℝ){x:ℝ}(hx:0<x):
    HasDerivAt (glideAngularSlope α t X) (glideAngularCurvature α t x) x:=by
  unfold glideAngularSlope glideAngularCurvature
  have H:=((Real.hasDerivAt_rpow_const (p:=α-1) (Or.inl hx.ne')).const_mul (t*α)).add_const X
  convert H using 1 <;> ring

theorem glideAngularCurvature_neg {α t x:ℝ}(hα:0<α)(hα₁:α<1)(ht:0<t)(hx:0<x):
    glideAngularCurvature α t x≤0:=by
  unfold glideAngularCurvature
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht.le hα.le) (by linarith)) (Real.rpow_nonneg hx.le _)

def glideAngularIntegral (α t X s γ κ U V N a b:ℝ):ℂ:=
  ∫x in a..b,glideAngularWeighted s γ κ U V N x*actualPhaseExp (glideAngularPhase α t X) x

theorem glideAngularIntegral_first {α t X s γ κ U V N a b D lam:ℝ}
    (hα:0<α)(hα₁:α<1)(ht:0<t)(hs:0≤s)(hD:0<D)(ha:D≤a)(hab:a≤b)(hlam:0<lam)
    (hW:∀x∈Icc a b,actualLogWeight 0 γ κ N/actualLogWeight 0 γ κ x≤2)
    (hSlope:∀x∈Icc a b,lam≤ |glideAngularSlope α t X x|):
    ‖glideAngularIntegral α t X s γ κ U V N a b‖≤
      (4/lam)*glideAngularVariation (|s|+|γ|+|κ|+2*glideCutoffConstant) D s a b:=by
  have ha₀:0<a:=hD.trans_le ha
  let A:=glideAngularWeighted s γ κ U V N
  have hA:=glideAngularWeighted_smooth s γ κ U V N
  have H:=actualOscillation_first_weighted hab hlam (glideAngularPhase α t X) (glideAngularSlope α t X) (glideAngularCurvature α t)
    (glideAngularPhase_continuousOn _ _ _ ha₀) (glideAngularSlope_continuousOn _ _ _ ha₀) (glideAngularCurvature_continuousOn _ _ ha₀)
    (fun x hx=>glideAngularPhase_derivative _ _ _ (ha₀.trans_le hx.1)) (fun x hx=>glideAngularSlope_derivative _ _ _ (ha₀.trans_le hx.1))
    hSlope (Or.inr (fun x hx=>glideAngularCurvature_neg hα hα₁ ht (ha₀.trans_le hx.1))) A (deriv A)
    hA.continuous.continuousOn (hA.continuous_deriv (by norm_num)).continuousOn (fun x _=>(hA.differentiable (by norm_num) x).hasDerivAt)
  exact H.trans (mul_le_mul_of_nonneg_left (glideAngularWeighted_variation_bound hs hD ha hab hW) (by positivity))

theorem glideAngularIntegral_second {α t X s γ κ U V N a b D lam:ℝ}
    (hs:0≤s)(hD:0<D)(ha:D≤a)(hab:a≤b)(hlam:0<lam)
    (hW:∀x∈Icc a b,actualLogWeight 0 γ κ N/actualLogWeight 0 γ κ x≤2)
    (hCurv:∀x∈Icc a b,glideAngularCurvature α t x≤ -lam):
    ‖glideAngularIntegral α t X s γ κ U V N a b‖≤
      (10/Real.sqrt lam)*glideAngularVariation (|s|+|γ|+|κ|+2*glideCutoffConstant) D s a b:=by
  have ha₀:0<a:=hD.trans_le ha
  let A:=glideAngularWeighted s γ κ U V N
  have hA:=glideAngularWeighted_smooth s γ κ U V N
  have H:=actualOscillation_second_weighted hab hlam (glideAngularPhase α t X) (glideAngularSlope α t X) (glideAngularCurvature α t)
    (glideAngularPhase_continuousOn _ _ _ ha₀) (glideAngularSlope_continuousOn _ _ _ ha₀) (glideAngularCurvature_continuousOn _ _ ha₀)
    (fun x hx=>glideAngularPhase_derivative _ _ _ (ha₀.trans_le hx.1)) (fun x hx=>glideAngularSlope_derivative _ _ _ (ha₀.trans_le hx.1))
    (Or.inr hCurv) A (deriv A)
    hA.continuous.continuousOn (hA.continuous_deriv (by norm_num)).continuousOn (fun x _=>(hA.differentiable (by norm_num) x).hasDerivAt)
  exact H.trans (mul_le_mul_of_nonneg_left (glideAngularWeighted_variation_bound hs hD ha hab hW) (by positivity))

end
end R532
