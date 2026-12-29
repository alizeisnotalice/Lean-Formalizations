module
public import R532.Gliding.NormalizedLimit
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

theorem glideCutoff_derivative_bound:
    ∃C:ℝ,0≤C ∧ ∀x:ℝ,|x*deriv glideCutoff x|≤C:=by
  have hCont:Continuous (fun x:ℝ=>|x*deriv glideCutoff x|):=
    (continuous_id.mul (glideCutoff_smooth.continuous_deriv (by norm_num))).abs
  obtain ⟨x,hx,hmax⟩:=isCompact_Icc.exists_isMaxOn
    (show (Icc (-2:ℝ) 2).Nonempty from ⟨0,by norm_num⟩) hCont.continuousOn
  refine ⟨|x*deriv glideCutoff x|,abs_nonneg _,?_⟩
  intro y
  by_cases hy:y∈Icc (-2:ℝ) 2
  · exact hmax hy
  · have hAbs:2 < |y|:=by change ¬(-2≤y ∧ y≤2) at hy;rw [← abs_le] at hy;exact lt_of_not_ge hy
    have hE:glideCutoff=ᶠ[𝓝 y] (fun _=>0):=by
      have H:∀ᶠ z:ℝ in 𝓝 y,2 < |z|:=continuous_abs.continuousAt.eventually (eventually_gt_nhds hAbs)
      exact H.mono (fun z hz=>glideCutoff_zero hz.le)
    rw [hE.deriv_eq,deriv_const,mul_zero,abs_zero]
    exact abs_nonneg _

def glideCutoffConstant:ℝ:=Classical.choose glideCutoff_derivative_bound

theorem glideCutoffConstant_nonneg:0≤glideCutoffConstant:=(Classical.choose_spec glideCutoff_derivative_bound).1

theorem glideCutoffConstant_bound(x:ℝ):|x*deriv glideCutoff x|≤glideCutoffConstant:=(Classical.choose_spec glideCutoff_derivative_bound).2 x

def glideAngularCutoff (U V x:ℝ):ℝ:=glideCutoff (x/V)-glideCutoff (x/U)

theorem glideAngularCutoff_bounds (U V x:ℝ):|glideAngularCutoff U V x|≤1:=by
  unfold glideAngularCutoff;rw [abs_le]
  constructor <;> linarith [(glideCutoff_bounds (x/V)).1,(glideCutoff_bounds (x/V)).2,(glideCutoff_bounds (x/U)).1,(glideCutoff_bounds (x/U)).2]

theorem glideAngularCutoff_smooth(U V:ℝ):ContDiff ℝ (⊤:ℕ∞) (glideAngularCutoff U V):=
  (glideCutoff_smooth.comp (by fun_prop)).sub (glideCutoff_smooth.comp (by fun_prop))

theorem glideAngularCutoff_derivative (U V x:ℝ):
    deriv (glideAngularCutoff U V) x=deriv glideCutoff (x/V)/V-deriv glideCutoff (x/U)/U:=by
  have hD(w:ℝ):HasDerivAt (fun x:ℝ=>x/w) (1/w) x:=by simpa using (hasDerivAt_id x).div_const w
  have H:=((glideCutoff_smooth.differentiable (by norm_num) (x/V)).hasDerivAt.comp x (hD V)).sub
    ((glideCutoff_smooth.differentiable (by norm_num) (x/U)).hasDerivAt.comp x (hD U))
  have hEq:glideAngularCutoff U V=(glideCutoff ∘ (fun x:ℝ=>x/V))-(glideCutoff ∘ (fun x:ℝ=>x/U)):=rfl
  rw [hEq,H.deriv]
  ring

theorem glideAngularCutoff_deriv_bound {U V x:ℝ}(hx:0<x):
    x*|deriv (glideAngularCutoff U V) x|≤2*glideCutoffConstant:=by
  rw [glideAngularCutoff_derivative]
  rw [show x*|deriv glideCutoff (x/V)/V-deriv glideCutoff (x/U)/U| =
      |x*(deriv glideCutoff (x/V)/V)-x*(deriv glideCutoff (x/U)/U)| by rw [← mul_sub,abs_mul,abs_of_pos hx] ]
  have h₁:|x*(deriv glideCutoff (x/V)/V)|≤glideCutoffConstant:=by
    rw [show x*(deriv glideCutoff (x/V)/V)=x/V*deriv glideCutoff (x/V) by ring]
    exact glideCutoffConstant_bound _
  have h₂:|x*(deriv glideCutoff (x/U)/U)|≤glideCutoffConstant:=by
    rw [show x*(deriv glideCutoff (x/U)/U)=x/U*deriv glideCutoff (x/U) by ring]
    exact glideCutoffConstant_bound _
  exact (abs_sub _ _).trans (by linarith)

def glideAngularAmplitude (s γ κ U V x:ℝ):ℝ:=
  glidePowerAmplitude s γ κ x*glideAngularCutoff U V x

theorem glideAngularAmplitude_smooth(s γ κ U V:ℝ):ContDiff ℝ (⊤:ℕ∞) (glideAngularAmplitude s γ κ U V):=
  (glidePowerAmplitude_smooth s γ κ).mul (glideAngularCutoff_smooth U V)

theorem glideAngularAmplitude_derivative (s γ κ U V x:ℝ):
    deriv (glideAngularAmplitude s γ κ U V) x=
      deriv (glidePowerAmplitude s γ κ) x*glideAngularCutoff U V x+
        glidePowerAmplitude s γ κ x*deriv (glideAngularCutoff U V) x:=by
  exact deriv_mul ((glidePowerAmplitude_smooth s γ κ).differentiable (by norm_num) x)
    ((glideAngularCutoff_smooth U V).differentiable (by norm_num) x)

theorem glideAngularAmplitude_bound {s γ κ U V x N:ℝ}(hs:0≤s)(hx:0<x)(hU:0<U)(hxU:U≤x)
    (hW:actualLogWeight 0 γ κ N/actualLogWeight 0 γ κ x≤2):
    actualLogWeight 0 γ κ N*|glideAngularAmplitude s γ κ U V x|≤2*U^(-s):=by
  unfold glideAngularAmplitude
  rw [abs_mul,abs_of_pos (glidePowerAmplitude_pos _ _ _ _),glidePowerAmplitude_eq]
  have hJ:U≤actualJapanese x:=hxU.trans ((le_abs_self _).trans (actualJapanese_abs_le _))
  have hJpow:actualJapanese x^(-s)≤U^(-s):=Real.rpow_le_rpow_of_nonpos hU hJ (by linarith)
  calc
    _=(actualLogWeight 0 γ κ N/actualLogWeight 0 γ κ x)*actualJapanese x^(-s)*|glideAngularCutoff U V x|:=by ring
    _≤2*U^(-s)*1:=mul_le_mul (mul_le_mul hW hJpow (Real.rpow_nonneg (zero_le_one.trans (actualJapanese_ge_one _)) _) (by norm_num)) (glideAngularCutoff_bounds _ _ _) (abs_nonneg _) (by positivity)
    _=_:=mul_one _

theorem glideAngularAmplitude_deriv_bound {s γ κ U V x N:ℝ}(hs:0≤s)(hx:0<x)(hU:0<U)(hxU:U≤x)
    (hW:actualLogWeight 0 γ κ N/actualLogWeight 0 γ κ x≤2):
    actualLogWeight 0 γ κ N*|deriv (glideAngularAmplitude s γ κ U V) x|≤
      (|s|+|γ|+|κ|+2*glideCutoffConstant)*(2*U^(-s))/x:=by
  let C:=|s|+|γ|+|κ|+2*glideCutoffConstant
  have hP:0<glidePowerAmplitude s γ κ x:=glidePowerAmplitude_pos _ _ _ _
  have hJ:U≤actualJapanese x:=hxU.trans ((le_abs_self _).trans (actualJapanese_abs_le _))
  have hB:actualLogWeight 0 γ κ N*glidePowerAmplitude s γ κ x≤2*U^(-s):=by
    rw [glidePowerAmplitude_eq]
    calc
      _=(actualLogWeight 0 γ κ N/actualLogWeight 0 γ κ x)*actualJapanese x^(-s):=by ring
      _≤_:=mul_le_mul hW (Real.rpow_le_rpow_of_nonpos hU hJ (by linarith)) (Real.rpow_nonneg (zero_le_one.trans (actualJapanese_ge_one _)) _) (by norm_num)
  have h₁: x*|deriv (glidePowerAmplitude s γ κ) x*glideAngularCutoff U V x|≤
      (|s|+|γ|+|κ|)*glidePowerAmplitude s γ κ x:=by
    rw [abs_mul,← mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg hx.le (abs_nonneg _)) (glideAngularCutoff_bounds _ _ _)).trans (glidePowerAmplitude_deriv_bound hx s γ κ)
  have h₂:x*|glidePowerAmplitude s γ κ x*deriv (glideAngularCutoff U V) x|≤
      2*glideCutoffConstant*glidePowerAmplitude s γ κ x:=by
    rw [abs_mul,abs_of_pos hP,mul_left_comm,mul_comm (2*glideCutoffConstant)]
    exact mul_le_mul_of_nonneg_left (glideAngularCutoff_deriv_bound (U:=U) (V:=V) hx) hP.le
  have hD:x*|deriv (glideAngularAmplitude s γ κ U V) x|≤C*glidePowerAmplitude s γ κ x:=by
    rw [glideAngularAmplitude_derivative]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hx.le).trans ?_
    rw [mul_add];unfold C;linarith only [h₁,h₂]
  have hC:0≤C:=by unfold C;linarith [abs_nonneg s,abs_nonneg γ,abs_nonneg κ,glideCutoffConstant_nonneg]
  apply (le_div_iff₀ hx).mpr
  calc
    _=actualLogWeight 0 γ κ N*(x*|deriv (glideAngularAmplitude s γ κ U V) x|):=by ring
    _≤actualLogWeight 0 γ κ N*(C*glidePowerAmplitude s γ κ x):=mul_le_mul_of_nonneg_left hD (actualLogWeight_pos _ _ _ _).le
    _=C*(actualLogWeight 0 γ κ N*glidePowerAmplitude s γ κ x):=by ring
    _≤_:=mul_le_mul_of_nonneg_left hB hC

end
end R532
