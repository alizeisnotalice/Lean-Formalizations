module
public import R532.ActualStationaryPhase
public import R532.ActualFractionalPhase
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualFractionalStationaryRaw (α x:ℝ):ℝ:=(1+x)^α-α*(1+x)

def actualFractionalStationaryBump:ContDiffBump (0:ℝ):=⟨1/2,3/4,by norm_num,by norm_num⟩

def actualFractionalStationaryPhase (α x:ℝ):ℝ:=
  actualFractionalStationaryBump x*actualFractionalStationaryRaw α x

theorem actualFractionalStationaryPhase_smooth (α:ℝ):ContDiff ℝ 2 (actualFractionalStationaryPhase α):=by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:1+x=0
  · have hx1:x= -1:=by linarith
    have H:actualFractionalStationaryPhase α=ᶠ[𝓝 x] (fun _=>0):=by
      have hX:x∈Iio (-3/4:ℝ):=by rw [hx1];norm_num
      filter_upwards [isOpen_Iio.mem_nhds hX] with y hy
      have hy':y< -3/4:=hy
      have hb:actualFractionalStationaryBump y=0:=by
        apply actualFractionalStationaryBump.zero_of_le_dist
        change (3/4:ℝ)≤dist y 0
        rw [Real.dist_eq,sub_zero,abs_of_neg (by linarith)]
        linarith
      simp [actualFractionalStationaryPhase,hb]
    exact contDiffAt_const.congr_of_eventuallyEq H
  · have hR:ContDiffAt ℝ 2 (actualFractionalStationaryRaw α) x:=by
      unfold actualFractionalStationaryRaw
      apply ContDiffAt.sub
      · exact (Real.contDiffAt_rpow_const_of_ne hx).comp x (contDiffAt_const.add contDiffAt_id)
      · fun_prop
    exact actualFractionalStationaryBump.contDiff.contDiffAt.mul hR

theorem actualFractionalStationaryPhase_local (α:ℝ){x:ℝ}(hx:|x|<1/2):
    actualFractionalStationaryPhase α=ᶠ[𝓝 x] actualFractionalStationaryRaw α:=by
  have H:x∈Metric.ball 0 actualFractionalStationaryBump.rIn:=by
    change dist x 0<1/2
    simpa [Real.dist_eq] using hx
  filter_upwards [actualFractionalStationaryBump.eventuallyEq_one_of_mem_ball H] with y hy
  have he:actualFractionalStationaryBump y=1:=hy
  simp [actualFractionalStationaryPhase,he]

theorem actualFractionalStationaryRaw_deriv (α:ℝ){x:ℝ}(hx:1+x≠0):
    HasDerivAt (actualFractionalStationaryRaw α) (α*(1+x)^(α-1)-α) x:=by
  have H:HasDerivAt (fun y:ℝ=>1+y) 1 x:=by simpa using (hasDerivAt_id x).const_add 1
  rw [show actualFractionalStationaryRaw α = ((fun x:ℝ=>x^α) ∘ (fun y:ℝ=>1+y)) - (fun y:ℝ=>α*(1+y)) from rfl]
  simpa using (((Real.hasDerivAt_rpow_const (p:=α) (Or.inl hx)).comp x H).sub (H.const_mul α))

theorem actualFractionalStationaryRaw_second (α:ℝ){x:ℝ}(hx:1+x≠0):
    deriv (deriv (actualFractionalStationaryRaw α)) x=α*(α-1)*(1+x)^(α-2):=by
  have hG:deriv (actualFractionalStationaryRaw α)=ᶠ[𝓝 x] (fun y=>α*(1+y)^(α-1)-α):=by
    filter_upwards [(isOpen_ne (x:=(0:ℝ))).preimage (continuous_const.add continuous_id) |>.mem_nhds
      (show 1+x≠0 from hx)] with y hy
    exact (actualFractionalStationaryRaw_deriv α (show 1+y≠0 from hy)).deriv
  rw [hG.deriv_eq]
  have H:HasDerivAt (fun y:ℝ=>1+y) 1 x:=by simpa using (hasDerivAt_id x).const_add 1
  have H':HasDerivAt (fun y:ℝ=>α*(1+y)^(α-1)-α) (α*((α-1)*(1+x)^(α-1-1))) x:=by
    simpa using ((((Real.hasDerivAt_rpow_const (p:=α-1) (Or.inl hx)).comp x H).const_mul α).sub_const α)
  rw [H'.deriv,show α-1-1=α-2 by ring,mul_assoc]

theorem actualFractionalStationaryPhase_first (α:ℝ):
    deriv (actualFractionalStationaryPhase α) 0=0:=by
  rw [(actualFractionalStationaryPhase_local α (x:=0) (by norm_num)).deriv_eq,
    (actualFractionalStationaryRaw_deriv α (x:=0) (by norm_num)).deriv]
  simp

theorem actualFractionalStationaryPhase_second (α:ℝ){x:ℝ}(hx:|x|<1/2):
    deriv (deriv (actualFractionalStationaryPhase α)) x=α*(α-1)*(1+x)^(α-2):=by
  rw [(actualFractionalStationaryPhase_local α hx).deriv.deriv_eq]
  exact actualFractionalStationaryRaw_second α (by have H:=abs_lt.mp hx;linarith)

theorem actualFractionalStationaryPhase_value (α:ℝ){x:ℝ}(hx:|x|<1/2):
    actualFractionalStationaryPhase α x=actualFractionalStationaryRaw α x:=
  (actualFractionalStationaryPhase_local α hx).eq_of_nhds

/-- Actual local fractional Schrödinger stationary asymptotic after the
physical N_* rescaling and centering the unique critical point. The
varying weights enter only through their genuine local amplitude
convergence and bounded derivative on a fixed chart. -/
theorem actual_fractional_stationary_local {α M:ℝ}(hα:0<α)(hα1:α<1)(hM:0≤M)
    (A:ℝ→ℝ→ℂ)(A0:ℂ)(hA:∀t,ContDiff ℝ 1 (A t))
    (hBound:∀L≥1,∀x∈Icc (-1/4) (1/4),‖A L x‖≤M ∧ ‖deriv (A L) x‖≤M)
    (hLim:∀z:ℝ,Tendsto (fun L:ℝ=>A L (z/L)) atTop (𝓝 A0)):
    Tendsto (fun L:ℝ=>(L:ℂ)*(∫x in -1/4..1/4,A L x*
      actualPhaseExp (fun y=>L^2*(actualFractionalStationaryRaw α y-(1-α))) x)) atTop
      (𝓝 (A0*((Real.sqrt (α*(1-α)/2):ℂ)⁻¹*actualFresnelConstant))):=by
  let k:=α*(1-α)*(5/4:ℝ)^(α-2)
  have hk:0<k:=by dsimp[k];positivity
  have hc:0<α*(1-α)/2:=by positivity
  have h2:iteratedDeriv 2 (actualFractionalStationaryPhase α) 0/2= -(α*(1-α)/2):=by
    rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,
      actualFractionalStationaryPhase_second α (x:=0) (by norm_num)]
    simp
    ring
  have hK:∀x∈Icc (-1/4:ℝ) (1/4),deriv (deriv (actualFractionalStationaryPhase α)) x≤ -k:=by
    intro x hx
    have hX:|x|<1/2:=abs_lt.mpr (by constructor <;> linarith [hx.1,hx.2])
    rw [actualFractionalStationaryPhase_second α hX]
    have H:0<1+x:=by linarith [hx.1]
    have H':1+x≤5/4:=by linarith [hx.2]
    have hh:=Real.rpow_le_rpow_of_nonpos H H' (show α-2≤0 by linarith)
    have HH:=mul_le_mul_of_nonneg_left hh (show 0≤α*(1-α) by positivity)
    dsimp[k]
    linarith only [HH]
  have hNeg: (-(1/4):ℝ)=-1/4:=by ring
  have H:=actual_stationary_phase (d:=1/4) (by norm_num) hk hc hM
    (actualFractionalStationaryPhase_smooth α) (actualFractionalStationaryPhase_first α) h2 (by simpa only [hNeg] using hK) A A0 hA (by simpa only [hNeg] using hBound) hLim
  apply H.congr'
  apply Eventually.of_forall
  intro L
  change (L:ℂ)*(∫x in -(1/4)..1/4,actualStationaryIntegrand (actualFractionalStationaryPhase α) A L x)=_
  simp only [hNeg]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  have hX:|x|<1/2:=by
    rw [uIcc_of_le (by norm_num : (-1/4:ℝ)≤1/4)] at hx
    exact abs_lt.mpr (by constructor <;> linarith [hx.1,hx.2])
  have hZ:actualFractionalStationaryPhase α 0=1-α:=by
    rw [actualFractionalStationaryPhase_value α (x:=0) (by norm_num)]
    simp [actualFractionalStationaryRaw]
  unfold actualStationaryIntegrand actualPhaseExp
  dsimp only
  rw [actualFractionalStationaryPhase_value α hX,hZ]

end
end R532
