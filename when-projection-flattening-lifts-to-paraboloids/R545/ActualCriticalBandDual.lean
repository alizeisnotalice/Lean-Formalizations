module
public import R545.ActualCriticalDualBound

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace FourierTransform ComplexConjugate
noncomputable section
set_option maxHeartbeats 9000000

def criticalDualConstant (d:ℕ):ℝ := Real.exp (4*Real.pi)*Real.sqrt (4*actualSpatialPairConst d)

def criticalTimeLog (R L:ℝ):ℝ := 2*(1+Real.log (2*R*L^2))

theorem criticalDualConstant_nonneg (d:ℕ):0≤criticalDualConstant d:=by unfold criticalDualConstant;positivity

theorem criticalTimeLog_pos {R L:ℝ}(hR:1≤R)(hL:1≤L):0<criticalTimeLog R L:=by
  have h:1≤2*R*L^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr (show 1≤L^2 by nlinarith))]
  unfold criticalTimeLog
  linarith [Real.log_nonneg h]

theorem actual_critical_band_dual {d:ℕ}(hd:0<d){R L a:ℝ}(hR:1≤R)(hL:1≤L)(ha:0<a)
    (f:EVec d → ℝ)(hf:Measurable f)(h0:∀x,0≤f x)(hI:Integrable f)
    (hI2:Integrable (fun x=>f x^2))
    (hSupp:∀ᵐx∂volume,x∉closedBall 0 (2*L)→f x=0)
    (G:EVec d×ℝ→ℂ)(hG:Measurable G)
    (hGS:∀p∉graphFrequencyBox d R,G p=0)
    (hBand:∀p,G p=0∨(a≤‖G p‖∧‖G p‖≤2*a)):
    ‖∫p,densityGraphFourier f p*conj (G p)∂volume.prod volume‖≤
      criticalDualConstant d*Real.sqrt (∫x,f x^2)*
        (∫p,‖G p‖^(paraboloidCriticalExponent d/(paraboloidCriticalExponent d-1))∂volume.prod volume)^
          ((paraboloidCriticalExponent d-1)/paraboloidCriticalExponent d)*
        (criticalTimeLog R L)^(1/paraboloidCriticalExponent d) := by
  let q:=paraboloidCriticalExponent d
  let r:=q/(q-1)
  have hq:2<q:=by
    have hdR:0<(d:ℝ):=by exact_mod_cast hd
    dsimp[q,paraboloidCriticalExponent]
    linarith [show 0<4/(d:ℝ) by positivity]
  have hq0:0<q:=by linarith
  have hr:0<r:=div_pos hq0 (by linarith)
  have hs:0<(q-1)/q:=div_pos (by linarith) hq0
  have hP:∀p,‖G p‖≤2*a:=by
    intro p;rcases hBand p with H|H;rw[H,norm_zero];positivity;exact H.2
  have hInt:=actual_extension_test_weighted_integrable (by positivity:0≤2*a) (by positivity:0<2/L^2) G hG hP hGS
  have hPow:=actual_graph_test_power_integrable (by positivity:0≤2*a) hr G hG hP hGS
  have hA:0≤actualSpatialPairConst d:=(le_max_left _ _).trans' zero_le_one
  have hT:=criticalTimeLog_pos hR hL
  have hEnergy:=actual_extension_band_weighted_energy hd hR hL ha G hG hGS hBand
  let P:ℝ:=∫p,‖G p‖^r ∂volume.prod volume
  let W:ℝ:=∫x,criticalGaussianWeight (2/L^2) x*‖actualExtensionTest G x‖^2
  have hP0:0≤P:=integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _
  have hW0:0≤W:=integral_nonneg fun _=>mul_nonneg (criticalGaussianWeight_pos _ _).le (sq_nonneg _)
  have hPowEq:ENNReal.ofReal P=∫⁻p,ENNReal.ofReal (‖G p‖^r)∂volume.prod volume:=
    ofReal_integral_eq_lintegral_ofReal hPow (Eventually.of_forall fun _=>Real.rpow_nonneg (norm_nonneg _) _)
  have hWEq:ENNReal.ofReal W=∫⁻x,ENNReal.ofReal (criticalGaussianWeight (2/L^2) x*‖actualExtensionTest G x‖^2):=
    ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _=>mul_nonneg (criticalGaussianWeight_pos _ _).le (sq_nonneg _))
  rw [←hWEq] at hEnergy
  change ENNReal.ofReal W≤ENNReal.ofReal (4*actualSpatialPairConst d)*
    (∫⁻p,ENNReal.ofReal (‖G p‖^r)∂volume.prod volume)^(2*(q-1)/q)*
    (ENNReal.ofReal (criticalTimeLog R L))^(2/q) at hEnergy
  -- The target is a real dual inequality; make the real energy estimate separately.
  rw [←hPowEq] at hEnergy
  have hEnergyR:W≤(4*actualSpatialPairConst d)*P^(2*(q-1)/q)*(criticalTimeLog R L)^(2/q) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hP0 (show 0≤2*(q-1)/q by exact div_nonneg (by linarith) hq0.le),
      ENNReal.ofReal_rpow_of_nonneg hT.le (by positivity),
      ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)] at hEnergy
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hEnergy
  have hRoot:Real.sqrt W≤Real.sqrt (4*actualSpatialPairConst d)*P^((q-1)/q)*(criticalTimeLog R L)^(1/q) := by
    apply (Real.sqrt_le_sqrt hEnergyR).trans_eq
    rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity)]
    rw [Real.sqrt_eq_rpow (P^(2*(q-1)/q)),←Real.rpow_mul hP0,
      Real.sqrt_eq_rpow ((criticalTimeLog R L)^(2/q)),←Real.rpow_mul hT.le,
      show (2*(q-1)/q)*(1/2:ℝ)=(q-1)/q by ring,
      show (2/q)*(1/2:ℝ)=1/q by ring]
  have H:=actual_critical_dual_cauchy hL (by positivity:0≤2*a) f hf h0 hI hI2 hSupp G hG hP hGS
  refine H.trans ?_
  calc
    _ ≤ Real.exp (4*Real.pi)*Real.sqrt (∫x,f x^2)*
      (Real.sqrt (4*actualSpatialPairConst d)*P^((q-1)/q)*(criticalTimeLog R L)^(1/q)) :=
      mul_le_mul_of_nonneg_left hRoot (by positivity)
    _ = _ := by unfold criticalDualConstant;ring

end
end R545.Actual
