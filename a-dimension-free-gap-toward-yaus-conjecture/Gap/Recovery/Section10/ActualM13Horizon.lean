module
public import Gap.Endpoint.CommonOrderHorizon
public import Gap.Recovery.Section10.ActualM13Absorb


@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Geometry Endpoint Moving Selection Heat Transport Comparison
open scoped ENNReal NNReal

/-- Every physical short-time scale in M13 is controlled by the same
order horizon, including the high omitted primitive's smaller windows. -/
theorem actual_m13_horizon {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s:ℝ}
    {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
    (Q:CommonPhysicalSources hn p pair s ι){c C T:ℝ}
    (B:Transport.Range Q c C T)
    (hCut:4*cutoffTime T≤Q.U)
    (hSmall₂:C*(2^196:ℝ)*T^36≤1)
    (hN:(10^9:ℝ)*9≤ -Real.log T)(hLog:Real.log C≤3*(-Real.log T)) :
    (∀t∈Ioc 0 T,4*cutoffTime t≤Q.U) ∧
    (∀t∈Ioc 0 T,C*(2^52:ℝ)*t^48≤1 ∧ C*(2^196:ℝ)*t^36≤1 ∧
      C*Real.exp 1920000*(2^52:ℝ)*t^48≤1) ∧
    (∀t∈Ioc 0 T,(4*10^9:ℝ)≤ -Real.log t ∧ Real.log C≤3*(-Real.log t)) := by
  have hC:=B.hc.trans_le B.hcc
  have hExp:1≤Real.exp 1920000:=Real.one_le_exp (by norm_num)
  have hSmall₁:C*(2^52:ℝ)*T^48≤1:=by
    refine le_trans ?_ B.small
    gcongr
    exact (le_mul_of_one_le_right hC.le hExp)
  constructor
  · intro t ht
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2 (by norm_num)) (by norm_num)).trans hCut
  constructor
  · intro t ht
    exact ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48) (by positivity)).trans hSmall₁,
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 36) (by positivity)).trans hSmall₂,
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48) (by positivity)).trans B.small⟩
  · intro t ht
    have h:=Real.log_le_log ht.1 ht.2
    exact ⟨by linarith only [hN,h],by linarith only [hLog,h]⟩

end YauGap.Recovery
