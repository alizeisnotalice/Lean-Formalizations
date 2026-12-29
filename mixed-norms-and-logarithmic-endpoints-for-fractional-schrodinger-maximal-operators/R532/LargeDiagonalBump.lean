module
public import R532.ActualEndpointCommonEnvelope
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric
open scoped Classical ENNReal NNReal Topology InnerProductSpace ComplexConjugate ContDiff SchwartzMap
noncomputable section
set_option maxHeartbeats 2500000

def largeDiagonalBump (L l:ℝ)(i:ℤ)(x:ℝ):ℝ:=
  actualEndpointCutoff ((x-((i:ℝ)+1/2)*l)/((L+1)*l))

theorem largeDiagonalBump_nonneg (L l:ℝ)(i:ℤ)(x:ℝ):0≤largeDiagonalBump L l i x:=actualEndpointCutoff_nonneg _
theorem largeDiagonalBump_le_one (L l:ℝ)(i:ℤ)(x:ℝ):largeDiagonalBump L l i x≤1:=actualEndpointCutoff_le_one _
theorem largeDiagonalBump_smooth (L l:ℝ)(i:ℤ):ContDiff ℝ ∞ (largeDiagonalBump L l i):=
  actualEndpointCutoff_smooth.comp ((contDiff_id.sub contDiff_const).div_const _)

def largeDiagonalBumpSupport (L l:ℝ)(i:ℤ):Set ℝ:=
  Icc (((i:ℝ)+1/2)*l-3*((L+1)*l)) (((i:ℝ)+1/2)*l+3*((L+1)*l))

theorem largeDiagonalBumpSupport_measurable (L l:ℝ)(i:ℤ):MeasurableSet (largeDiagonalBumpSupport L l i):=measurableSet_Icc

theorem largeDiagonalBump_zero {L l:ℝ}(hL:0≤L)(hl:0<l)(i:ℤ){x:ℝ}(hx:x∉largeDiagonalBumpSupport L l i):
    largeDiagonalBump L l i x=0:=by
  have hb:0<(L+1)*l:=by positivity
  apply actualEndpointCutoff_zero
  rw[abs_div,abs_of_pos hb,lt_div_iff₀ hb]
  by_contra hn
  have h:=abs_le.mp (le_of_not_gt hn)
  exact hx ⟨by linarith[h.1],by linarith[h.2]⟩

theorem largeDiagonalBump_one {L l:ℝ}(hL:0≤L)(hl:0<l)(i:ℤ){x:ℝ}(hx:x∈Icc (((i:ℝ)-L)*l) (((i:ℝ)+1+L)*l)):
    largeDiagonalBump L l i x=1:=by
  have hb:0<(L+1)*l:=by positivity
  apply actualEndpointCutoff_one
  rw[abs_div,abs_of_pos hb,div_le_one hb,abs_le]
  change ((i:ℝ)-L)*l≤x ∧ x≤((i:ℝ)+1+L)*l at hx
  constructor <;> nlinarith [hx.1,hx.2]

theorem largeDiagonalBumpSupport_volume {L l:ℝ}(hL:0≤L)(hl:0<l)(i:ℤ):
    volume (largeDiagonalBumpSupport L l i)=ENNReal.ofReal (6*(L+1)*l):=by
  unfold largeDiagonalBumpSupport
  rw[Real.volume_Icc]
  congr 1
  ring

def largeDiagonalCutPacket {L l:ℝ}(hL:0≤L)(hl:0<l)(i:ℤ)(g:SchwartzMap ℝ ℂ):SchwartzMap ℝ ℂ:=
  (show HasCompactSupport (fun x:ℝ=>((largeDiagonalBump L l i x:ℝ):ℂ)*g x) from
    HasCompactSupport.of_support_subset_isCompact (K:=largeDiagonalBumpSupport L l i) isCompact_Icc (by
      intro x hx
      by_contra H
      exact hx (by dsimp;rw[largeDiagonalBump_zero hL hl i H,Complex.ofReal_zero,zero_mul]))).toSchwartzMap
      (((Complex.ofRealCLM.contDiff.comp (largeDiagonalBump_smooth L l i))).mul g.smooth')

theorem largeDiagonalCutPacket_apply {L l:ℝ}(hL:0≤L)(hl:0<l)(i:ℤ)(g:SchwartzMap ℝ ℂ)(x:ℝ):
    largeDiagonalCutPacket hL hl i g x=((largeDiagonalBump L l i x:ℝ):ℂ)*g x:=rfl

theorem largeDiagonalCutPacket_norm_le {L l:ℝ}(hL:0≤L)(hl:0<l)(i:ℤ)(g:SchwartzMap ℝ ℂ)(x:ℝ):
    ‖largeDiagonalCutPacket hL hl i g x‖≤‖g x‖:=by
  rw[largeDiagonalCutPacket_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg (largeDiagonalBump_nonneg _ _ _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (largeDiagonalBump_le_one _ _ _ _)

theorem largeDiagonalCutPacket_off {L l:ℝ}(hL:0≤L)(hl:0<l)(i:ℤ)(g:SchwartzMap ℝ ℂ){x:ℝ}(hx:x∉largeDiagonalBumpSupport L l i):
    largeDiagonalCutPacket hL hl i g x=0:=by
  rw[largeDiagonalCutPacket_apply,largeDiagonalBump_zero hL hl i hx,Complex.ofReal_zero,zero_mul]

end
end R532
