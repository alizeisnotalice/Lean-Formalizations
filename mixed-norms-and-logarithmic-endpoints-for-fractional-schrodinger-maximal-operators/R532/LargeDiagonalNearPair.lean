module
public import R532.LargeDiagonalBump
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function Finset
open scoped Classical ENNReal NNReal Topology ContDiff BigOperators InnerProductSpace ComplexConjugate SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

def largeDiagonalEffectiveP (p:ℝ):ℝ:=p/(p-2)

theorem largeDiagonalEffectiveP_pos {p:ℝ}(hp:3<p):0<largeDiagonalEffectiveP p:=by
  unfold largeDiagonalEffectiveP
  exact div_pos (by linarith) (by linarith)

theorem largeDiagonalEffectiveP_scale {p:ℝ}(hp:3<p)(α:ℝ):
    α/(2*largeDiagonalEffectiveP p)=α*(1/2-1/p):=by
  unfold largeDiagonalEffectiveP
  field_simp [show p≠0 by linarith,show p-2≠0 by linarith]
  <;> ring

/-- Multiplication by the genuine spatial cutoff, as an actual L² vector. -/
def largeDiagonalBumpedL2 (L l:ℝ)(i:ℤ)(u:Lp ℂ 2 (volume:Measure ℝ)):Lp ℂ 2 (volume:Measure ℝ):=
  let f:=fun x=>((largeDiagonalBump L l i x:ℝ):ℂ)*u x
  let h:MemLp f 2 volume:=(Lp.memLp u).norm.mono'
    (((Complex.ofRealCLM.continuous.comp (largeDiagonalBump_smooth L l i).continuous).measurable.mul (Lp.stronglyMeasurable u).measurable).aestronglyMeasurable)
    (ae_of_all _ fun x=>by
      dsimp[f]
      rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (largeDiagonalBump_nonneg _ _ _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (largeDiagonalBump_le_one _ _ _ _))
  h.toLp f

theorem largeDiagonalBumpedL2_ae (L l:ℝ)(i:ℤ)(u:Lp ℂ 2 (volume:Measure ℝ)):
    (largeDiagonalBumpedL2 L l i u:ℝ→ℂ)=ᵐ[volume]fun x=>((largeDiagonalBump L l i x:ℝ):ℂ)*u x:=by
  unfold largeDiagonalBumpedL2
  exact MemLp.coeFn_toLp _

theorem largeDiagonalBumpedL2_pair {L l:ℝ}(hL:0≤L)(hl:0<l)(i:ℤ)(u:Lp ℂ 2 (volume:Measure ℝ))(g:SchwartzMap ℝ ℂ):
    ⟪largeDiagonalBumpedL2 L l i u,g.toLp 2 volume⟫_ℂ=⟪u,(largeDiagonalCutPacket hL hl i g).toLp 2 volume⟫_ℂ:=by
  rw[L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards[largeDiagonalBumpedL2_ae L l i u,SchwartzMap.coeFn_toLp g (by norm_num:(2:ℝ≥0∞)≠0) volume,
    SchwartzMap.coeFn_toLp (largeDiagonalCutPacket hL hl i g) (by norm_num:(2:ℝ≥0∞)≠0) volume] with x hx hg hk
  rw[hx,hg,hk,largeDiagonalCutPacket_apply,RCLike.inner_apply',RCLike.inner_apply',map_mul,Complex.conj_ofReal]
  ring

theorem largeDiagonalBumpedL2_dominates {L l:ℝ}(hL:0≤L)(hl:0<l)(i:ℤ)(u:Lp ℂ 2 (volume:Measure ℝ)){r:ℝ}(hr:0<r):
    eLpNorm' ((Icc (((i:ℝ)-L)*l) (((i:ℝ)+1+L)*l)).indicator (u:ℝ→ℂ)) r volume≤
      eLpNorm' (largeDiagonalBumpedL2 L l i u:ℝ→ℂ) r volume:=by
  rw[eLpNorm'_eq_lintegral_eNorm,eLpNorm'_eq_lintegral_eNorm]
  apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr hr.le)
  apply lintegral_mono_ae
  filter_upwards[largeDiagonalBumpedL2_ae L l i u] with x hx
  by_cases H:x∈Icc (((i:ℝ)-L)*l) (((i:ℝ)+1+L)*l)
  · rw[indicator_of_mem H,hx,largeDiagonalBump_one hL hl i H,Complex.ofReal_one,one_mul]
  · rw[indicator_of_notMem H,eNorm_zero,ENNReal.zero_rpow_of_pos hr]
    exact bot_le
end
end R532
