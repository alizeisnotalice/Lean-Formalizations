module
public import R532.ActualDiagonalLevelIntegral
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function Finset
open scoped Classical ENNReal NNReal Topology BigOperators ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem diagonalFarSum_majorant {α p N L l M:ℝ}(hα:0<α)(hp:0<p)(hN:1≤N)(hL:1≤L)(hl:0<l)(hM:0≤M)
    (χ:ℝ→ℂ)(T:ℝ→ℝ)(hTb:∀x,|T x|≤1)
    (hKer:∀x y,|T x|≤1→L*l≤|y-x|→‖diagonalAdjointKernel α N T χ x y‖≤(M/N)*l^(-3/2:ℝ)*diagonalSoftTimeWeight l x y)
    (K m:ℕ)(hEq:l=((2:ℝ)^m)⁻¹)(g:ℝ→ℂ)(F:ℤ→ℝ→ℂ)
    (hF:∀i∈diagonalDyadicIndices K m, F i=ᵐ[volume]fun y=>(N^(-α/(2*p)):ℝ)•∫x in diagonalDyadicCell K m i,
      diagonalAdjointKernel α N T χ x y*g x):
    ∀ᵐy∂(volume:Measure ℝ),‖diagonalFarSum L l (diagonalDyadicIndices K m) F y‖ₑ≤
      ∫⁻x,ENNReal.ofReal ((M/N)*l^(-3/2:ℝ)*diagonalSoftTimeWeight l 0 (y-x))*‖g x‖ₑ:=by
  let I:=diagonalDyadicIndices K m
  let s:=N^(-α/(2*p))
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hs:0≤s:=Real.rpow_nonneg hN0.le _
  have hs1:s≤1:=Real.rpow_le_one_of_one_le_of_nonpos hN (by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (by positivity))
  have hAll:∀ᵐy∂(volume:Measure ℝ),∀i∈I,F i y=s•∫x in diagonalDyadicCell K m i,diagonalAdjointKernel α N T χ x y*g x:=
    (ae_ball_iff I.countable_toSet).mpr hF
  filter_upwards[hAll] with y hy
  let k:=fun z=>ENNReal.ofReal ((M/N)*l^(-3/2:ℝ)*diagonalSoftTimeWeight l 0 z)
  have hEach:∀i∈I,‖(diagonalExpandedCell L l i)ᶜ.indicator (F i) y‖ₑ≤∫⁻x in diagonalDyadicCell K m i,k (y-x)*‖g x‖ₑ:=by
    intro i hi
    by_cases H:y∈diagonalExpandedCell L l i
    · rw[indicator_of_notMem (show y∉(diagonalExpandedCell L l i)ᶜ from fun h=>h H),eNorm_zero]
      exact bot_le
    · rw[indicator_of_mem (show y∈(diagonalExpandedCell L l i)ᶜ from H),hy i hi,eNorm_smul,←ofReal_norm,Real.norm_eq_abs,abs_of_nonneg hs]
      refine (mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _).trans ?_
      have H1:∫⁻x in diagonalDyadicCell K m i,‖diagonalAdjointKernel α N T χ x y*g x‖ₑ≤
        ∫⁻x in diagonalDyadicCell K m i,k (y-x)*‖g x‖ₑ:=by
        apply setLIntegral_mono' (diagonalDyadicCell_measurable K m i)
        intro x hx
        have hd:L*l≤|y-x|:=hEq ▸ diagonalExpandedCell_far hL K m i hx (hEq ▸ H)
        have HK:=hKer x y (hTb x) hd
        rw[enorm_mul]
        apply mul_le_mul_left
        unfold k
        have he:diagonalSoftTimeWeight l 0 (y-x)=diagonalSoftTimeWeight l x y:=by unfold diagonalSoftTimeWeight actualPowerRow;rw[sub_zero]
        rw[he,←ofReal_norm]
        exact ENNReal.ofReal_le_ofReal HK
      have HS:ENNReal.ofReal s≤1:=by exact_mod_cast hs1
      calc
        _≤ENNReal.ofReal s*(∫⁻x in diagonalDyadicCell K m i,k (y-x)*‖g x‖ₑ):=by gcongr
        _≤_:=mul_le_of_le_one_left' HS
  unfold diagonalFarSum
  change ‖∑i∈I,(diagonalExpandedCell L l i)ᶜ.indicator (F i) y‖ₑ≤_
  refine (eNorm_sum_le I _).trans ((Finset.sum_le_sum hEach).trans ?_)
  rw[←lintegral_biUnion_finset (diagonalDyadicCell_disjoint K m) (fun i _=>diagonalDyadicCell_measurable K m i)]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

theorem diagonalFarSum_norm {α p r:ℝ}(hα:0<α)(hα1:α<1)(hp:0<p)(hr:1<r)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}):
    ∃L≥1,∃C≥0,∀K j:ℕ,∀T:ℝ→ℝ,(∀x,|T x|≤1)→∀g:ℝ→ℂ,Measurable g→∀F:ℤ→ℝ→ℂ,
      let N:ℝ:=2^j
      let m:=diagonalSpatialDepth α j
      let l:=((2:ℝ)^m)⁻¹
      (∀i∈diagonalDyadicIndices K m,F i=ᵐ[volume]fun y=>(N^(-α/(2*p)):ℝ)•∫x in diagonalDyadicCell K m i,
        diagonalAdjointKernel α N T χ x y*g x)→
      eLpNorm' (diagonalFarSum L l (diagonalDyadicIndices K m) F) r volume ^r≤
        ENNReal.ofReal (C*N^(-α))^r*(eLpNorm' g r volume)^r:=by
  obtain ⟨L,hL,M,hM,hKer⟩:=diagonalAdjointKernel_far_weight hα hα1 χ hχ hs
  let C:=M*(∫z,diagonalSoftTimeWeightBase z)
  have hC:0≤C:=mul_nonneg hM (integral_nonneg fun z=>diagonalSoftTimeWeight_nonneg (by norm_num) 0 z)
  refine ⟨L,hL,C,hC,?_⟩
  intro K j T hTb g hg F
  dsimp only
  let N:ℝ:=2^j
  let m:=diagonalSpatialDepth α j
  let l:=((2:ℝ)^m)⁻¹
  have hN:1≤N:=one_le_pow₀ (by norm_num)
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hl:0<l:=by dsimp[l];positivity
  have hScale:1≤N^(1-α)*l:=(diagonalPhysical_scale hα.le hα1 j).1
  intro hF
  let k:=fun z=>ENNReal.ofReal ((M/N)*l^(-3/2:ℝ)*diagonalSoftTimeWeight l 0 z)
  have hk:Measurable k:=by
    unfold k
    exact ((measurable_const.mul ((diagonalSoftTimeWeight_measurable l).comp (measurable_const.prodMk measurable_id)))).ennreal_ofReal
  have H:=diagonalFarSum_majorant hα hp hN hL hl hM χ T hTb (hKer N hN0 l hl hScale T) K m rfl g F hF
  have HY:=diagonalYoung_majorant k hk g hg (diagonalFarSum L l (diagonalDyadicIndices K m) F) hr H
  exact HY.trans (mul_le_mul_left (ENNReal.rpow_le_rpow (diagonalFarMajorant_row hα hN0 hl hM hScale) (by linarith:0≤r)) _)
end
end R532
