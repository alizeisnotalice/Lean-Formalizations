module
public import R532.ActualDiagonalPartition
public import R532.ActualDiagonalLPWeightedFinal
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal Classical FourierTransform SchwartzMap ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 1500000

def diagonalNormalize (g:LinePacket):LinePacket:=fractionalNormalizedPacket g 1 (by norm_num)

def diagonalDenormalize (g:LinePacket):LinePacket:=
  (((2*Real.pi)⁻¹:ℝ):ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 ((2*Real.pi)⁻¹) (inv_pos.mpr Real.two_pi_pos).ne') : ℝ≃L[ℝ]ℝ) g

theorem diagonalDenormalize_apply (g:LinePacket)(x:ℝ):
    diagonalDenormalize g x=(((2*Real.pi)⁻¹:ℝ):ℂ)*g ((2*Real.pi)⁻¹*x):=by
  rfl

theorem diagonalNormalize_denormalize (g:LinePacket):diagonalNormalize (diagonalDenormalize g)=g:=by
  ext x
  rw[diagonalNormalize,fractionalNormalizedPacket_apply,diagonalDenormalize_apply,div_one,
    show (2*Real.pi)⁻¹*(2*Real.pi*x)=x by field_simp]
  rw[←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ Real.two_pi_pos.ne',Complex.ofReal_one,one_mul]

theorem diagonalNormalize_fourier (g:LinePacket)(ξ:ℝ):(𝓕 (diagonalNormalize g)) ξ=angularFourier g ξ:=by
  simp[diagonalNormalize,fractionalNormalizedPacket_fourier]

theorem diagonalPartitionSymbol_smooth (s:ℝ)(j:ℕ):
    ContDiff ℝ ∞ (diagonalDyadicInverseWeight diagonalPartition 1 s j):=
  diagonalDyadicSymbol_smooth _ (diagonalWeightedCutoff_smooth _ diagonalPartition_smooth (by positivity) 1 (-s/2)) j

theorem diagonalPartitionSymbol_compact (s:ℝ)(j:ℕ):
    HasCompactSupport (diagonalDyadicInverseWeight diagonalPartition 1 s j):=
  diagonalDyadicSymbol_compact _ (diagonalWeightedCutoff_support _ diagonalPartition_support _ 1 (-s/2)) j

def diagonalFrequencyPacket (s:ℝ)(j:ℕ)(g:LinePacket):LinePacket:=
  ((diagonalPartitionSymbol_compact s j).mul_right (f':=fun ξ=>(𝓕 (diagonalNormalize g)) ξ)).toSchwartzMap
    ((diagonalPartitionSymbol_smooth s j).mul ((𝓕 (diagonalNormalize g)).smooth ⊤))

def diagonalProjectedPacket (s:ℝ)(j:ℕ)(g:LinePacket):LinePacket:=
  diagonalDenormalize (𝓕⁻ (diagonalFrequencyPacket s j g))

theorem diagonalFrequencyPacket_apply (s:ℝ)(j:ℕ)(g:LinePacket)(ξ:ℝ):
    diagonalFrequencyPacket s j g ξ=diagonalDyadicInverseWeight diagonalPartition 1 s j ξ*
      (𝓕 (diagonalNormalize g)) ξ:=rfl

theorem diagonalProjectedPacket_fourier (s:ℝ)(j:ℕ)(g:LinePacket)(ξ:ℝ):
    angularFourier (diagonalProjectedPacket s j g) ξ=
      diagonalDyadicInverseWeight diagonalPartition 1 s j ξ*angularFourier g ξ:=by
  rw[←diagonalNormalize_fourier,diagonalProjectedPacket,diagonalNormalize_denormalize,fourier_fourierInv_eq,
    diagonalFrequencyPacket_apply,diagonalNormalize_fourier]

theorem diagonalProjectedPacket_normal (s:ℝ)(j:ℕ)(g:LinePacket)(x:ℝ):
    diagonalNormalize (diagonalProjectedPacket s j g) x=
      diagonalSmoothProjection (diagonalDyadicInverseWeight diagonalPartition 1 s j) ((diagonalNormalize g).toLp 2) x:=by
  rw[diagonalProjectedPacket,diagonalNormalize_denormalize,←SchwartzMap.fourierInv_coe,diagonalSmoothProjection]
  apply Real.fourierInv_congr_ae
  unfold physicalFrequencyCutoff
  rw[SchwartzMap.toLp_fourier_eq]
  filter_upwards[SchwartzMap.coeFn_toLp (𝓕 (diagonalNormalize g)) (by norm_num:(2:ℝ≥0∞)≠0) volume] with ξ hξ
  rw[diagonalFrequencyPacket_apply,hξ]
end
end R532
