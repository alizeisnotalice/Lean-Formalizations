module
public import R532.ActualOtherEdgeOverlap
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def otherEdgeWeightedRaw (α:ℝ)(T:ℝ→ℝ)(g:ℝ→ℂ)(η:ℝ):ℂ:=
  ((actualJapanese (2*Real.pi*η)^(-(1/4):ℝ):ℝ):ℂ)*otherEdgeRaw α T g η

theorem otherEdgeAdj_square_energy (J:Finset ℤ)(hJ:∀j∈J,0≤j)(α:ℝ)(T:ℝ→ℝ)(hT:Measurable T)(g:ℝ→ℂ)(hg:Measurable g)(hI:Integrable g):
    (∑j∈J,ENNReal.ofReal ((2:ℝ)^(-(j:ℝ)/2))*(∫⁻x,‖otherEdgeAdj α (2^(j:ℝ)) T g x‖ₑ^(2:ℝ)))≤
      15*(∫⁻η,‖otherEdgeWeightedRaw α T g η‖ₑ^(2:ℝ)):=by
  let F:=fun j:ℤ=>otherEdgeFreq α ((2:ℝ)^(j:ℝ)) T g
  have hFm(j:ℤ):Measurable (F j):=
    ((otherEdgeWide_smooth.continuous.measurable.comp ((measurable_const.mul measurable_id).div_const _)).mul
      (otherEdgeRaw_measurable α T hT g hg))
  have he(j:ℤ):(∫⁻x,‖otherEdgeAdj α ((2:ℝ)^(j:ℝ)) T g x‖ₑ^(2:ℝ))=∫⁻η,‖F j η‖ₑ^(2:ℝ):=
    (otherEdgeAdj_two α _ (by positivity) T hT g hg hI).2
  simp_rw[he,←lintegral_const_mul _ ((hFm _).eNorm.pow_const (2:ℝ))]
  rw[←lintegral_finsetSum' _ (fun j _=>((hFm j).eNorm.pow_const (2:ℝ)).const_mul _ |>.aemeasurable)]
  have hWm:Measurable (otherEdgeWeightedRaw α T g):=by
    unfold otherEdgeWeightedRaw
    exact (Complex.continuous_ofReal.measurable.comp (((actualJapanese_smooth.continuous.measurable.comp
      (measurable_const.mul measurable_id)).pow_const _))).mul (otherEdgeRaw_measurable α T hT g hg)
  rw[←lintegral_const_mul _ (hWm.eNorm.pow_const (2:ℝ))]
  apply lintegral_mono
  intro η
  have hEnt:=otherEdgeWeightedOverlap J hJ (2*Real.pi*η)
  have hx:∀j:ℤ,ENNReal.ofReal ((2:ℝ)^(-(j:ℝ)/2))*‖F j η‖ₑ^(2:ℝ)=ENNReal.ofReal
      (((2:ℝ)^(-(j:ℝ)/2))*‖otherEdgeWide (2*Real.pi*η/(2^(j:ℝ)))‖^2*‖otherEdgeRaw α T g η‖^2):=by
    intro j
    rw[←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num:0≤(2:ℝ))]
    unfold F otherEdgeFreq
    rw[Real.rpow_two,norm_mul,mul_pow,←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simp_rw[hx]
  have hEq:(∑j∈J,ENNReal.ofReal (((2:ℝ)^(-(j:ℝ)/2))*‖otherEdgeWide (2*Real.pi*η/(2^(j:ℝ)))‖^2*‖otherEdgeRaw α T g η‖^2))=
      ENNReal.ofReal (∑j∈J,((2:ℝ)^(-(j:ℝ)/2))*‖otherEdgeWide (2*Real.pi*η/(2^(j:ℝ)))‖^2*‖otherEdgeRaw α T g η‖^2):=
    (ENNReal.ofReal_sum_of_nonneg (fun j hj=>by positivity)).symm
  rw[hEq,←Finset.sum_mul]
  have hJapanese:0<actualJapanese (2*Real.pi*η):=zero_lt_one.trans_le (actualJapanese_ge_one _)
  have hW:‖otherEdgeWeightedRaw α T g η‖ₑ^(2:ℝ)=ENNReal.ofReal ((actualJapanese (2*Real.pi*η))^(-(1/2):ℝ)*‖otherEdgeRaw α T g η‖^2):=by
    rw[←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num:0≤(2:ℝ))]
    unfold otherEdgeWeightedRaw
    rw[Real.rpow_two,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg hJapanese.le _),mul_pow,
      ←Real.rpow_natCast,←Real.rpow_mul hJapanese.le]
    norm_num
  rw[hW,show (15:ℝ≥0∞)=ENNReal.ofReal 15 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_right hEnt (sq_nonneg _)).trans_eq (by ring)
end
end R532
