module
public import R532.ActualAnnularCubicOverlap

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal FourierTransform BigOperators Classical ContDiff
noncomputable section

def cubicProjection (f:LineL2)(χ:ℝ→ℂ)(j k:ℕ):ℝ→ℂ:=
    𝓕⁻ ((annularFreqCell j k).indicator (physicalFrequencyCutoff f χ))

theorem cubicProjection_measurable (f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)
    (hχD:∀ξ,‖χ ξ‖≤D)(hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)(j k:ℕ):
    Measurable (cubicProjection f χ j k):=by
  have hI:Integrable ((annularFreqCell j k).indicator (physicalFrequencyCutoff f χ)):=
    (physicalFrequencyCutoff_integrable f χ hχ D hD hχD hBand).indicator (annularFreqCell_measurable _ _)
  rw[cubicProjection,←Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hI)]
  exact (BoundedContinuousFunction.continuous _).measurable

def cubicProjectionConstant (χ:ℝ→ℂ):ℝ≥0∞:=frequencySumConstant 3*(physicalCutoffMass χ)^(3:ℝ)

theorem cubicProjectionConstant_ne_top (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hc:HasCompactSupport χ):
    cubicProjectionConstant χ≠⊤:=by
  unfold cubicProjectionConstant
  exact ENNReal.mul_ne_top (frequencySumConstant_ne_top (by norm_num))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (physicalCutoffMass_ne_top χ hχ hc))

theorem cubic_projection_real_mass (f:LineL2)(hf:MemLp (f:ℝ→ℂ) 3)(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)
    (hc:HasCompactSupport χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)(j:ℕ):
    (∀k<2^j,Integrable (fun x=>‖cubicProjection f χ j k x‖^3))∧
    (∑k∈Finset.range (2^j),∫x,‖cubicProjection f χ j k x‖^3)≤
      (cubicProjectionConstant χ).toReal*cubicInputMass f:=by
  have H:=physical_dyadic_frequency_sum f χ hχ hc D hD hχD hBand j (p:=3) (by norm_num) (by norm_num)
  have hI:=hf.integrable_norm_pow (by norm_num:3≠0)
  have hE:(∫⁻x,‖f x‖ₑ^(3:ℝ))=ENNReal.ofReal (cubicInputMass f):=by
    unfold cubicInputMass
    simp only [show (3:ℝ)=(3:ℕ) by norm_num,ENNReal.rpow_natCast]
    exact lintegral_norm_nat_pow hI
  change (∑k:Fin (2^j),∫⁻x,‖cubicProjection f χ j k x‖ₑ^(3:ℝ))≤
    cubicProjectionConstant χ*(∫⁻x,‖f x‖ₑ^(3:ℝ)) at H
  rw[hE] at H
  have hfinite:cubicProjectionConstant χ*ENNReal.ofReal (cubicInputMass f)≠⊤:=
    ENNReal.mul_ne_top (cubicProjectionConstant_ne_top χ hχ hc) ENNReal.ofReal_ne_top
  have hEach:∀k:Fin (2^j),(∫⁻x,‖cubicProjection f χ j k x‖ₑ^(3:ℝ))<⊤:=by
    intro k
    exact (Finset.single_le_sum (fun k _=>bot_le) (Finset.mem_univ k)).trans_lt
      (H.trans_lt (lt_top_iff_ne_top.mpr hfinite))
  have hF:∀k:Fin (2^j),Integrable (fun x=>‖cubicProjection f χ j k x‖^3):=by
    intro k
    have hm:=cubicProjection_measurable f χ hχ.continuous.measurable D hD hχD hBand j k
    have hLp:MemLp (cubicProjection f χ j k) 3:=
      (memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by simp) hm.aestronglyMeasurable).mpr (by simpa using hEach k)
    exact hLp.integrable_norm_pow (by norm_num)
  refine ⟨fun k hk=>hF ⟨k,hk⟩,?_⟩
  have hTo:=ENNReal.toReal_mono hfinite H
  rw[ENNReal.toReal_mul,ENNReal.toReal_ofReal (cubicInputMass_nonneg f),ENNReal.toReal_sum (fun k _=>(hEach k).ne)] at hTo
  have he(k:Fin (2^j)):(∫⁻x,‖cubicProjection f χ j k x‖ₑ^(3:ℝ)).toReal=∫x,‖cubicProjection f χ j k x‖^3:=by
    simp only [show (3:ℝ)=(3:ℕ) by norm_num,ENNReal.rpow_natCast]
    rw[lintegral_norm_nat_pow (hF k),
      ENNReal.toReal_ofReal (integral_nonneg fun x=>by positivity)]
  simp_rw[he] at hTo
  rw[←Fin.sum_univ_eq_sum_range (fun k:ℕ=>∫x,‖cubicProjection f χ j k x‖^3)]
  exact hTo

end
end R532
