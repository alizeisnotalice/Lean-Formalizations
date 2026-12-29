module
public import R532.ActualAnnularCubicPieceScale

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal FourierTransform ContDiff
noncomputable section
variable {E:Set ℝ}

theorem physicalScaledVector_norm (f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (j k:ℕ)(S:ℝ)(hS:0<S):
    ‖physicalScaledVector f χ hχ D hD hχD j k S hS‖≤S^(-1/2:ℝ)*D*‖f‖:=by
  have H:‖physicalScaledVector f χ hχ D hD hχD j k S hS‖^2=
    S⁻¹*(∫ξ in annularFreqCell j k,‖physicalFrequencyCutoff f χ ξ‖^2):=
      scaledFreqVector_energy _ _ _ _ _ _ _ hS
  have H1: (∫ξ in annularFreqCell j k,‖physicalFrequencyCutoff f χ ξ‖^2)≤D^2*‖f‖^2:=by
    have hI:Integrable (fun ξ=>‖physicalFrequencyCutoff f χ ξ‖^2):=
      (physicalFrequencyCutoff_mem f χ hχ D hD hχD).integrable_norm_pow (by norm_num)
    calc
      _≤∫ξ,‖physicalFrequencyCutoff f χ ξ‖^2:=integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun ξ=>sq_nonneg _) hI
      _≤∫ξ,D^2*‖(𝓕 f:LineL2) ξ‖^2:=by
        apply integral_mono hI (((Lp.memLp (𝓕 f:LineL2)).integrable_norm_pow (by norm_num:2≠0)).const_mul _)
        intro ξ
        dsimp only;rw[physicalFrequencyCutoff,norm_mul,mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hχD ξ) 2) (sq_nonneg _)
      _=_:=by rw[integral_const_mul,←frequencyL2_norm_sq,Lp.norm_fourier_eq]
  have H2:‖physicalScaledVector f χ hχ D hD hχD j k S hS‖^2≤S⁻¹*(D^2*‖f‖^2):=
    H.trans_le (mul_le_mul_of_nonneg_left H1 (inv_nonneg.mpr hS.le))
  have he:(S^(-1/2:ℝ)*D*‖f‖)^2=S⁻¹*(D^2*‖f‖^2):=by
    rw[mul_pow,mul_pow,←Real.rpow_mul_natCast hS.le]
    norm_num [Real.rpow_neg_one];ring
  rw[←he] at H2
  exact le_of_sq_le_sq H2 (by positivity)

def cubicRetainFactor (C:ℕ→ℝ):ℝ:=2+2*max 1 (C 1)

def cubicRetainedInput (C:ℕ→ℝ)(f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (j k:ℕ)(S:ℝ)(hS:0<S)(X R:ℝ):LineL2:=
  actualSpatialRetain (physicalScaledVector f χ hχ D hD hχD j k S hS) (X/S) (cubicRetainFactor C*(R/S^2))

theorem cubicRetained_power (C:ℕ→ℝ)(f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (j k:ℕ)(S:ℝ)(hS:0<S)(hW:S*annularFreqWidth j≤1)(X R p:ℝ)(hp:0<p):
    (∫y,‖cubicRetainedInput C f χ hχ D hD hχD j k S hS X R y‖^p)=
      S⁻¹*(∫y in actualSpatialWindow X (cubicRetainFactor C*(R/S)),‖cubicProjection f χ j k y‖^p):=by
  unfold cubicRetainedInput physicalScaledVector
  have he:cubicRetainFactor C*(R/S^2)= (cubicRetainFactor C*(R/S))/S:=by field_simp[hS.ne'] <;> ring
  rw[he]
  apply scaled_retain_power _ _ _ _ _ _ _ hS rfl _ _ _ _ hp
  rwa[annularFreqCell_width]

theorem cubicRetained_mem3 (C:ℕ→ℝ)(f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (j k:ℕ)(S:ℝ)(hS:0<S)(hW:S*annularFreqWidth j≤1)(X R:ℝ)
    (hI:Integrable (fun y=>‖cubicProjection f χ j k y‖^3)):
    MemLp (cubicRetainedInput C f χ hχ D hD hχD j k S hS X R:ℝ→ℂ) 3:=by
  let H:=physicalScaledVector f χ hχ D hD hχD j k S hS
  let F:=fun y=>‖cubicProjection f χ j k y‖^3
  let W:=actualSpatialWindow X (cubicRetainFactor C*(R/S))
  have hI':Integrable (fun y=>W.indicator F (S*y)):=
    (integrable_comp_mul_left_iff ((W.indicator F)) hS.ne').mpr (hI.indicator (actualSpatialWindow_measurable _ _))
  have he:cubicRetainFactor C*(R/S^2)= (cubicRetainFactor C*(R/S))/S:=by field_simp[hS.ne'] <;> ring
  have hInv:=scaledFreqVector_inverse_ae (physicalFrequencyCutoff f χ)
    (hχ.mul (Lp.stronglyMeasurable (𝓕 f:LineL2)).measurable)
    (physicalFrequencyCutoff_mem f χ hχ D hD hχD)
    (annularFreqLeft j k) (annularFreqLeft j (k+1)) (annularFreqCenter j k) S hS rfl
    (by rwa[annularFreqCell_width])
  have hA: (fun y=>‖cubicRetainedInput C f χ hχ D hD hχD j k S hS X R y‖^3)=ᵐ[volume]
      fun y=>W.indicator F (S*y):=by
    filter_upwards[actualSpatialRetain_ae H (X/S) (cubicRetainFactor C*(R/S^2)),hInv] with y hy hIy
    change (𝓕⁻ H:LineL2) y=_ at hIy
    change actualSpatialRetain H (X/S) (cubicRetainFactor C*(R/S^2)) y=_ at hy
    change ‖actualSpatialRetain H (X/S) (cubicRetainFactor C*(R/S^2)) y‖^3=_
    rw[hy,he]
    by_cases H':y∈actualSpatialWindow (X/S) ((cubicRetainFactor C*(R/S))/S)
    · rw[indicator_of_mem H',indicator_of_mem ((scaled_window_eq hS X _ y).mp H'),hIy,norm_mul,linePhase_norm,one_mul]
      rfl
    · rw[indicator_of_notMem H',indicator_of_notMem (fun h=>H' ((scaled_window_eq hS X _ y).mpr h)),norm_zero]
      norm_num
  have hpow:Integrable (fun y=>‖cubicRetainedInput C f χ hχ D hD hχD j k S hS X R y‖^3):=hI'.congr hA.symm
  apply (integrable_norm_rpow_iff (Lp.aestronglyMeasurable _) (p:=3) (by norm_num) (by simp)).mp
  simpa [Real.rpow_natCast] using hpow

end
end R532
