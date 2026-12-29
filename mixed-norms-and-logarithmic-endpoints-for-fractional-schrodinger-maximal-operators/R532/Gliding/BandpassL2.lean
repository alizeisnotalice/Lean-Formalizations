module
public import R532.Gliding.BandpassDyadic

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform Finset
open scoped Classical ENNReal Topology BigOperators FourierTransform SchwartzMap ContDiff
noncomputable section

/-- Actual band-limited Fourier energy: Gram decay, pointwise positive
Bessel/log symbol, then dyadic majorization. -/
theorem glideBandpassInput_L2 {α γ κ h R S:ℝ}(hα:0<α)(hα₁:α<1)
    (hh:0<h)(hR:0<R)(hS:0<S)(hSR:S≤R)(hScale:1≤S*h)
    (I:Finset ℤ)(Z:ℤ→ℝ)(hZ:∀i,Z i∈glideJitterInterval)
    (hW:∀η, S≤ |η|→1≤actualLogWeight 0 γ κ (2*Real.pi*η)):
    ‖(glideBandpassInput I (glideJitterLocations h Z) h R S hR hS (α/2) 0 γ κ).toLp 2‖^2 ≤
      (2*glideGramConstant/(2^(1-α)-1))*h^2*(I.card:ℝ)*(4*R)^(1-α):=by
  let X:=glideJitterLocations h Z
  let F:=glideBandpassInput I X h R S hR hS (α/2) 0 γ κ
  let f:ℝ→ℝ:=fun η=>‖glideExponentialSum I X η‖^2
  obtain ⟨J,hJ,hJR,hJR'⟩:=glideDyad_choose hR hS hSR
  let M:=glideDyadScale S
  let B:ℕ→Set ℝ:=fun j=>Set.Icc (-2*M j) (2*M j)
  let A:ℕ→ℝ:=fun j=>h^2*(M j)^(-α)
  let g:=fun j η=>A j*(B j).indicator f η
  have hM(j:ℕ):0<M j:=glideDyadScale_pos hS j
  have hA(j:ℕ):0≤A j:=mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hM j).le _)
  have hB(j:ℕ):MeasurableSet (B j):=measurableSet_Icc
  have hf(j:ℕ):IntegrableOn f (B j):=IntegrableOn.of_bound
    (by unfold B;rw [Real.volume_Icc];exact ENNReal.ofReal_lt_top)
    ((glideExponentialSum_measurable I X).norm.pow_const 2).aestronglyMeasurable ((I.card:ℝ)^2)
    (ae_of_all _ (fun η=>by unfold f;rw [Real.norm_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (norm_nonneg _) (glideExponentialSum_norm I X η) _))
  have hg(j:ℕ):Integrable (g j):=((hf j).integrable_indicator (hB j)).const_mul _
  have hg₀(j:ℕ)(η:ℝ):0≤g j η:=mul_nonneg (hA j) (Set.indicator_nonneg (fun _ _=>sq_nonneg _) η)
  have hFInt:Integrable (fun η=>‖(𝓕 F) η‖^2):=
    (show MemLp ((𝓕 F:GlideSchwartz):ℝ→ℂ) (2:ℕ) volume from (𝓕 F).memLp 2 (by norm_num) volume).integrable_norm_pow (by norm_num)
  have hFourier(η:ℝ):(𝓕 F) η=
       glidePaperSymbol (-(α/2)) 0 (-γ) (-κ) η*(h:ℂ)*glideExponentialSum I X η*glideBandpass R S hR hS η:=by
    unfold F glideExponentialSum
    rw [glideBandpassInput_fourier,glideBandpassSumSpectrum_apply,neg_zero]
    ring
  have hDom(η:ℝ):‖(𝓕 F) η‖^2≤∑j∈Finset.range J,g j η:=by
    by_cases hL:|η|≤S
    · rw [hFourier,glideBandpass_zero_low hR hS hSR hL,mul_zero,norm_zero,zero_pow (by norm_num)]
      exact Finset.sum_nonneg (fun j _=>hg₀ j η)
    by_cases hU:2*R≤ |η|
    · rw [hFourier,glideBandpass_zero_high hR hS hSR hU,mul_zero,norm_zero,zero_pow (by norm_num)]
      exact Finset.sum_nonneg (fun j _=>hg₀ j η)
    have hη:0 < |η|:=hS.trans (lt_of_not_ge hL)
    have hW':1≤actualLogWeight 0 γ κ (2*Real.pi*η):=hW η (le_of_lt (lt_of_not_ge hL))
    obtain ⟨j,hj,hjη⟩:=glideDyad_cover hS J (le_of_lt (lt_of_not_ge hL)) ((lt_of_not_ge hU).trans_le hJR)
    have hBη:η∈B j:=by
      change -2*M j≤η ∧ η≤2*M j
      have H:=abs_le.mp hjη.2
      change -(2*M j)≤η ∧ η≤2*M j at H
      constructor <;> linarith [H.1,H.2]
    have hInv:‖glidePaperSymbol (-(α/2)) 0 (-γ) (-κ) η‖^2≤(M j)^(-α):=by
      rw [show -(α/2)=-α/2 by ring]
      exact (glidePaperInverse_norm_bound hα hη hW').trans (Real.rpow_le_rpow_of_nonpos (hM j) hjη.1 (by linarith))
    calc
      _ = (‖glidePaperSymbol (-(α/2)) 0 (-γ) (-κ) η‖^2*h^2)*f η*‖glideBandpass R S hR hS η‖^2:=by
        rw [hFourier];simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hh.le,mul_pow,f]
      _ ≤ ((M j)^(-α)*h^2)*f η*1:=by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hInv (sq_nonneg h)) (sq_nonneg _)) _ (sq_nonneg _) _
        · simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (glideBandpass_bound hR hS η) 2
        · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (hM j).le _) (sq_nonneg h)) (sq_nonneg _)
      _ = g j η:=by unfold g A;rw [indicator_of_mem hBη];ring
      _ ≤ _:=Finset.single_le_sum (fun k _=>hg₀ k η) hj
  rw [glideBandpassInput_L2_sq_integral]
  change (∫η,‖(𝓕 F) η‖^2)≤_
  refine (integral_mono hFInt (integrable_finsetSum _ (fun j _=>hg j)) hDom).trans ?_
  rw [integral_finsetSum _ (fun j _=>hg j)]
  have hRow(j:ℕ):(∫η,g j η)≤(2*glideGramConstant)*h^2*(I.card:ℝ)*(M j)^(1-α):=by
    unfold g
    rw [integral_const_mul,integral_indicator (hB j)]
    have hSc:1≤(2*M j)*h:=by
      refine hScale.trans ?_
      have hD:S≤M j:=by unfold M glideDyadScale;exact le_mul_of_one_le_right hS.le (one_le_pow₀ (by norm_num))
      gcongr
      linarith
    have hBess:=glideBessel_band (R:=2*M j) (mul_pos (by norm_num) (hM j)) hh hSc I Z hZ
    have he: B j=Set.Icc (-(2*M j)) (2*M j):=by unfold B;congr 1;ring
    rw [he]
    refine (mul_le_mul_of_nonneg_left hBess (hA j)).trans_eq ?_
    unfold A
    have hExp:(M j)^(-α)*M j=(M j)^(1-α):=by
      conv_lhs => rhs; rw [← Real.rpow_one (M j)]
      rw [← Real.rpow_add (hM j)];congr 1;ring
    rw [← hExp];ring
  calc
    _ ≤ ∑j∈Finset.range J,(2*glideGramConstant)*h^2*(I.card:ℝ)*(M j)^(1-α):=Finset.sum_le_sum (fun j _=>hRow j)
    _ = (2*glideGramConstant)*h^2*(I.card:ℝ)*(∑j∈Finset.range J,(M j)^(1-α)):=by rw [Finset.mul_sum]
    _ ≤ (2*glideGramConstant)*h^2*(I.card:ℝ)*((M J)^(1-α)/(2^(1-α)-1)):=mul_le_mul_of_nonneg_left (glideDyad_sum hS (sub_pos.mpr hα₁) J) (by have H:=glideGramConstant_nonneg;positivity)
    _ ≤ (2*glideGramConstant)*h^2*(I.card:ℝ)*((4*R)^(1-α)/(2^(1-α)-1)):=by
      apply mul_le_mul_of_nonneg_left _ (by have H:=glideGramConstant_nonneg;positivity)
      apply div_le_div_of_nonneg_right (Real.rpow_le_rpow (hM J).le hJR'.le (sub_nonneg.mpr hα₁.le))
      exact sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hα₁.le))
    _ = _:=by ring

end
end R532
