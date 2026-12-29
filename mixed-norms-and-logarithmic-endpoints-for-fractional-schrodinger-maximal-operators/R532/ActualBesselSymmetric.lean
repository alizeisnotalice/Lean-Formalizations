module
public import R532.ActualBesselPhysical

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualJapanese_even (x:ℝ):actualJapanese (-x)=actualJapanese x:=by
  unfold actualJapanese
  rw [neg_sq]

theorem actualLogLevel_even (j:ℕ)(x:ℝ):actualLogLevel j (-x)=actualLogLevel j x:=by
  induction j with
  | zero=>exact actualJapanese_even x
  | succ j ih=>change actualLogStep (actualLogLevel j (-x))=actualLogStep (actualLogLevel j x);rw [ih]

theorem actualLogWeight_even (γ κ τ x:ℝ):
    actualLogWeight γ κ τ (-x)=actualLogWeight γ κ τ x:=by
  unfold actualLogWeight
  simp_rw [actualLogLevel_even]

theorem actualBesselPhysicalIntegrand_continuous (s γ κ τ r:ℝ):Continuous (actualBesselPhysicalIntegrand s γ κ τ r):=by
  unfold actualBesselPhysicalIntegrand actualPhaseExp
  have hJ:Continuous (fun ξ=>actualJapanese ξ ^ (-s)):=
    (actualJapanese_smooth.rpow_const_of_ne (fun x=>(zero_lt_one.trans_le (actualJapanese_ge_one x)).ne')).continuous
  exact (Complex.continuous_ofReal.comp (hJ.div (actualLogWeight_smooth γ κ τ).continuous
      (fun x=>(actualLogWeight_pos γ κ τ x).ne'))).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))

theorem actualBesselPhysicalIntegrand_conj (s γ κ τ r x:ℝ):
    actualBesselPhysicalIntegrand s γ κ τ r (-x)=
      (starRingEnd ℂ) (actualBesselPhysicalIntegrand s γ κ τ r x):=by
  unfold actualBesselPhysicalIntegrand actualPhaseExp
  rw [actualJapanese_even,actualLogWeight_even,map_mul,Complex.conj_ofReal,←Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I]
  congr 2
  push_cast
  ring

theorem actualBesselPhysical_symmetric (s γ κ τ r:ℝ){R:ℝ}(hR:0<R):
    (∫ξ in -R..R,actualBesselPhysicalIntegrand s γ κ τ r ξ)=
      (2:ℂ)*((∫ξ in 0..R,actualBesselPhysicalIntegrand s γ κ τ r ξ).re:ℂ):=by
  let g:=actualBesselPhysicalIntegrand s γ κ τ r
  have hg:=actualBesselPhysicalIntegrand_continuous s γ κ τ r
  have hN:(∫ξ in -R..0,g ξ)=(starRingEnd ℂ) (∫ξ in 0..R,g ξ):=by
    rw [show (0:ℝ)= -0 by simp,←intervalIntegral.integral_comp_neg]
    simp only [neg_zero]
    dsimp only [g]
    simp_rw [actualBesselPhysicalIntegrand_conj]
    simp_rw [intervalIntegral.integral_of_le hR.le]
    exact integral_conj
  change (∫ξ in -R..R,g ξ)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (-R) 0)
    (hg.intervalIntegrable 0 R),hN]
  let z:=∫ξ in 0..R,g ξ
  change (starRingEnd ℂ) z+z=2*(z.re:ℂ)
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

/-- The exact symmetric inverse Fourier normalization at positive
spatial distance; the imaginary part cancels by the actual even
amplitude, not by replacing the kernel definition. -/
theorem actualBesselPhysical_symmetric_limit {s:ℝ}(hs:0<s)(hs1:s<1)(γ κ τ:ℝ)
    {r:ℝ}(hr:0<r)(hr1:r≤1):
    Tendsto (fun R:ℝ=>((∫ξ in -R..R,actualBesselPhysicalIntegrand s γ κ τ r ξ)/(2*(Real.pi:ℂ))))
      atTop (𝓝 (actualBesselKernel0 s γ κ τ r:ℂ)):=by
  let N:=1/r
  have hN:1≤N:=(le_div_iff₀ hr).2 (by simpa using hr1)
  have hNr:1/N=r:=by dsimp[N];field_simp
  have H:=actualBesselPhysical_limit hs hs1 γ κ τ hN
  rw [hNr] at H
  have hI:actualImproperPositiveRay (actualBesselPhysicalIntegrand s γ κ τ r)=
      (((N^(s-1)*actualLogWeight γ κ τ N:ℝ):ℂ)⁻¹)*actualBesselNormalizedIntegral s γ κ τ N:=H.limUnder_eq
  have H':Tendsto (fun R:ℝ=>∫ξ in 0..R,actualBesselPhysicalIntegrand s γ κ τ r ξ) atTop
      (𝓝 (actualImproperPositiveRay (actualBesselPhysicalIntegrand s γ κ τ r))):=by rwa [hI]
  have hT: Tendsto (fun R:ℝ=>(∫ξ in 0..R,actualBesselPhysicalIntegrand s γ κ τ r ξ).re/Real.pi)
      atTop (𝓝 (actualBesselKernel0 s γ κ τ r)):=
    (Complex.continuous_re.continuousAt.tendsto.comp H').div_const _
  have hZ:=Complex.continuous_ofReal.continuousAt.tendsto.comp hT
  apply hZ.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  change (((∫ξ in 0..R,actualBesselPhysicalIntegrand s γ κ τ r ξ).re/Real.pi:ℝ):ℂ)=_
  rw [actualBesselPhysical_symmetric s γ κ τ r hR,Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

end
end R532
