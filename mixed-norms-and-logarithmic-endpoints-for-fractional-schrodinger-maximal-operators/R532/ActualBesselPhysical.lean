module
public import R532.ActualBesselImproper

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualBesselNormalized_exists {s:ℝ}(hs:0<s)(hs1:s<1)(γ κ τ:ℝ){N:ℝ}(hN:1≤N):
    Tendsto (fun R:ℝ=>∫y in 0..R,actualBesselOscillation s γ κ τ N y) atTop
      (𝓝 (actualBesselNormalizedIntegral s γ κ τ N)):=by
  let ε:=s/2
  have hε:0<ε:=by dsimp[ε];positivity
  have hεs:ε<s:=by dsimp[ε];linarith
  obtain ⟨C,hC,hEnv⟩:=actualBesselWeight_envelope hs hε γ κ τ
  let D:=4*C*(1+(|s|+|γ|+|κ|+|τ|)/(s-ε))
  have hD:0≤D:=by dsimp[D];positivity
  exact actualImproperPositiveRay_exists _ (actualBesselOscillation_continuous s γ κ τ N) hD
    (show 0<s-ε by linarith) (fun R hR S hS=>by
      have H:=actualBesselWeight_interval_tail hs hε hεs hC γ κ τ hN hR hS
        (fun y hy=>(hEnv N hN y (zero_lt_one.trans_le hy)).2 hy)
      change ‖∫y in R..S,(actualBesselWeight s γ κ τ N y:ℂ)*actualPhaseExp id y‖≤D*R^(-(s-ε))
      rw [show -(s-ε)= -s+ε by ring]
      exact H)

def actualBesselPhysicalIntegrand (s γ κ τ r ξ:ℝ):ℂ:=
  (((actualJapanese ξ)^(-s)/actualLogWeight γ κ τ ξ:ℝ):ℂ)*
    actualPhaseExp (fun x=>r*x) ξ

def actualBesselKernel0 (s γ κ τ r:ℝ):ℝ:=
  (actualImproperPositiveRay (actualBesselPhysicalIntegrand s γ κ τ r)).re/Real.pi

theorem actualBesselOscillation_physical (s γ κ τ:ℝ){N:ℝ}(hN:1≤N)(y:ℝ):
    actualBesselOscillation s γ κ τ N y=
      ((N^s*actualLogWeight γ κ τ N:ℝ):ℂ)*actualBesselPhysicalIntegrand s γ κ τ (1/N) (N*y):=by
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hJ:0<actualJapanese (N*y):=zero_lt_one.trans_le (actualJapanese_ge_one _)
  unfold actualBesselOscillation actualBesselPhysicalIntegrand actualPhaseExp
  rw [actualBesselWeight_exact s γ κ τ hN,Real.div_rpow hJ.le hN0.le,
    Real.rpow_neg hN0.le s,div_inv_eq_mul]
  have hPhase:1/N*(N*y)=y:=by field_simp
  rw [show (fun x:ℝ=>1/N*x) (N*y)=y from hPhase]
  change (((actualJapanese (N*y)^(-s)*N^s*(actualLogWeight γ κ τ N/actualLogWeight γ κ τ (N*y)):ℝ):ℂ)*
    Complex.exp ((y:ℂ)*Complex.I))=_
  push_cast
  ring

theorem actualBesselPhysical_rescale (s γ κ τ:ℝ){N:ℝ}(hN:1≤N)(R:ℝ):
    (∫y in 0..R,actualBesselOscillation s γ κ τ N y)=
      ((N^(s-1)*actualLogWeight γ κ τ N:ℝ):ℂ)*
        (∫ξ in 0..N*R,actualBesselPhysicalIntegrand s γ κ τ (1/N) ξ):=by
  have hN0:0<N:=zero_lt_one.trans_le hN
  simp_rw [actualBesselOscillation_physical s γ κ τ hN]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left _ hN0.ne',mul_zero]
  simp only [Algebra.smul_def]
  rw [Real.rpow_sub hN0,Real.rpow_one]
  push_cast
  let I:ℂ:=∫ξ in 0..N*R,actualBesselPhysicalIntegrand s γ κ τ (1/N) ξ
  change ((N^s:ℝ):ℂ)*((actualLogWeight γ κ τ N:ℝ):ℂ)*((N:ℂ)⁻¹*I)=
    ((N^s:ℝ):ℂ)/(N:ℂ)*((actualLogWeight γ κ τ N:ℝ):ℂ)*I
  -- Explicit coercions keep the integral as one common factor.
  ring

theorem actualBesselPhysical_limit {s:ℝ}(hs:0<s)(hs1:s<1)(γ κ τ:ℝ){N:ℝ}(hN:1≤N):
    Tendsto (fun R:ℝ=>∫ξ in 0..R,actualBesselPhysicalIntegrand s γ κ τ (1/N) ξ) atTop
      (𝓝 ((((N^(s-1)*actualLogWeight γ κ τ N:ℝ):ℂ)⁻¹)*actualBesselNormalizedIntegral s γ κ τ N)):=by
  have hN0:0<N:=zero_lt_one.trans_le hN
  let A:ℂ:=((N^(s-1)*actualLogWeight γ κ τ N:ℝ):ℂ)
  have hA:A≠0:=by
    apply Complex.ofReal_ne_zero.mpr
    exact (mul_pos (Real.rpow_pos_of_pos hN0 _) (actualLogWeight_pos γ κ τ N)).ne'
  have H:=actualBesselNormalized_exists hs hs1 γ κ τ hN
  have hT:Tendsto (fun R:ℝ=>R/N) atTop atTop:=by
    simpa only [div_eq_mul_inv,id_eq] using tendsto_id.atTop_mul_const (inv_pos.mpr hN0)
  have H':=((H.comp hT).const_mul A⁻¹)
  apply H'.congr'
  apply Eventually.of_forall
  intro R
  change A⁻¹*(∫y in 0..R/N,actualBesselOscillation s γ κ τ N y)=_
  rw [actualBesselPhysical_rescale s γ κ τ hN,show N*(R/N)=R by field_simp]
  change A⁻¹*(A*(∫ξ in 0..R,actualBesselPhysicalIntegrand s γ κ τ (1/N) ξ))=_
  rw [←mul_assoc,inv_mul_cancel₀ hA,one_mul]

theorem actualBesselPhysical_exact {s:ℝ}(hs:0<s)(hs1:s<1)(γ κ τ:ℝ){N:ℝ}(hN:1≤N):
    (N^(s-1)*actualLogWeight γ κ τ N)*actualBesselKernel0 s γ κ τ (1/N)=
      (actualBesselNormalizedIntegral s γ κ τ N).re/Real.pi:=by
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hA:0<N^(s-1)*actualLogWeight γ κ τ N:=
    mul_pos (Real.rpow_pos_of_pos hN0 _) (actualLogWeight_pos γ κ τ N)
  have H:actualImproperPositiveRay (actualBesselPhysicalIntegrand s γ κ τ (1/N))=
      (((N^(s-1)*actualLogWeight γ κ τ N:ℝ):ℂ)⁻¹)*actualBesselNormalizedIntegral s γ κ τ N:=
    (actualBesselPhysical_limit hs hs1 γ κ τ hN).limUnder_eq
  unfold actualBesselKernel0
  rw [H,←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  field_simp [hA.ne',(actualLogWeight_pos γ κ τ N).ne']

/-- Actual original Bessel coefficient, normalized by r^{1-s}W(1/r).
The actual improper kernel is established above, with no placeholder
operator or asserted convergence premise. -/
theorem actual_bessel_kernel_asymptotic {s:ℝ}(hs:0<s)(hs1:s<1)(γ κ τ:ℝ):
    Tendsto (fun r:ℝ=>r^(1-s)*actualLogWeight γ κ τ (1/r)*actualBesselKernel0 s γ κ τ r)
      (𝓝[>] 0) (𝓝 (Real.Gamma (1-s)*Real.sin (Real.pi*s/2)/Real.pi)):=by
  have H:Tendsto (fun N:ℝ=>(actualBesselNormalizedIntegral s γ κ τ N).re/Real.pi) atTop
      (𝓝 (Real.Gamma (1-s)*Real.sin (Real.pi*s/2)/Real.pi)):=by
    have H':=Complex.continuous_re.continuousAt.tendsto.comp (actual_bessel_normalized_limit hs hs1 γ κ τ)
    rw [actualGammaOscConstant_real] at H'
    exact H'.div_const _
  have hN:Tendsto (fun r:ℝ=>1/r) (𝓝[>] 0) atTop:=by simpa only [one_div] using tendsto_inv_nhdsGT_zero
  apply (H.comp hN).congr'
  filter_upwards [hN.eventually (eventually_ge_atTop (1:ℝ)),self_mem_nhdsWithin] with r hr hr0
  have hr':0<r:=hr0
  have hE:=actualBesselPhysical_exact hs hs1 γ κ τ hr
  rw [show 1/(1/r)=r by field_simp] at hE
  rw [one_div,←Real.rpow_neg_eq_inv_rpow,show -(s-1)=1-s by ring] at hE
  simpa only [Function.comp_def,one_div] using hE.symm

end
end R532
