module
public import R532.ActualKernelEnvelopeRay

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualEnvelopeOscillation_physical (α δ s γ κ τ t x:ℝ){N T y:ℝ}(hN:1≤N)(hy:0≤y)
    (hTval:T=t*N^α)(hX:x*N=1):
    actualEnvelopeOscillation α δ s γ κ τ N T y=
      ((N^s*actualLogWeight γ κ τ N:ℝ):ℂ)*
      actualFractionalPhysicalRayIntegrand α δ s γ κ τ t x (N*y):=by
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hJ:0<actualJapanese (N*y):=zero_lt_one.trans_le (actualJapanese_ge_one _)
  unfold actualEnvelopeOscillation actualFractionalPhysicalRayIntegrand actualPhaseExp
  rw [actualBesselWeight_exact s γ κ τ hN,Real.div_rpow hJ.le hN0.le,Real.rpow_neg hN0.le s,div_inv_eq_mul]
  dsimp only
  have hPhase:actualEnvelopePhase α δ T y=δ*x*(N*y)+t*|N*y|^α:=by
    unfold actualEnvelopePhase
    rw [abs_of_nonneg (mul_nonneg hN0.le hy),Real.mul_rpow hN0.le hy]
    rw [show δ*x*(N*y)=δ*(x*N)*y by ring,hX,hTval]
    ring
  rw [hPhase]
  push_cast
  ring

theorem actualEnvelopeOscillation_physical_rescale (α δ s γ κ τ t x:ℝ){N T R:ℝ}(hN:1≤N)(hR:0≤R)
    (hTval:T=t*N^α)(hX:x*N=1):
    (∫y in 0..R,actualEnvelopeOscillation α δ s γ κ τ N T y)=
      ((N^(s-1)*actualLogWeight γ κ τ N:ℝ):ℂ)*
      (∫ξ in 0..N*R,actualFractionalPhysicalRayIntegrand α δ s γ κ τ t x ξ):=by
  have hN0:0<N:=zero_lt_one.trans_le hN
  calc
    _ = ∫y in 0..R,((N^s*actualLogWeight γ κ τ N:ℝ):ℂ)*
        actualFractionalPhysicalRayIntegrand α δ s γ κ τ t x (N*y):=by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hR] at hy
      exact actualEnvelopeOscillation_physical α δ s γ κ τ t x hN hy.1 hTval hX
    _ = _:=by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left _ hN0.ne',mul_zero]
      simp only [Algebra.smul_def]
      rw [Real.rpow_sub hN0,Real.rpow_one]
      push_cast
      let I:ℂ:=∫ξ in 0..N*R,actualFractionalPhysicalRayIntegrand α δ s γ κ τ t x ξ
      change ((N^s:ℝ):ℂ)*(actualLogWeight γ κ τ N:ℂ)*((N:ℂ)⁻¹*I)=
        ((N^s:ℝ):ℂ)/(N:ℂ)*(actualLogWeight γ κ τ N:ℂ)*I
      ring

theorem actualEnvelopePhysicalRay_limit {α δ s ε C N T:ℝ}
    (hα:0<α)(hα1:α<1)(hδ:δ=1∨δ= -1)(hs:0<s)(hε:0<ε)(hεs:ε<s)(hC:0<C)
    (hN:1≤N)(hT:0≤T)(γ κ τ t x:ℝ)(hTval:T=t*N^α)(hX:x*N=1)
    (hBound:∀y≥1,actualBesselWeight s γ κ τ N y≤C*y^(-s+ε)):
    Tendsto (fun R:ℝ=>∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α δ s γ κ τ t x ξ) atTop
      (𝓝 ((((N^(s-1)*actualLogWeight γ κ τ N:ℝ):ℂ)⁻¹)*actualEnvelopeRay α δ s γ κ τ N T)):=by
  have hN0:0<N:=zero_lt_one.trans_le hN
  let A:ℂ:=((N^(s-1)*actualLogWeight γ κ τ N:ℝ):ℂ)
  have hA:A≠0:=Complex.ofReal_ne_zero.mpr (mul_pos (Real.rpow_pos_of_pos hN0 _) (actualLogWeight_pos γ κ τ N)).ne'
  have H:=actualEnvelopeRay_exists hα hα1 hT hδ hs hε hεs hC hN γ κ τ hBound
  have hT:Tendsto (fun R:ℝ=>R/N) atTop atTop:=by
    simpa only [div_eq_mul_inv,id_eq] using tendsto_id.atTop_mul_const (inv_pos.mpr hN0)
  apply ((H.comp hT).const_mul A⁻¹).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  change A⁻¹*(∫y in 0..R/N,actualEnvelopeOscillation α δ s γ κ τ N T y)=_
  rw [actualEnvelopeOscillation_physical_rescale α δ s γ κ τ t x hN (div_nonneg hR hN0.le) hTval hX,
    show N*(R/N)=R by field_simp]
  change A⁻¹*(A*(∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α δ s γ κ τ t x ξ))=_
  rw [←mul_assoc,inv_mul_cancel₀ hA,one_mul]

theorem actualEnvelopePhysicalKernel_exact {α s ε C N T:ℝ}
    (hα:0<α)(hα1:α<1)(hs:0<s)(hε:0<ε)(hεs:ε<s)(hC:0<C)
    (hN:1≤N)(hT:0≤T)(γ κ τ t x:ℝ)(hTval:T=t*N^α)(hX:x*N=1)
    (hBound:∀y≥1,actualBesselWeight s γ κ τ N y≤C*y^(-s+ε)):
    ((N^(s-1)*actualLogWeight γ κ τ N:ℝ):ℂ)*(2*(Real.pi:ℂ))*actualFractionalKernel α s γ κ τ t x=
      actualEnvelopeRay α 1 s γ κ τ N T+actualEnvelopeRay α (-1) s γ κ τ N T:=by
  have H(δ:ℝ)(hδ:δ=1∨δ= -1):
      actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α δ s γ κ τ t x)=
      (((N^(s-1)*actualLogWeight γ κ τ N:ℝ):ℂ)⁻¹)*actualEnvelopeRay α δ s γ κ τ N T:=
    (actualEnvelopePhysicalRay_limit hα hα1 hδ hs hε hεs hC hN hT γ κ τ t x hTval hX hBound).limUnder_eq
  unfold actualFractionalKernel
  rw [H 1 (Or.inl rfl),H (-1) (Or.inr rfl)]
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hA:((N^(s-1)*actualLogWeight γ κ τ N:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr
    (mul_pos (Real.rpow_pos_of_pos hN0 _) (actualLogWeight_pos γ κ τ N)).ne'
  field_simp [hA,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring

end
end R532
