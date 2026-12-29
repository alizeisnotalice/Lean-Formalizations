module
public import R532.ActualBlowupHighDecay

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualBlowup_nonnegative_logWeight (γ κ τ x:ℝ)(hγ:0≤γ)(hκ:0≤κ)(hτ:0≤τ):
    1≤actualLogWeight γ κ τ x:=by
  unfold actualLogWeight
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (actualLogLevel_ge_one _ _) hγ)
      (Real.one_le_rpow (actualLogLevel_ge_one _ _) hκ))
    (Real.one_le_rpow (actualLogLevel_ge_one _ _) hτ)

theorem actualBlowup_uniform_far {α slo D:ℝ}(hα:0<α)(hα1:α<1)(hslo:0<slo)(hslo1:slo≤1/2)(hD:0≤D):
    ∃C:ℝ,0<C∧∀s∈Icc slo (1/2),∀γ∈Icc 0 D,∀κ∈Icc 0 D,∀τ∈Icc 0 D,
      ∀t:ℝ,|t| ≤1→∀x:ℝ,1≤|x| →
      ‖actualFractionalKernel α s γ κ τ t x‖≤C*|x|^(-1-α):=by
  obtain ⟨A₀,hA₀,hLow₀⟩:=actualBlowup_cutoff_compact_bounds hslo1 hD
    (actualFarBump:ℝ→ℝ) actualFarBump.contDiff
  obtain ⟨M,hM,hHigh₀⟩:=actualBlowup_high_decay_bounds hslo hslo1 hD
  let A:=40*A₀*(1/α+1+1/(1-α))
  let B:=M*((1-α)⁻¹^2+5*(1-α)⁻¹^3+3*(1-α)⁻¹^4)/(slo/2+1)
  have hA:0<A:=by dsimp[A];positivity
  have hB:0<B:=by dsimp[B];positivity
  let C:=(A+B)/Real.pi
  refine ⟨C,by dsimp[C];positivity,fun s hs γ hγ κ hκ τ hτ t ht x hx=>?_⟩
  have hs0:0<s:=hslo.trans_le hs.1
  have hγ':γ∈Icc (-D) D:=⟨by linarith [hγ.1],hγ.2⟩
  have hκ':κ∈Icc (-D) D:=⟨by linarith [hκ.1],hκ.2⟩
  have hτ':τ∈Icc (-D) D:=⟨by linarith [hτ.1],hτ.2⟩
  have hLow:=actualBlowup_low_cosine hα hα1 hA₀ s γ κ τ (hLow₀ s hs γ hγ' κ hκ' τ hτ')
  have hHigh:=actualBlowup_high_ray hα hα1 hslo hM γ κ τ (hHigh₀ s hs γ hγ' κ hκ' τ hτ')
  let W:=actualLogWeight γ κ τ 1
  have hW:0<W:=actualLogWeight_pos γ κ τ 1
  have hW1:1≤W:=actualBlowup_nonnegative_logWeight γ κ τ 1 hγ.1 hκ.1 hτ.1
  let r:=|x|
  have hr:1≤r:=hx
  have hr0:0<r:=zero_lt_one.trans_le hr
  have hX:actualFractionalKernel α s γ κ τ t x=actualFractionalKernel α s γ κ τ t r:=by
    rcases le_total 0 x with h|h
    · simp [r,abs_of_nonneg h]
    · simp [r,abs_of_nonpos h,actualFractionalKernel_even]
  rw [hX]
  let K:=actualFractionalKernel α s γ κ τ t r
  let L (δ:ℝ):ℂ:=∫y in (0:ℝ)..4,actualFarLowRay α δ s γ κ τ t r y
  let H (δ:ℝ):ℂ:=actualImproperPositiveRay (actualFarHighWave α δ s γ κ τ t r)
  have he:(W:ℂ)*(2*(Real.pi:ℂ))*K=L 1+L (-1)+H 1+H (-1):=by
    unfold K actualFractionalKernel
    have h1:=actualFarRay_split_limit hα hα1 hs0 γ κ τ (δ:=1) (Or.inl rfl) ht hr
    have h2:=actualFarRay_split_limit hα hα1 hs0 γ κ τ (δ:= -1) (Or.inr rfl) ht hr
    change (W:ℂ)*actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t r)=L 1+H 1 at h1
    change (W:ℂ)*actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α (-1) s γ κ τ t r)=L (-1)+H (-1) at h2
    have HP:(2*(Real.pi:ℂ))≠0:=by positivity
    rw [show (W:ℂ)*(2*(Real.pi:ℂ))*((actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t r)+actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α (-1) s γ κ τ t r))/(2*(Real.pi:ℂ))) = (W:ℂ)*(actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t r)+actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α (-1) s γ κ τ t r)) by field_simp]
    rw [mul_add,h1,h2];ring
  have hNorm:=congrArg norm he
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hW,Complex.norm_ofNat,abs_of_pos Real.pi_pos] at hNorm
  have hLow':‖L 1+L (-1)‖≤2*A*r^(-1-α):=by
    rw [show L 1+L (-1)=_ from actualFarLowRay_cosine_pair hα s γ κ τ t r,norm_mul,Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left (hLow t ht r hr) (by norm_num)).trans_eq (by ring)
  have hHigh1:‖H 1‖≤B/r^2:=(hHigh 1 (Or.inl rfl) t ht r hr).2
  have hHigh2:‖H (-1)‖≤B/r^2:=(hHigh (-1) (Or.inr rfl) t ht r hr).2
  have hPow:r⁻¹^2≤r^(-1-α):=by
    have H:=Real.rpow_le_rpow_of_exponent_le hr (show (-2:ℝ)≤ -1-α by linarith)
    simpa only [Real.rpow_neg hr0.le,Real.rpow_two,inv_pow] using H
  have hHP:B/r^2≤B*r^(-1-α):=by
    rw [div_eq_mul_inv,←inv_pow]
    exact mul_le_mul_of_nonneg_left hPow hB.le
  have hTot:W*(2*Real.pi)*‖K‖≤2*(A+B)*r^(-1-α):=by
    rw [hNorm]
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hLow' (hHigh1.trans hHP))) (hHigh2.trans hHP))).trans_eq (by ring)
  change ‖K‖≤C*r^(-1-α)
  have hTot':(2*Real.pi)*‖K‖≤W*(2*Real.pi)*‖K‖:=by
    exact mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right hW1 (show 0≤2*Real.pi by positivity)) (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (show 0<2*Real.pi by positivity)
  calc
    ‖K‖*(2*Real.pi)=(2*Real.pi)*‖K‖:=by ring
    _≤_:=hTot'.trans hTot
    _=C*r^(-1-α)*(2*Real.pi):=by dsimp[C];field_simp <;> ring

end
end R532
