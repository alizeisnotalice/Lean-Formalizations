module
public import R532.ActualKernelFarLowCosine
public import R532.ActualKernelFarHighIntegral

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualFarLowRay (α δ s γ κ τ t r x:ℝ):ℂ:=
  (actualFarLow s γ κ τ x:ℂ)*actualPhaseExp (actualEnvelopePhase α (δ*r) t) x

theorem actualFarLowRay_continuous {α:ℝ}(hα:0<α)(δ s γ κ τ t r:ℝ):
    Continuous (actualFarLowRay α δ s γ κ τ t r):=by
  unfold actualFarLowRay actualPhaseExp
  exact (Complex.continuous_ofReal.comp (actualFarLow_smooth s γ κ τ).continuous).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (actualEnvelopePhase_continuous hα (δ*r) t)).mul continuous_const))

theorem actualFarLowRay_constant_integral {α:ℝ}(hα:0<α)(δ s γ κ τ t r:ℝ){R:ℝ}(hR:4≤R):
    (∫x in 0..R,actualFarLowRay α δ s γ κ τ t r x)=
       ∫x in (0:ℝ)..4,actualFarLowRay α δ s γ κ τ t r x:=by
  let g:=actualFarLowRay α δ s γ κ τ t r
  have hg:Continuous g:=actualFarLowRay_continuous hα δ s γ κ τ t r
  have H:(∫x in (4:ℝ)..R,g x)=0:=by
    rw [intervalIntegral.integral_of_le hR]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hx4:4<x:=hx.1
    have H:actualFarLow s γ κ τ x=0:=(actualFarLow_zero_jet (show 3<x by linarith)).1
    simp [g,actualFarLowRay,H]
  change (∫x in 0..R,g x)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 4) (hg.intervalIntegrable 4 R),H,add_zero]

theorem actualFarLowRay_cosine_pair {α:ℝ}(hα:0<α)(s γ κ τ t r:ℝ):
    (∫x in (0:ℝ)..4,actualFarLowRay α 1 s γ κ τ t r x)+
      (∫x in (0:ℝ)..4,actualFarLowRay α (-1) s γ κ τ t r x)=
      2*(∫x in (0:ℝ)..4,actualFarLowWave α s γ κ τ t x*(Real.cos (r*x):ℂ)):=by
  rw [←intervalIntegral.integral_add
      ((actualFarLowRay_continuous hα 1 s γ κ τ t r).intervalIntegrable _ _)
      ((actualFarLowRay_continuous hα (-1) s γ κ τ t r).intervalIntegrable _ _),
      ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  unfold actualFarLowRay actualFarLowWave actualPhaseExp actualEnvelopePhase
  dsimp only
  have H(δ:ℝ):(((δ*r*x+t*x^α:ℝ):ℂ)*Complex.I)=
    ((δ*r*x:ℝ):ℂ)*Complex.I+((t*x^α:ℝ):ℂ)*Complex.I:=by push_cast;ring
  rw [H 1,H (-1),Complex.exp_add,Complex.exp_add]
  have h1:(1*r*x:ℝ)=r*x:=by ring
  have h2:(-1*r*x:ℝ)=-(r*x):=by ring
  rw [h1,h2,Complex.ofReal_neg]
  have hCos:Complex.exp (((r*x:ℝ):ℂ)*Complex.I)+
      Complex.exp (-((r*x:ℝ):ℂ)*Complex.I)=2*(Real.cos (r*x):ℂ):=by
    rw [←Complex.two_cos,Complex.ofReal_cos]
  linear_combination (actualFarLow s γ κ τ x:ℂ)*Complex.exp (((t*x^α:ℝ):ℂ)*Complex.I)*hCos

theorem actualFarRay_split (α δ s γ κ τ t r:ℝ){x:ℝ}(hx:0≤x):
    actualFarLowRay α δ s γ κ τ t r x+actualFarHighWave α δ s γ κ τ t r x=
      (actualLogWeight γ κ τ 1:ℂ)*actualFractionalPhysicalRayIntegrand α δ s γ κ τ t r x:=by
  unfold actualFarLowRay actualFarHighWave actualFractionalPhysicalRayIntegrand actualEnvelopePhase actualPhaseExp
  dsimp only
  rw [abs_of_nonneg hx,←add_mul,←Complex.ofReal_add,actualFar_split,actualPhysicalAmplitude,
    actualBesselWeight_exact s γ κ τ (show (1:ℝ)≤1 by rfl),one_mul,div_one]
  push_cast
  ring

theorem actualFarRay_actual_limit {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(γ κ τ:ℝ)
    {δ t r:ℝ}(hδ:δ=1∨δ= -1)(ht:|t| ≤ 1)(hr:1≤r):
    Tendsto (fun R:ℝ=>∫x in 0..R,actualFractionalPhysicalRayIntegrand α δ s γ κ τ t r x)
      atTop (𝓝 (actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α δ s γ κ τ t r))) := by
  -- The explicit x parameter above is the ray pole, not an integration variable.
  obtain ⟨C,hC,hFar⟩:=actualFarHigh_ray hα hα1 hs γ κ τ
  let L:=actualFarLowRay α δ s γ κ τ t r
  let H:=actualFarHighWave α δ s γ κ τ t r
  let F:=actualFractionalPhysicalRayIntegrand α δ s γ κ τ t r
  let W:ℂ:=(actualLogWeight γ κ τ 1:ℝ)
  have hW:W≠0:=Complex.ofReal_ne_zero.mpr (actualLogWeight_pos γ κ τ 1).ne'
  have hL:Continuous L:=actualFarLowRay_continuous hα δ s γ κ τ t r
  have hH:Continuous H:=actualFarHighWave_continuous hα δ s γ κ τ t r
  have hT:(Tendsto (fun R:ℝ=>∫x in 0..R,L x) atTop (𝓝 (∫x in (0:ℝ)..4,L x))):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (4:ℝ)] with R hR
    exact (actualFarLowRay_constant_integral hα δ s γ κ τ t r hR).symm
  have hE:∀R≥0,(∫x in 0..R,F x)=W⁻¹*((∫x in 0..R,L x)+(∫x in 0..R,H x)):=by
    intro R hR
    rw [←intervalIntegral.integral_add (hL.intervalIntegrable 0 R) (hH.intervalIntegrable 0 R),←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx':0≤x:=(show x∈Icc 0 R from by simpa [uIcc_of_le hR] using hx).1
    change F x=W⁻¹*(L x+H x)
    rw [actualFarRay_split α δ s γ κ τ t r hx',←mul_assoc,inv_mul_cancel₀ hW,one_mul]
  have hTf:Tendsto (fun R:ℝ=>∫x in 0..R,F x) atTop
      (𝓝 (W⁻¹*((∫x in (0:ℝ)..4,L x)+actualImproperPositiveRay H))):=by
    apply ((hT.add (hFar δ hδ t ht r hr).1).const_mul W⁻¹).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    exact (hE R hR).symm
  have hEq:actualImproperPositiveRay F=W⁻¹*((∫x in (0:ℝ)..4,L x)+actualImproperPositiveRay H):=hTf.limUnder_eq
  exact hEq.symm ▸ hTf

theorem actualFarRay_split_limit {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(γ κ τ:ℝ)
    {δ t r:ℝ}(hδ:δ=1∨δ= -1)(ht:|t| ≤ 1)(hr:1≤r):
    (actualLogWeight γ κ τ 1:ℂ)*
      actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α δ s γ κ τ t r)=
      (∫x in (0:ℝ)..4,actualFarLowRay α δ s γ κ τ t r x)+
        actualImproperPositiveRay (actualFarHighWave α δ s γ κ τ t r):=by
  obtain ⟨C,hC,hFar⟩:=actualFarHigh_ray hα hα1 hs γ κ τ
  let L:=actualFarLowRay α δ s γ κ τ t r
  let H:=actualFarHighWave α δ s γ κ τ t r
  let F:=actualFractionalPhysicalRayIntegrand α δ s γ κ τ t r
  let W:ℂ:=(actualLogWeight γ κ τ 1:ℝ)
  have hL:Continuous L:=actualFarLowRay_continuous hα δ s γ κ τ t r
  have hH:Continuous H:=actualFarHighWave_continuous hα δ s γ κ τ t r
  have hT:Tendsto (fun R:ℝ=>∫x in 0..R,L x) atTop (𝓝 (∫x in (0:ℝ)..4,L x)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (4:ℝ)] with R hR
    exact (actualFarLowRay_constant_integral hα δ s γ κ τ t r hR).symm
  have hE:Tendsto (fun R:ℝ=>W*∫x in 0..R,F x) atTop
      (𝓝 ((∫x in (0:ℝ)..4,L x)+actualImproperPositiveRay H)):=by
    apply (hT.add (hFar δ hδ t ht r hr).1).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    rw [←intervalIntegral.integral_add (hL.intervalIntegrable 0 R) (hH.intervalIntegrable 0 R),←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    exact actualFarRay_split α δ s γ κ τ t r (show x∈Icc 0 R from by simpa [uIcc_of_le hR] using hx).1
  exact tendsto_nhds_unique ((actualFarRay_actual_limit hα hα1 hs γ κ τ hδ ht hr).const_mul W) hE

/-- Literal all-time far-field decay of the same physical inverse kernel. -/
theorem actual_kernel_far_envelope {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(γ κ τ:ℝ):
    ∃C:ℝ,0<C∧∀t:ℝ,|t| ≤1→∀x:ℝ,1≤|x| →
      ‖actualFractionalKernel α s γ κ τ t x‖≤C*|x|^(-1-α):=by
  obtain ⟨A,hA,hLow⟩:=actualFarLow_cosine hα hα1 s γ κ τ
  obtain ⟨B,hB,hHigh⟩:=actualFarHigh_ray hα hα1 hs γ κ τ
  let W:=actualLogWeight γ κ τ 1
  have hW:0<W:=actualLogWeight_pos γ κ τ 1
  let C:=(A+B)/(Real.pi*W)
  refine ⟨C,by dsimp[C];positivity,fun t ht x hx=>?_⟩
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
    have h1:=actualFarRay_split_limit hα hα1 hs γ κ τ (δ:=1) (Or.inl rfl) ht hr
    have h2:=actualFarRay_split_limit hα hα1 hs γ κ τ (δ:= -1) (Or.inr rfl) ht hr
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
  have H:‖K‖*(W*(2*Real.pi))≤2*(A+B)*r^(-1-α):=by simpa only [mul_comm ‖K‖] using hTot
  apply le_of_mul_le_mul_right _ (show 0<W*(2*Real.pi) by positivity)
  calc
    _≤_:=H
    _=_:=by dsimp[C];field_simp <;> ring

end
end R532
