module
public import R532.ActualKernelTruncatedLow

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualFarLowRay_cosine_point (α s γ κ τ t r x:ℝ):
    actualFarLowRay α 1 s γ κ τ t r x+actualFarLowRay α (-1) s γ κ τ t r x=
      2*(actualFarLowWave α s γ κ τ t x*(Real.cos (r*x):ℂ)):=by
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

theorem actualTruncatedLow_pair {α:ℝ}(hα:0<α)(s γ κ τ t r:ℝ)
    (χ:ℝ→ℝ)(hχ:Continuous χ){M S:ℝ}(hM:0<M)(hS:0<S)(hχS:∀x:ℝ,S < |x| →χ x=0):
    (∫x in 0..M*(S+1),(actualTruncation χ M x:ℂ)*actualFarLowRay α 1 s γ κ τ t r x)+
    (∫x in 0..M*(S+1),(actualTruncation χ M x:ℂ)*actualFarLowRay α (-1) s γ κ τ t r x)=
      2*(∫x in (0:ℝ)..4,(actualTruncation χ M x:ℂ)*actualFarLowWave α s γ κ τ t x*(Real.cos (r*x):ℂ)):=by
  let b:=M*(S+1)
  let A:=fun x:ℝ=>(actualTruncation χ M x:ℂ)
  let F:=fun x:ℝ=>A x*actualFarLowWave α s γ κ τ t x*(Real.cos (r*x):ℂ)
  have hA:Continuous A:=Complex.continuous_ofReal.comp (hχ.comp (continuous_id.div_const _))
  have hF:Continuous F:=(hA.mul (actualFarLowWave_continuous hα s γ κ τ t)).mul
    (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hFzero(x:ℝ)(hx:4<x):F x=0:=by
    have H:actualFarLow s γ κ τ x=0:=(actualFarLow_zero_jet (show 3<x by linarith)).1
    simp [F,actualFarLowWave,H]
  have hFzero'(x:ℝ)(hx:b<x):F x=0:=by
    have H:S<x/M:=(lt_div_iff₀ hM).2 (by dsimp[b] at hx;nlinarith)
    have H0:actualTruncation χ M x=0:=hχS _ (H.trans_le (le_abs_self _))
    simp [F,A,H0]
  have hE:(∫x in 0..b,F x)=∫x in (0:ℝ)..4,F x:=by
    rcases le_total 4 b with hb|hb
    · have H:(∫x in (4:ℝ)..b,F x)=0:=by
        rw [intervalIntegral.integral_of_le hb]
        exact setIntegral_eq_zero_of_forall_eq_zero (fun x hx=>hFzero x hx.1)
      rw [←intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 4) (hF.intervalIntegrable 4 b),H,add_zero]
    · have H:(∫x in b..4,F x)=0:=by
        rw [intervalIntegral.integral_of_le hb]
        exact setIntegral_eq_zero_of_forall_eq_zero (fun x hx=>hFzero' x hx.1)
      rw [←intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 b) (hF.intervalIntegrable b 4),H,add_zero]
  change (∫x in 0..b,A x*actualFarLowRay α 1 s γ κ τ t r x)+
    (∫x in 0..b,A x*actualFarLowRay α (-1) s γ κ τ t r x)=2*(∫x in 0..4,F x)
  have H1:IntervalIntegrable (fun x=>A x*actualFarLowRay α 1 s γ κ τ t r x) volume 0 b:=(hA.mul (actualFarLowRay_continuous hα 1 s γ κ τ t r)).intervalIntegrable _ _
  have H2:IntervalIntegrable (fun x=>A x*actualFarLowRay α (-1) s γ κ τ t r x) volume 0 b:=(hA.mul (actualFarLowRay_continuous hα (-1) s γ κ τ t r)).intervalIntegrable _ _
  rw [←intervalIntegral.integral_add H1 H2,←hE,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [←mul_add,actualFarLowRay_cosine_point]
  unfold F
  ring

theorem actualTruncatedFar_ray_split {α:ℝ}(hα:0<α)(s γ κ τ t r δ:ℝ)
    (χ:ℝ→ℝ)(hχ:Continuous χ){M S:ℝ}(hM:0<M)(hS:0<S):
    (actualLogWeight γ κ τ 1:ℂ)*
      (∫x in 0..M*(S+1),(actualTruncation χ M x:ℂ)*actualFractionalPhysicalRayIntegrand α δ s γ κ τ t r x)=
      (∫x in 0..M*(S+1),(actualTruncation χ M x:ℂ)*actualFarLowRay α δ s γ κ τ t r x)+
      (∫x in 0..M*(S+1),(actualTruncation χ M x:ℂ)*actualFarHighWave α δ s γ κ τ t r x):=by
  let A:=fun x:ℝ=>(actualTruncation χ M x:ℂ)
  have hA:Continuous A:=Complex.continuous_ofReal.comp (hχ.comp (continuous_id.div_const _))
  have H1:IntervalIntegrable (fun x=>(actualTruncation χ M x:ℂ)*actualFarLowRay α δ s γ κ τ t r x) volume 0 (M*(S+1)):=(hA.mul (actualFarLowRay_continuous hα δ s γ κ τ t r)).intervalIntegrable _ _
  have H2:IntervalIntegrable (fun x=>(actualTruncation χ M x:ℂ)*actualFarHighWave α δ s γ κ τ t r x) volume 0 (M*(S+1)):=(hA.mul (actualFarHighWave_continuous hα δ s γ κ τ t r)).intervalIntegrable _ _
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add H1 H2]
  apply intervalIntegral.integral_congr
  intro x hx
  have hx0:0≤x:=(show x∈Icc 0 (M*(S+1)) from by simpa [uIcc_of_le (show (0:ℝ)≤M*(S+1) by positivity)] using hx).1
  dsimp only
  rw [←mul_add,actualFarRay_split α δ s γ κ τ t r hx0]
  ring

/-- Uniform far decay for genuine symmetric smooth low-pass cutoffs as
the cutoff increases; the enclosing support radius can be S+1 without
altering the multiplier. -/
theorem actual_kernel_smooth_far {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(γ κ τ:ℝ)
    (χ:ℝ→ℝ)(hχ:ContDiff ℝ ∞ χ)(hEven:∀x,χ (-x)=χ x){S:ℝ}(hS:0<S)
    (hχS:∀x:ℝ,S < |x| →χ x=0):
    ∃C:ℝ,0<C∧∀M≥1,∀t:ℝ,|t| ≤1→∀x:ℝ,1≤|x| →
      ‖actualSmoothTruncatedKernel χ (S+1) M α s γ κ τ t x‖≤C*|x|^(-1-α):=by
  obtain ⟨A,hA,hLow⟩:=actualTruncatedLow_cosine hα hα1 s γ κ τ χ hχ hS hχS
  obtain ⟨B,hB,hHigh⟩:=actualTruncatedFarHigh_bound hα hα1 hs γ κ τ χ hχ hS hχS
  let W:=actualLogWeight γ κ τ 1
  have hW:0<W:=actualLogWeight_pos γ κ τ 1
  let C:=(A+B)/(Real.pi*W)
  refine ⟨C,by dsimp[C];positivity,fun M hM t ht x hx=>?_⟩
  let r:=|x|
  have hr:1≤r:=hx
  have hr0:0<r:=zero_lt_one.trans_le hr
  have hM0:0<M:=zero_lt_one.trans_le hM
  have hS1:0<S+1:=by positivity
  let K:=actualSmoothTruncatedKernel χ (S+1) M α s γ κ τ t r
  have hX:actualSmoothTruncatedKernel χ (S+1) M α s γ κ τ t x=K:=by
    rcases le_total 0 x with h|h
    · simp [K,r,abs_of_nonneg h]
    · simp [K,r,abs_of_nonpos h,actualSmoothTruncatedKernel_even hα χ hχ.continuous hEven hS1 hM0]
  rw [hX]
  let L (δ:ℝ):ℂ:=∫y in 0..M*(S+1),(actualTruncation χ M y:ℂ)*actualFarLowRay α δ s γ κ τ t r y
  let H (δ:ℝ):ℂ:=∫y in 0..M*(S+1),(actualTruncation χ M y:ℂ)*actualFarHighWave α δ s γ κ τ t r y
  let F (δ:ℝ):ℂ:=∫y in 0..M*(S+1),(actualTruncation χ M y:ℂ)*actualFractionalPhysicalRayIntegrand α δ s γ κ τ t r y
  have hSplt:K=(F 1+F (-1))/(2*(Real.pi:ℂ)):=actualSmoothTruncatedKernel_split hα χ hχ.continuous hEven hS1 hM0 s γ κ τ t r
  have he:(W:ℂ)*(2*(Real.pi:ℂ))*K=L 1+L (-1)+H 1+H (-1):=by
    rw [hSplt]
    have h1: (W:ℂ)*F 1=L 1+H 1:=actualTruncatedFar_ray_split hα s γ κ τ t r 1 χ hχ.continuous hM0 hS
    have h2: (W:ℂ)*F (-1)=L (-1)+H (-1):=actualTruncatedFar_ray_split hα s γ κ τ t r (-1) χ hχ.continuous hM0 hS
    have hE:(W:ℂ)*(2*(Real.pi:ℂ))*((F 1+F (-1))/(2*(Real.pi:ℂ)))=(W:ℂ)*(F 1+F (-1)):=by field_simp
    rw [hE,mul_add,h1,h2];ring
  have hNorm:=congrArg norm he
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hW,Complex.norm_ofNat,abs_of_pos Real.pi_pos] at hNorm
  have hLow':‖L 1+L (-1)‖≤2*A*r^(-1-α):=by
    rw [show L 1+L (-1)=_ from actualTruncatedLow_pair hα s γ κ τ t r χ hχ.continuous hM0 hS hχS,norm_mul,Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left (hLow M hM t ht r hr) (by norm_num)).trans_eq (by ring)
  have hHigh1:‖H 1‖≤B/r^2:=hHigh M hM 1 (Or.inl rfl) t ht r hr
  have hHigh2:‖H (-1)‖≤B/r^2:=hHigh M hM (-1) (Or.inr rfl) t ht r hr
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
