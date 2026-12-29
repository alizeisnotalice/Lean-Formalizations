module
public import R532.ActualKernelNearPrimitive
public import R532.ActualKernelAwayEnvelope

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

/-- Literal even fixed smooth low-pass Fourier cutoff; the cutoff radius
is M*S and the multiplier has profile χ(ξ/M). -/
def actualSmoothTruncatedKernel (χ:ℝ→ℝ)(S M α s γ κ τ t r:ℝ):ℂ:=
  (∫ξ in -(M*S)..M*S,(χ (ξ/M):ℂ)*actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t r ξ)/
    (2*(Real.pi:ℂ))

theorem actualSmoothTruncatedKernel_split {α:ℝ}(hα:0<α)(χ:ℝ→ℝ)(hχ:Continuous χ)
    (hEven:∀x,χ (-x)=χ x){S M:ℝ}(hS:0<S)(hM:0<M)(s γ κ τ t r:ℝ):
    actualSmoothTruncatedKernel χ S M α s γ κ τ t r=
      ((∫ξ in 0..M*S,(χ (ξ/M):ℂ)*actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t r ξ)+
       (∫ξ in 0..M*S,(χ (ξ/M):ℂ)*actualFractionalPhysicalRayIntegrand α (-1) s γ κ τ t r ξ))/
        (2*(Real.pi:ℂ)):=by
  let L:=fun ξ:ℝ=>(χ (ξ/M):ℂ)
  have hL:Continuous L:=Complex.continuous_ofReal.comp (hχ.comp (continuous_id.div_const _))
  let g:=fun ξ:ℝ=>L ξ*actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t r ξ
  have hg:Continuous g:=hL.mul (actualFractionalPhysicalRay_continuous hα 1 s γ κ τ t r)
  have hR:0<M*S:=mul_pos hM hS
  have hNeg:(∫ξ in -(M*S)..0,g ξ)=
      (∫ξ in 0..M*S,L ξ*actualFractionalPhysicalRayIntegrand α (-1) s γ κ τ t r ξ):=by
    rw [show (0:ℝ)= -0 by simp,←intervalIntegral.integral_comp_neg]
    simp only [neg_zero]
    apply intervalIntegral.integral_congr
    intro ξ hξ
    unfold g L
    dsimp only
    rw [neg_div,hEven,actualFractionalPhysicalRayIntegrand,actualFractionalPhysicalRayIntegrand,
      actualJapanese_even,actualLogWeight_even]
    unfold actualPhaseExp
    dsimp only
    rw [abs_neg]
    congr 2
    push_cast;ring
  unfold actualSmoothTruncatedKernel
  change (∫ξ in -(M*S)..M*S,g ξ)/(2*(Real.pi:ℂ))=_
  rw [←intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (-(M*S)) 0) (hg.intervalIntegrable 0 (M*S)),
    hNeg,add_comm]

theorem actualSmoothTruncatedKernel_even {α:ℝ}(hα:0<α)(χ:ℝ→ℝ)(hχ:Continuous χ)
    (hEven:∀x,χ (-x)=χ x){S M:ℝ}(hS:0<S)(hM:0<M)(s γ κ τ t r:ℝ):
    actualSmoothTruncatedKernel χ S M α s γ κ τ t (-r)=
      actualSmoothTruncatedKernel χ S M α s γ κ τ t r:=by
  rw [actualSmoothTruncatedKernel_split hα χ hχ hEven hS hM,
    actualSmoothTruncatedKernel_split hα χ hχ hEven hS hM]
  have H(δ:ℝ):actualFractionalPhysicalRayIntegrand α δ s γ κ τ t (-r)=
    actualFractionalPhysicalRayIntegrand α (-δ) s γ κ τ t r:=funext (fun ξ=>actualFractionalPhysicalRay_xneg α s γ κ τ t r ξ δ)
  rw [H 1,H (-1),neg_neg,add_comm]

theorem actualSmoothCutoff_variation (χ:ℝ→ℝ)(hχ:ContDiff ℝ 1 χ){M S:ℝ}(hM:0<M):
    (∫ξ in 0..M*S,‖(((deriv χ (ξ/M))/M:ℝ):ℂ)‖)=∫u in 0..S,|deriv χ u|:=by
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hM]
  have H:(∫ξ in 0..M*S,|deriv χ (ξ/M)|/M)=
      M⁻¹*(∫ξ in 0..M*S,|deriv χ (M⁻¹*ξ)|):=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro ξ hξ
    dsimp only
    rw [show M⁻¹*ξ=ξ/M by ring]
    ring
  rw [H,intervalIntegral.integral_comp_mul_left (fun x:ℝ=>|deriv χ x|) (inv_ne_zero hM.ne'),mul_zero,
    show M⁻¹*(M*S)=S by field_simp]
  simp only [smul_eq_mul,inv_inv]
  field_simp

theorem actualSmoothCutoff_weighted_primitive (V:ℝ→ℂ)(hV:Continuous V)
    (χ:ℝ→ℝ)(hχ:ContDiff ℝ 1 χ){M S P:ℝ}(hM:0<M)(hS:0<S)(hP:0≤P)
    (hBound:∀R≥0,‖∫ξ in 0..R,V ξ‖≤P):
    ‖∫ξ in 0..M*S,(χ (ξ/M):ℂ)*V ξ‖≤P*(|χ S|+∫u in 0..S,|deriv χ u|):=by
  let A:ℝ→ℂ:=fun ξ=>(χ (ξ/M):ℂ)
  let dA:ℝ→ℂ:=fun ξ=>((deriv χ (ξ/M)/M:ℝ):ℂ)
  have hA:Continuous A:=Complex.continuous_ofReal.comp (hχ.continuous.comp (continuous_id.div_const _))
  have hdA:Continuous dA:=Complex.continuous_ofReal.comp ((hχ.continuous_deriv_one.comp (continuous_id.div_const _)).div_const _)
  have hDA (ξ:ℝ):HasDerivAt A (dA ξ) ξ:=by
    have H:=(((hχ.differentiable (by norm_num) (ξ/M)).hasDerivAt).comp ξ ((hasDerivAt_id ξ).div_const M)).ofReal_comp
    convert H using 1
    · funext x;rfl
    · dsimp[dA];ring
  have H:=actualOscillation_weighted (a:=0) (b:=M*S) (mul_nonneg hM.le hS.le) hP V A dA
    hV.continuousOn hA.continuousOn hdA.continuousOn (fun x _=>hDA x) (fun x hx=>hBound x hx.1)
  change ‖∫ξ in 0..M*S,A ξ*V ξ‖≤_
  refine H.trans_eq ?_
  have hEnd:(M*S)/M=S:=by field_simp
  have hAend:‖A (M*S)‖=|χ S|:=by simp [A,hEnd,Complex.norm_real,Real.norm_eq_abs]
  rw [hAend]
  rw [show (∫x in 0..M*S,‖dA x‖)=∫u in 0..S,|deriv χ u| from actualSmoothCutoff_variation χ hχ hM]

/-- Original near-origin bound uniform for actual smooth low-pass cutoffs,
with every fixed real even smooth profile, independent cutoff scale M. -/
theorem actual_kernel_smooth_near {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(γ κ τ:ℝ)
    (χ:ℝ→ℝ)(hχ:ContDiff ℝ 1 χ)(hEven:∀x,χ (-x)=χ x){S:ℝ}(hS:0<S):
    ∃C:ℝ,0<C∧∀M>0,∀t:ℝ,|t| ≤1→∀x:ℝ,0< |x| →|x| ≤1→
      ‖actualSmoothTruncatedKernel χ S M α s γ κ τ t x‖≤
        C*|x|^(-actualKernelKappa α s)/actualLogWeight γ κ τ (1/ |x|):=by
  obtain ⟨A,hA,hPrim⟩:=actualKernel_near_primitive hα hα1 hs hs1 γ κ τ
  let J:=|χ S|+∫u in 0..S,|deriv χ u|
  have hJ:0≤J:=add_nonneg (abs_nonneg _) (intervalIntegral.integral_nonneg hS.le (fun u hu=>abs_nonneg _))
  let C:=A*(1+J)/Real.pi
  have hC:0<C:=div_pos (mul_pos hA (by linarith)) Real.pi_pos
  refine ⟨C,hC,fun M hM t ht x hx hx1=>?_⟩
  let r:=|x|
  have hr:0<r:=hx
  have hr1:r≤1:=hx1
  let K:=actualSmoothTruncatedKernel χ S M α s γ κ τ t r
  have hX:actualSmoothTruncatedKernel χ S M α s γ κ τ t x=K:=by
    rcases le_total 0 x with h|h
    · simp [K,r,abs_of_nonneg h]
    · simp [K,r,abs_of_nonpos h,actualSmoothTruncatedKernel_even hα χ hχ.continuous hEven hS hM]
  let P:=A*r^(-actualKernelKappa α s)/actualLogWeight γ κ τ (1/r)
  have hP:0≤P:=div_nonneg (mul_nonneg hA.le (Real.rpow_nonneg hr.le _)) (actualLogWeight_pos γ κ τ _).le
  have H(δ:ℝ)(hδ:δ=1∨δ= -1):
      ‖∫ξ in 0..M*S,(χ (ξ/M):ℂ)*actualFractionalPhysicalRayIntegrand α δ s γ κ τ t r ξ‖≤P*J:=
    actualSmoothCutoff_weighted_primitive _ (actualFractionalPhysicalRay_continuous hα δ s γ κ τ t r) χ hχ
      hM hS hP (hPrim t ht r hr hr1 δ hδ)
  rw [hX]
  unfold K
  rw [actualSmoothTruncatedKernel_split hα χ hχ.continuous hEven hS hM,norm_div,norm_mul,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  refine (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (H 1 (Or.inl rfl)) (H (-1) (Or.inr rfl)))) (by positivity)).trans ?_
  change (P*J+P*J)/(2*Real.pi)≤C*r^(-actualKernelKappa α s)/actualLogWeight γ κ τ (1/r)
  have hPJ:P*J≤P*(1+J):=mul_le_mul_of_nonneg_left (by linarith) hP
  calc
    _=P*J/Real.pi:=by ring
    _≤P*(1+J)/Real.pi:=div_le_div_of_nonneg_right hPJ Real.pi_pos.le
    _=_:=by dsimp[P,C];ring

end
end R532
