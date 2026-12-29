module
public import R532.ActualKernelTruncatedAway

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

/-- Actual smooth cutoff convergence from the true improper primitive.
The cutoff is identically one on an initial interval; the remaining
variation is fixed independently of the scale. -/
theorem actualSmoothRay_limit (V:ℝ→ℂ)(hV:Continuous V)(I:ℂ)
    (hI:Tendsto (fun R:ℝ=>∫x in 0..R,V x) atTop (𝓝 I))
    (χ:ℝ→ℝ)(hχ:ContDiff ℝ 1 χ){a S:ℝ}(ha:0<a)(haS:a≤S)
    (hOne:∀x∈Icc (0:ℝ) a,χ x=1):
    Tendsto (fun M:ℝ=>∫x in 0..M*S,(χ (x/M):ℂ)*V x) atTop (𝓝 I):=by
  have hS:0<S:=ha.trans_le haS
  let P:ℝ→ℂ:=fun R=>∫x in 0..R,V x
  let J:=|χ S|+∫x in a..S,|deriv χ x|
  have hJ:0≤J:=add_nonneg (abs_nonneg _) (intervalIntegral.integral_nonneg haS (fun x hx=>abs_nonneg _))
  rw [Metric.tendsto_atTop] at hI ⊢
  intro e he
  let ε:=e/(4*(1+J))
  have hε:0<ε:=by dsimp[ε];positivity
  obtain ⟨T,hT⟩:=hI ε hε
  refine ⟨max 1 (T/a),fun M hM=>?_⟩
  have hM0:0<M:=zero_lt_one.trans_le ((le_max_left _ _).trans hM)
  have hTa:T≤M*a:=by
    exact (div_le_iff₀ ha).1 ((le_max_right _ _).trans hM)
  have hAb:M*a≤M*S:=mul_le_mul_of_nonneg_left haS hM0.le
  let A:ℝ→ℂ:=fun x=>(χ (x/M):ℂ)
  let dA:ℝ→ℂ:=fun x=>((deriv χ (x/M)/M:ℝ):ℂ)
  have hA:Continuous A:=Complex.continuous_ofReal.comp (hχ.continuous.comp (continuous_id.div_const _))
  have hdA:Continuous dA:=Complex.continuous_ofReal.comp ((hχ.continuous_deriv_one.comp (continuous_id.div_const _)).div_const _)
  have hDA(x:ℝ):HasDerivAt A (dA x) x:=by
    have H:=(((hχ.differentiable (by norm_num) (x/M)).hasDerivAt).comp x ((hasDerivAt_id x).div_const M)).ofReal_comp
    convert H using 1
    · funext y;rfl
    · dsimp[dA];ring
  have hPrim(x:ℝ)(hx:x∈Icc (M*a) (M*S)):‖∫y in M*a..x,V y‖≤2*ε:=by
    have H1:‖P x-I‖<ε:=by simpa only [dist_eq_norm] using hT x (hTa.trans hx.1)
    have H2:‖P (M*a)-I‖<ε:=by simpa only [dist_eq_norm] using hT (M*a) hTa
    have H:(∫y in M*a..x,V y)=P x-P (M*a):=by
      change _=(∫y in 0..x,V y)-(∫y in 0..M*a,V y)
      rw [←intervalIntegral.integral_add_adjacent_intervals (hV.intervalIntegrable 0 (M*a)) (hV.intervalIntegrable (M*a) x),add_sub_cancel_left]
    rw [H,show P x-P (M*a)=(P x-I)-(P (M*a)-I) by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  have hVar:(∫x in M*a..M*S,‖dA x‖)=∫x in a..S,|deriv χ x|:=by
    unfold dA
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hM0]
    have H:(∫ξ in M*a..M*S,|deriv χ (ξ/M)|/M)=
        M⁻¹*(∫ξ in M*a..M*S,|deriv χ (M⁻¹*ξ)|):=by
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro ξ hξ
      dsimp only
      rw [show M⁻¹*ξ=ξ/M by ring]
      ring
    rw [H,intervalIntegral.integral_comp_mul_left (fun x:ℝ=>|deriv χ x|) (inv_ne_zero hM0.ne'),
      show M⁻¹*(M*a)=a by field_simp,show M⁻¹*(M*S)=S by field_simp]
    simp only [smul_eq_mul,inv_inv]
    field_simp
  have hEnd:‖A (M*S)‖=|χ S|:=by
    unfold A
    rw [show M*S/M=S by field_simp,Complex.norm_real,Real.norm_eq_abs]
  have hTail:=actualOscillation_weighted hAb (show 0≤2*ε by positivity) V A dA hV.continuousOn hA.continuousOn
    hdA.continuousOn (fun x _=>hDA x) hPrim
  rw [hVar,hEnd] at hTail
  have hFirst:(∫x in 0..M*a,A x*V x)=P (M*a):=by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx':x∈Icc (0:ℝ) (M*a):=by simpa [uIcc_of_le (mul_nonneg hM0.le ha.le)] using hx
    have H:χ (x/M)=1:=hOne _ ⟨div_nonneg hx'.1 hM0.le,(div_le_iff₀ hM0).2 (by simpa [mul_comm] using hx'.2)⟩
    change ((χ (x/M):ℝ):ℂ)*V x=V x
    rw [H,Complex.ofReal_one,one_mul]
  change dist (∫x in 0..M*S,A x*V x) I<e
  have H1i:IntervalIntegrable (fun x=>A x*V x) volume 0 (M*a):=(hA.mul hV).intervalIntegrable _ _
  have H2i:IntervalIntegrable (fun x=>A x*V x) volume (M*a) (M*S):=(hA.mul hV).intervalIntegrable _ _
  rw [←intervalIntegral.integral_add_adjacent_intervals H1i H2i,hFirst,dist_eq_norm]
  rw [show P (M*a)+(∫x in M*a..M*S,A x*V x)-I=(P (M*a)-I)+(∫x in M*a..M*S,A x*V x) by ring]
  have H1:‖P (M*a)-I‖<ε:=by simpa only [dist_eq_norm] using hT (M*a) hTa
  have H2:ε+2*ε*J<e:=by
    have hEq:ε*(4*(1+J))=e:=by dsimp[ε];field_simp
    nlinarith only [hEq,mul_nonneg hε.le hJ,hε]
  exact (norm_add_le _ _).trans_lt (by linarith [hTail])

theorem actual_kernel_smooth_limit {α s t x:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    (ht:|t| ≤1)(hx:x≠0)(γ κ τ:ℝ)(χ:ℝ→ℝ)(hχ:ContDiff ℝ 1 χ)
    (hEven:∀x,χ (-x)=χ x){a S:ℝ}(ha:0<a)(haS:a≤S)
    (hOne:∀x∈Icc (0:ℝ) a,χ x=1):
    Tendsto (fun M:ℝ=>actualSmoothTruncatedKernel χ S M α s γ κ τ t x) atTop
      (𝓝 (actualFractionalKernel α s γ κ τ t x)):=by
  have hR(δ:ℝ)(hδ:δ=1∨δ= -1):
      Tendsto (fun R:ℝ=>∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α δ s γ κ τ t x ξ) atTop
        (𝓝 (actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α δ s γ κ τ t x))) :=by
    rcases lt_or_gt_of_ne hx with h|h
    · have hδ':(-δ)=1∨(-δ)= -1:=by rcases hδ with rfl|rfl <;> norm_num
      have HE:actualFractionalPhysicalRayIntegrand α δ s γ κ τ t x=
        actualFractionalPhysicalRayIntegrand α (-δ) s γ κ τ t (-x):=by
        funext ξ
        have H:=actualFractionalPhysicalRay_xneg α s γ κ τ t (-x) ξ δ
        rwa [neg_neg] at H
      rw [HE]
      exact actual_kernel_physical_ray_limit hα hα1 hs ht (neg_pos.mpr h) hδ' γ κ τ
    · exact actual_kernel_physical_ray_limit hα hα1 hs ht h hδ γ κ τ
  have H(δ:ℝ)(hδ:δ=1∨δ= -1):Tendsto (fun M:ℝ=>∫ξ in 0..M*S,
      (χ (ξ/M):ℂ)*actualFractionalPhysicalRayIntegrand α δ s γ κ τ t x ξ) atTop
      (𝓝 (actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α δ s γ κ τ t x))):=
    actualSmoothRay_limit _ (actualFractionalPhysicalRay_continuous hα δ s γ κ τ t x) _ (hR δ hδ) χ hχ ha haS hOne
  unfold actualFractionalKernel
  apply ((H 1 (Or.inl rfl)).add (H (-1) (Or.inr rfl))).div_const (2*(Real.pi:ℂ)) |>.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with M hM
  exact (actualSmoothTruncatedKernel_split hα χ hχ.continuous hEven (ha.trans_le haS) hM s γ κ τ t x).symm

end
end R532
