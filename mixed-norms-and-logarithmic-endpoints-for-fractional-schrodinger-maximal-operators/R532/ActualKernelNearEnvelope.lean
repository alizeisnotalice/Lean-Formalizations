module
public import R532.ActualKernelEnvelopePhysical

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualKernelKappa (α s:ℝ):ℝ:=max (1-s) ((1-s-α/2)/(1-α))

theorem actualKernelKappa_eq {α s:ℝ}(hα:0<α)(hα1:α<1):
    actualKernelKappa α s=1-s+(α/(1-α))*max (1/2-s) 0:=by
  have hEq:(1-s-α/2)/(1-α)=1-s+(α/(1-α))*(1/2-s):=by
    field_simp [(sub_pos.mpr hα1).ne'] <;> ring
  unfold actualKernelKappa
  rw [hEq]
  rcases le_total (1/2-s) 0 with H|H
  · rw [max_eq_right H,mul_zero,add_zero,max_eq_left]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (div_nonneg hα.le (sub_nonneg.mpr hα1.le)) H]
  · rw [max_eq_left H,max_eq_right]
    linarith only [mul_nonneg (div_nonneg hα.le (sub_nonneg.mpr hα1.le)) H]

theorem actualEnvelopePhysicalRay_actual_limit {α s t r δ:ℝ}
    (hα:0<α)(hα1:α<1)(hs:0<s)(ht:0≤t)(hr:0<r)(hr1:r≤1)(hδ:δ=1∨δ= -1)(γ κ τ:ℝ):
    Tendsto (fun R:ℝ=>∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α δ s γ κ τ t r ξ) atTop
      (𝓝 (actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α δ s γ κ τ t r))) :=by
  let N:=1/r
  let T:=t*N^α
  have hN:1≤N:=(le_div_iff₀ hr).2 (by simpa using hr1)
  have hT:0≤T:=mul_nonneg ht (Real.rpow_nonneg (zero_le_one.trans hN) _)
  have hX:r*N=1:=by dsimp[N];field_simp
  obtain ⟨C,hC,hEnv⟩:=actualBesselWeight_envelope hs (show 0<s/2 by positivity) γ κ τ
  have HT:=actualEnvelopePhysicalRay_limit hα hα1 hδ hs (show 0<s/2 by positivity)
    (show s/2<s by linarith) hC hN hT γ κ τ t r rfl hX
    (fun y hy=>(hEnv N hN y (zero_lt_one.trans_le hy)).2 hy)
  unfold actualImproperPositiveRay
  rw [HT.limUnder_eq]
  exact HT

theorem actualEnvelopePhysical_symmetric_limit {α s t r:ℝ}
    (hα:0<α)(hα1:α<1)(hs:0<s)(ht:0≤t)(hr:0<r)(hr1:r≤1)(γ κ τ:ℝ):
    Tendsto (fun R:ℝ=>(∫ξ in -R..R,actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t r ξ)/(2*(Real.pi:ℂ)))
      atTop (𝓝 (actualFractionalKernel α s γ κ τ t r)):=by
  have H₁:=actualEnvelopePhysicalRay_actual_limit (δ:=1) hα hα1 hs ht hr hr1 (Or.inl rfl) γ κ τ
  have H₂:=actualEnvelopePhysicalRay_actual_limit (δ:= -1) hα hα1 hs ht hr hr1 (Or.inr rfl) γ κ τ
  have HH:=(H₁.add H₂).div_const (2*(Real.pi:ℂ))
  unfold actualFractionalKernel
  apply HH.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  change ((∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t r ξ)+
    (∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α (-1) s γ κ τ t r ξ))/(2*(Real.pi:ℂ))=_
  rw [actualFractionalPhysical_symm_split hα s γ κ τ t r hR]

theorem actualKernel_near_nonneg_time {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(γ κ τ:ℝ):
    ∃C:ℝ,0<C∧∀t∈Icc (0:ℝ) 1,∀ r : ℝ, 0 < r → r ≤ 1 →
      ‖actualFractionalKernel α s γ κ τ t r‖≤C*r^(-actualKernelKappa α s)/actualLogWeight γ κ τ (1/r):=by
  obtain ⟨A,hA,hRay⟩:=actualEnvelopeRay_uniform hα hα1 hs hs1 γ κ τ
  obtain ⟨P,hP,hEnv⟩:=actualBesselWeight_envelope hs (show 0<s/2 by positivity) γ κ τ
  refine ⟨A/Real.pi,div_pos hA Real.pi_pos,fun t ht r hr hr1=>?_⟩
  let N:=1/r
  let T:=t*N^α
  have hN:1≤N:=(le_div_iff₀ hr).2 (by simpa using hr1)
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hT:0≤T:=mul_nonneg ht.1 (Real.rpow_nonneg hN0.le _)
  have hTN:T≤N^α:=by dsimp[T];simpa using mul_le_mul_of_nonneg_right ht.2 (Real.rpow_nonneg hN0.le α)
  have hX:r*N=1:=by dsimp[N];field_simp
  let D:=actualLogWeight γ κ τ N
  have hD:0<D:=actualLogWeight_pos γ κ τ N
  have hScale:0<N^(s-1)*D:=mul_pos (Real.rpow_pos_of_pos hN0 _) hD
  have H:=actualEnvelopePhysicalKernel_exact hα hα1 hs (show 0<s/2 by positivity)
    (show s/2<s by linarith) hP hN hT γ κ τ t r rfl hX
    (fun y hy=>(hEnv N hN y (zero_lt_one.trans_le hy)).2 hy)
  have hBound1:=hRay N hN T hT hTN 1 (Or.inl rfl)
  have hBound2:=hRay N hN T hT hTN (-1) (Or.inr rfl)
  let k:=(α/(1-α))*max (1/2-s) 0
  have hNorm: (N^(s-1)*D)*(2*Real.pi)*‖actualFractionalKernel α s γ κ τ t r‖≤2*A*N^k:=by
    have hH:=congrArg norm H
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat,abs_of_pos Real.pi_pos] at hH
    change |N^(s-1)| *|D| *(2*Real.pi)*‖actualFractionalKernel α s γ κ τ t r‖=
      ‖actualEnvelopeRay α 1 s γ κ τ N T+actualEnvelopeRay α (-1) s γ κ τ N T‖ at hH
    rw [abs_of_pos (Real.rpow_pos_of_pos hN0 _),abs_of_pos hD] at hH
    rw [hH]
    exact (norm_add_le _ _).trans ((add_le_add hBound1 hBound2).trans_eq (by change A*N^k+A*N^k=2*A*N^k;ring))
  have hPos:0<N^(s-1)*D*(2*Real.pi):=mul_pos hScale (by positivity)
  have hI:‖actualFractionalKernel α s γ κ τ t r‖≤(2*A*N^k)/(N^(s-1)*D*(2*Real.pi)):=
    (le_div_iff₀ hPos).2 (by rw [mul_comm];exact hNorm)
  calc
    _ ≤ (2*A*N^k)/(N^(s-1)*D*(2*Real.pi)):=hI
    _ = (A/Real.pi)*N^actualKernelKappa α s/D:=by
      rw [actualKernelKappa_eq hα hα1]
      change _=(A/Real.pi)*N^(1-s+k)/D
      have hPow:N^(1-s+k)*N^(s-1)=N^k:=by
        rw [←Real.rpow_add hN0,show 1-s+k+(s-1)=k by ring]
      field_simp [hD.ne',(Real.rpow_pos_of_pos hN0 (s-1)).ne',Real.pi_ne_zero]
      rw [←hPow]
      ring
    _ = _:=by dsimp[N,D];rw [one_div,←Real.rpow_neg_eq_inv_rpow]

theorem actualFractionalPhysicalRay_time_conj (α s γ κ τ t r δ ξ:ℝ):
    actualFractionalPhysicalRayIntegrand α δ s γ κ τ (-t) r ξ=
      (starRingEnd ℂ) (actualFractionalPhysicalRayIntegrand α (-δ) s γ κ τ t r ξ):=by
  unfold actualFractionalPhysicalRayIntegrand actualPhaseExp
  rw [map_mul,Complex.conj_ofReal,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  dsimp only
  congr 2
  push_cast
  ring

theorem actualKernel_time_conj {α s t r:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(ht:0≤t)
    (hr:0<r)(hr1:r≤1)(γ κ τ:ℝ):
    actualFractionalKernel α s γ κ τ (-t) r=(starRingEnd ℂ) (actualFractionalKernel α s γ κ τ t r):=by
  have H(δ:ℝ)(hδ:(-δ)=1∨(-δ)= -1):
      actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α δ s γ κ τ (-t) r)=
      (starRingEnd ℂ) (actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α (-δ) s γ κ τ t r)):=by
    have HT:=actualEnvelopePhysicalRay_actual_limit hα hα1 hs ht hr hr1 hδ γ κ τ
    have H':Tendsto (fun R:ℝ=>(starRingEnd ℂ) (∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α (-δ) s γ κ τ t r ξ))
        atTop (𝓝 ((starRingEnd ℂ) (actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α (-δ) s γ κ τ t r)))):=
      Complex.continuous_conj.continuousAt.tendsto.comp HT
    have HE:Tendsto (fun R:ℝ=>∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α δ s γ κ τ (-t) r ξ)
      atTop (𝓝 ((starRingEnd ℂ) (actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α (-δ) s γ κ τ t r)))):=by
      apply H'.congr'
      filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
      change (starRingEnd ℂ) (∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α (-δ) s γ κ τ t r ξ)=_
      simp_rw [intervalIntegral.integral_of_le hR]
      rw [←integral_conj]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro ξ hξ
      exact (actualFractionalPhysicalRay_time_conj α s γ κ τ t r δ ξ).symm
    exact HE.limUnder_eq
  unfold actualFractionalKernel
  rw [H 1 (Or.inr rfl),H (-1) (Or.inl (neg_neg _)),neg_neg,map_div₀,map_add,map_mul,map_ofNat,Complex.conj_ofReal,add_comm]

/-- Original near-origin uniform time envelope, with exact exponent
and all fixed real logarithmic weights. -/
theorem actual_kernel_near_envelope {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(γ κ τ:ℝ):
    ∃C:ℝ,0<C∧∀t:ℝ,|t| ≤1→∀x:ℝ,0< |x| →|x| ≤1/2→
      ‖actualFractionalKernel α s γ κ τ t x‖≤C*|x|^(-actualKernelKappa α s)/actualLogWeight γ κ τ (1/ |x|):=by
  obtain ⟨C,hC,hB⟩:=actualKernel_near_nonneg_time hα hα1 hs hs1 γ κ τ
  refine ⟨C,hC,fun t ht x hx hx1=>?_⟩
  have hX:actualFractionalKernel α s γ κ τ t x=actualFractionalKernel α s γ κ τ t |x|:=by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,actualFractionalKernel_even]
  rw [hX]
  rcases le_total 0 t with h|h
  · exact hB t ⟨h,by simpa [abs_of_nonneg h] using ht⟩ |x| hx (hx1.trans (by norm_num))
  · have H:=actualKernel_time_conj hα hα1 hs (neg_nonneg.mpr h) hx (hx1.trans (by norm_num)) γ κ τ
    rw [neg_neg] at H
    rw [H,Complex.norm_conj]
    exact hB (-t) ⟨neg_nonneg.mpr h,by simpa [abs_of_nonpos h] using ht⟩ |x| hx (hx1.trans (by norm_num))

end
end R532
