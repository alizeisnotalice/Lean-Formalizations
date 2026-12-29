module
public import R532.Gliding.JitterTail

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Asymptotics
open scoped Classical ENNReal Topology BigOperators
noncomputable section

theorem glideRecurrence_step_small {α c:ℝ}(hα₁:α<1)(hc:0<c)(hc₁:c≤1):
    ∀ᶠ N:ℝ in atTop,glidePhysicalStep α N*(glideRecurrenceM c N:ℝ)≤1:=by
  have H:=(isLittleO_log_rpow_rpow_atTop 1 (s:=1-α) (by linarith)).bound (show (0:ℝ)<1 by norm_num)
  filter_upwards [H,glideRecurrenceM_upper hc hc₁,eventually_ge_atTop (1:ℝ)] with N h₁ h₂ hN
  have hN₀:0<N:=zero_lt_one.trans_le hN
  have h₃:Real.log N≤N^(1-α):=by
    simpa only [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hN),abs_of_nonneg (Real.rpow_nonneg hN₀.le _),one_mul] using h₁
  unfold glidePhysicalStep
  rw [show α-1=-(1-α) by ring,Real.rpow_neg hN₀.le]
  exact (mul_le_mul_of_nonneg_left (h₂.trans h₃) (by positivity)).trans_eq (inv_mul_cancel₀ (Real.rpow_pos_of_pos hN₀ _).ne')

theorem glideRecurrence_log_growth {c:ℝ}(hc:0<c):
    ∀ᶠ N:ℝ in atTop,Real.log (Real.log N)/2≤Real.log ((glideRecurrenceM c N:ℝ)+2):=by
  have H:=Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [H.eventually_ge_atTop (-2*Real.log c),Real.tendsto_log_atTop.eventually_gt_atTop 0] with N hN hLog
  have hF:=Nat.lt_floor_add_one (c*Real.log N)
  have hF':c*Real.log N≤(glideRecurrenceM c N:ℝ)+2:=by unfold glideRecurrenceM;linarith
  have hP:=Real.log_le_log (mul_pos hc hLog) hF'
  rw [Real.log_mul hc.ne' hLog.ne'] at hP
  change -2*Real.log c≤Real.log (Real.log N) at hN
  linarith

theorem glideEndpoint_phase_sum {α B a c γ κ:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a)(hB:1≤B)(hc:0<c)(hc₁:c≤1):
    ∃A>0,∃L>0,∀ᶠ N:ℝ in atTop,0<N ∧
      let h:=glidePhysicalStep α N
      let U:=glideLowBand α a c N*N
      let V:=A*N
      0<U ∧ 0<V ∧ U≤V ∧
      ∀n:ℤ,|h*(n:ℝ)|≤B→∀y∈Set.Icc (1/4:ℝ) (3/4),∀Z:ℤ→ℝ,
        (∀i,Z i∈glideJitterInterval)→∀t:ℝ,a≤t→t≤2*a→
        (∀i∈glideJitterOffsets (glideRecurrenceM c N) n,
          3/4<Real.cos (glideRecurrenceU α N t*(glideJitterDistance n i y Z)^(-α/(1-α))))→
        L*Real.log (Real.log N)≤
          (glideQuarterRotation*(∑i∈glideCenters B h,
            glideScaledAngular α t γ κ U V N (y-((i-n:ℤ):ℝ)-Z i))).re:=by
  obtain ⟨A,hA,L,hL,C,hC,hK⟩:=glideEndpoint_actual_kernel_bounds (γ:=γ) (κ:=κ) hα hα₁ ha hc hc₁
  let F:=glideFarThreshold α
  let Loss:=C*(16*(32*F+1))+128
  have hF:0≤F:=zero_le_one.trans (glideFarThreshold_ge_one hα₁)
  have hLoss:0≤Loss:=by unfold Loss;positivity
  refine ⟨A,hA,L/4,by positivity,?_⟩
  filter_upwards [hK,glideRecurrence_step_small hα₁ hc hc₁,glideRecurrence_log_growth hc,glideJitterDistance_far_sum hα hα₁ hB,
    (glideOuterError_tends (γ:=γ) (κ:=κ) hα).eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)),
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop |>.eventually_ge_atTop (4*Loss/L),
    eventually_ge_atTop (1:ℝ)] with N hKn hStep hLog hFar hOuter hLarge hN₁
  obtain ⟨hN,hU,hV,hUV,hBounds⟩:=hKn
  let h:=glidePhysicalStep α N
  let U:=glideLowBand α a c N*N
  let V:=A*N
  let m:=glideRecurrenceM c N
  have hh:0<h:=Real.rpow_pos_of_pos hN _
  refine ⟨hN,hU,hV,hUV,?_⟩
  intro n hn y hy Z hZ t ht ht' hCos
  let I:=glideCenters B h
  let J:=glideJitterOffsets m n
  let R:=I\J
  let M:=R.filter (fun i=>glideJitterDistance n i y Z≤F*((m:ℝ)+1))
  let E:=R\M
  let d:=fun i=>y-((i-n:ℤ):ℝ)-Z i
  let P:=fun i=>glideScaledAngular α t γ κ U V N (d i)
  let q:=fun i=>(glideQuarterRotation*P i).re
  have hJ:J⊆I:=glideJitterOffsets_subset_centers hB hh hn hStep
  have hM:M⊆R:=Finset.filter_subset _ _
  have hNear:∀i∈J,L/(glideJitterDistance n i y Z)≤q i:=by
    intro i hi
    have H:=glideJitterDistance_bounds (n:=n) hy (hZ i)
    have hOff:((i-n).natAbs:ℝ)≤(m:ℝ):=by exact_mod_cast (glideJitterOffsets_iff.mp hi)
    have hd':glideJitterDistance n i y Z≤(m:ℝ)+1:=H.2.2.trans (by linarith)
    exact (hBounds t (d i) ht ht' H.1).1 hd' (hCos i hi)
  have hNearSum:L*Real.log ((m:ℝ)+2)≤∑i∈J,q i:=by
    calc
      _≤L*(∑i∈J,(glideJitterDistance n i y Z)⁻¹):=mul_le_mul_of_nonneg_left (glideJitterDistance_harmonic_lower hy hZ) hL.le
      _=∑i∈J,L/(glideJitterDistance n i y Z):=by rw [Finset.mul_sum];simp only [div_eq_mul_inv]
      _≤_:=Finset.sum_le_sum hNear
  have hMidInput:∀i∈M,i∉J ∧ glideJitterDistance n i y Z≤F*((m:ℝ)+1):=by
    intro i hi
    have H:=Finset.mem_filter.mp hi
    exact ⟨(Finset.mem_sdiff.mp H.1).2,H.2⟩
  have hMid:∀i∈M, -(C*(glideJitterDistance n i y Z)⁻¹)≤q i:=by
    intro i hi
    have H:=glideJitterDistance_bounds (n:=n) hy (hZ i)
    have hP:‖P i‖≤C/(glideJitterDistance n i y Z):=(hBounds t (d i) ht ht' H.1).2.1 (hMidInput i hi).2
    have hQ:=Complex.abs_re_le_norm (glideQuarterRotation*P i)
    rw [norm_mul,glideQuarterRotation_norm,one_mul] at hQ
    change _≤(glideQuarterRotation*P i).re
    rw [← div_eq_mul_inv]
    exact neg_le_of_abs_le (hQ.trans hP)
  have hMidSum: -(C*(16*(32*F+1)))≤∑i∈M,q i:=by
    have H:=glideJitterDistance_medium_sum hF M hy hZ hMidInput
    have H':-(C*(∑i∈M,(glideJitterDistance n i y Z)⁻¹))≤∑i∈M,q i:=by
      rw [Finset.mul_sum,← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum hMid
    linarith [mul_le_mul_of_nonneg_left H hC.le]
  have hEI:E⊆I:=(Finset.sdiff_subset : E⊆R).trans Finset.sdiff_subset
  have hFarInput:∀i∈E,F*((m:ℝ)+1)≤glideJitterDistance n i y Z:=by
    intro i hi
    have H:=Finset.mem_sdiff.mp hi
    exact le_of_not_ge (fun h'=>H.2 (Finset.mem_filter.mpr ⟨H.1,h'⟩))
  have he₀:0≤glideOuterError α γ κ N:=glideOuterError_nonneg hα₁ hN₁
  have hFarPoint:∀i∈E, -(glideOuterError α γ κ N*(glideJitterDistance n i y Z)⁻¹)≤q i:=by
    intro i hi
    have H:=glideJitterDistance_bounds (n:=n) hy (hZ i)
    have hP:‖P i‖≤glideOuterError α γ κ N/(glideJitterDistance n i y Z):=(hBounds t (d i) ht ht' H.1).2.2 (hFarInput i hi)
    have hQ:=Complex.abs_re_le_norm (glideQuarterRotation*P i)
    rw [norm_mul,glideQuarterRotation_norm,one_mul] at hQ
    change _≤(glideQuarterRotation*P i).re
    rw [← div_eq_mul_inv]
    exact neg_le_of_abs_le (hQ.trans hP)
  have hFarSum: -(128:ℝ)≤∑i∈E,q i:=by
    have H:=hFar n hn E hEI y hy Z hZ
    have H':-(glideOuterError α γ κ N*(∑i∈E,(glideJitterDistance n i y Z)⁻¹))≤∑i∈E,q i:=by
      rw [Finset.mul_sum,← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum hFarPoint
    have HH:=mul_le_mul_of_nonneg_left H he₀
    nlinarith only [HH,hOuter,H']
  have hSum:∑i∈I,q i=(∑i∈J,q i)+(∑i∈M,q i)+(∑i∈E,q i):=by
    have H₁:=Finset.sum_sdiff hJ (f:=q)
    have H₂:=Finset.sum_sdiff hM (f:=q)
    change (∑i∈R,q i)+(∑i∈J,q i)=_ at H₁
    change (∑i∈E,q i)+(∑i∈M,q i)=_ at H₂
    linarith only [H₁,H₂]
  have hGrowth:Loss≤(L/4)*Real.log (Real.log N):=by
    have H:4*Loss≤Real.log (Real.log N)*L:=(div_le_iff₀ hL).mp hLarge
    linarith only [H]
  change (L/4)*Real.log (Real.log N)≤(glideQuarterRotation*(∑i∈I,P i)).re
  rw [Finset.mul_sum,Complex.re_sum]
  change _≤∑i∈I,q i
  rw [hSum]
  unfold Loss at hGrowth
  linarith [mul_le_mul_of_nonneg_left hLog hL.le]

end
end R532
