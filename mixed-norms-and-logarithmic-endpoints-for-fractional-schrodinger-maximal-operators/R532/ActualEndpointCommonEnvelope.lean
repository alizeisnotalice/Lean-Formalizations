module
public import R532.ActualEndpointKernelIntegrability

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

/-- Explicit even smooth Fourier low-pass multiplier, identically one on
[-1,1], zero outside [-3,3], and between zero and one. -/
def actualEndpointCutoff (x:ℝ):ℝ:=(actualFarBump x+actualFarBump (-x))/2

theorem actualEndpointCutoff_smooth:ContDiff ℝ ∞ actualEndpointCutoff:=
  (actualFarBump.contDiff.add (actualFarBump.contDiff.comp contDiff_id.neg)).div_const _
theorem actualEndpointCutoff_even (x:ℝ):actualEndpointCutoff (-x)=actualEndpointCutoff x:=by
  unfold actualEndpointCutoff;rw [neg_neg];ring
theorem actualEndpointCutoff_nonneg (x:ℝ):0≤actualEndpointCutoff x:=by
  unfold actualEndpointCutoff;exact div_nonneg (add_nonneg actualFarBump.nonneg actualFarBump.nonneg) (by norm_num)
theorem actualEndpointCutoff_le_one (x:ℝ):actualEndpointCutoff x≤1:=by
  unfold actualEndpointCutoff;linarith [actualFarBump.le_one (x:=x),actualFarBump.le_one (x:= -x)]
theorem actualEndpointCutoff_zero (x:ℝ)(hx:3< |x|):actualEndpointCutoff x=0:=by
  have H(y:ℝ)(hy:3< |y|):actualFarBump y=0:=by
    apply actualFarBump.zero_of_le_dist
    change (3:ℝ)≤dist y 0
    rw [Real.dist_eq,sub_zero];exact hy.le
  unfold actualEndpointCutoff
  rw [H x hx,H (-x) (by simpa using hx),zero_add,zero_div]
theorem actualEndpointCutoff_one (x:ℝ)(hx:|x| ≤1):actualEndpointCutoff x=1:=by
  have H(y:ℝ)(hy:|y| ≤1):actualFarBump y=1:=by
    have h:y∈Metric.ball 0 actualFarBump.rIn:=by
      change dist y 0<2
      rw [Real.dist_eq,sub_zero];linarith
    exact (actualFarBump.eventuallyEq_one_of_mem_ball h).eq_of_nhds
  unfold actualEndpointCutoff
  rw [H x hx,H (-x) (by simpa using hx)];norm_num

theorem actualEndpoint_even_integrable (g:ℝ→ℝ)(hg:IntegrableOn g (Ioc (0:ℝ) (1/2))):
    Integrable (fun x=>(Ioc (0:ℝ) (1/2)).indicator g x+(Ioc (0:ℝ) (1/2)).indicator g (-x)):=by
  let P:ℝ→ℝ:=(Ioc (0:ℝ) (1/2)).indicator g
  have hP:Integrable P:=hg.integrable_indicator measurableSet_Ioc
  exact hP.add ((Measure.measurePreserving_neg (volume:Measure ℝ)).integrable_comp_of_integrable hP)

theorem actualEndpoint_common_envelope {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (γ κ τ:ℝ)(hNear:IntegrableOn (actualNearKernelMajorant α s γ κ τ) (Ioc (0:ℝ) (1/2))):
    ∃E:ℝ→ℝ,Integrable E∧(∀x,0≤E x)∧
      ∀t:ℝ,|t| ≤1→∀x:ℝ,x≠0→
        ‖actualFractionalKernel α s γ κ τ t x‖≤E x ∧
        ∀M≥1,‖actualSmoothTruncatedKernel actualEndpointCutoff 4 M α s γ κ τ t x‖≤E x:=by
  obtain ⟨A,hA,hAN⟩:=actual_kernel_near_envelope hα hα1 hs hs1 γ κ τ
  obtain ⟨B,hB,hBN⟩:=actual_kernel_smooth_near hα hα1 hs hs1 γ κ τ actualEndpointCutoff
    (actualEndpointCutoff_smooth.of_le (by simp)) actualEndpointCutoff_even (show (0:ℝ)<4 by norm_num)
  obtain ⟨U,hU,hUpos,hUA⟩:=actual_kernel_away_envelope hα hα1 hs hs1 γ κ τ (ε:=1/2) (by norm_num)
  obtain ⟨V,hV,hVpos,hVA⟩:=actual_kernel_smooth_away_envelope hα hα1 hs hs1 γ κ τ actualEndpointCutoff
    actualEndpointCutoff_smooth actualEndpointCutoff_even (S:=3) (by norm_num) actualEndpointCutoff_zero (ε:=1/2) (by norm_num)
  let g:=actualNearKernelMajorant α s γ κ τ
  let P:ℝ→ℝ:=(Ioc (0:ℝ) (1/2)).indicator g
  let E:ℝ→ℝ:=fun x=>(A+B)*(P x+P (-x))+U x+V x
  have hI:Integrable E:=((actualEndpoint_even_integrable g hNear).const_mul (A+B)).add hU |>.add hV
  have hP(x:ℝ):0≤P x:=by
    unfold P
    by_cases h:x∈Ioc (0:ℝ) (1/2)
    · rw [indicator_of_mem h];exact (actualNearKernelMajorant_pos _ _ _ _ _ h.1).le
    · rw [indicator_of_notMem h]
  obtain ⟨_,_,hUp⟩:=hUpos
  obtain ⟨_,_,hVp⟩:=hVpos
  refine ⟨E,hI,fun x=>add_nonneg (add_nonneg (mul_nonneg (add_nonneg hA.le hB.le) (add_nonneg (hP x) (hP (-x)))) (hUp x).1) (hVp x).1,fun t ht x hx=>?_⟩
  have hx0:0< |x|:=abs_pos.mpr hx
  by_cases hx1:|x| ≤1/2
  · have hP':P x+P (-x)=g |x|:=by
      rcases lt_or_gt_of_ne hx with h|h
      · have H:(-x)∈Ioc (0:ℝ) (1/2):=⟨neg_pos.mpr h,by simpa [abs_of_neg h] using hx1⟩
        have H':x∉Ioc (0:ℝ) (1/2):=fun hx=>not_lt_of_ge hx.1.le h
        simp only [P,indicator_of_notMem H',indicator_of_mem H,zero_add,abs_of_neg h]
      · have H:x∈Ioc (0:ℝ) (1/2):=⟨h,by simpa [abs_of_pos h] using hx1⟩
        have H':(-x)∉Ioc (0:ℝ) (1/2):=fun hx=>not_lt_of_ge (neg_nonpos.mpr h.le) hx.1
        simp only [P,indicator_of_mem H,indicator_of_notMem H',add_zero,abs_of_pos h]
    have hG:0≤g |x|:=(actualNearKernelMajorant_pos _ _ _ _ _ hx0).le
    have hEA:A*g |x|≤E x:=by
      dsimp only [E];rw [hP'];nlinarith only [mul_nonneg hB.le hG,(hUp x).1,(hVp x).1]
    have hEB:B*g |x|≤E x:=by
      dsimp only [E];rw [hP'];nlinarith only [mul_nonneg hA.le hG,(hUp x).1,(hVp x).1]
    constructor
    · exact (hAN t ht x hx0 hx1).trans (by simpa only [g,actualNearKernelMajorant,mul_div_assoc] using hEA)
    · intro M hM;exact (hBN M (zero_lt_one.trans_le hM) t ht x hx0 (hx1.trans (by norm_num))).trans (by simpa only [g,actualNearKernelMajorant,mul_div_assoc] using hEB)
  · have hx2:1/2≤|x|:=le_of_not_ge hx1
    have hPnon:0≤(A+B)*(P x+P (-x)):=mul_nonneg (add_nonneg hA.le hB.le) (add_nonneg (hP x) (hP (-x)))
    have hEU:U x≤E x:=by dsimp[E];linarith [(hVp x).1]
    have hEV:V x≤E x:=by dsimp[E];linarith [(hUp x).1]
    exact ⟨(hUA t ht x hx2).trans hEU,fun M hM=>by simpa only [show (3+1:ℝ)=4 by norm_num] using (hVA M hM t ht x hx2).trans hEV⟩

theorem actualEndpoint_common_envelope_power {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:α/2<s)(hs1:s<1)
    (γ κ τ:ℝ):
    ∃E:ℝ→ℝ,Integrable E∧(∀x,0≤E x)∧
      ∀t:ℝ,|t| ≤1→∀x:ℝ,x≠0→
        ‖actualFractionalKernel α s γ κ τ t x‖≤E x ∧
        ∀M≥1,‖actualSmoothTruncatedKernel actualEndpointCutoff 4 M α s γ κ τ t x‖≤E x:=
  actualEndpoint_common_envelope hα hα1 (by linarith) hs1 γ κ τ (actualNearKernelMajorant_integrable_power hα hα1 hs γ κ τ)

theorem actualEndpoint_common_envelope_log {α γ:ℝ}(hα:0<α)(hα1:α<1)(hγ:1<γ):
    ∃E:ℝ→ℝ,Integrable E∧(∀x,0≤E x)∧
      ∀t:ℝ,|t| ≤1→∀x:ℝ,x≠0→
        ‖actualFractionalKernel α (α/2) γ 0 0 t x‖≤E x ∧
        ∀M≥1,‖actualSmoothTruncatedKernel actualEndpointCutoff 4 M α (α/2) γ 0 0 t x‖≤E x:=
  actualEndpoint_common_envelope hα hα1 (by positivity) (by linarith) γ 0 0
    (actualNearKernelMajorant_integrable_log hα hα1 hγ)

end
end R532
