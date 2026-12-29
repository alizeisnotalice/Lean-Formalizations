module
public import R532.ShortInteriorLowPower

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 4000000

theorem shortInteriorLowPower_deriv_bound (e γ:ℝ){u:ℝ}(hu:0<u):
    u* |deriv (shortInteriorLowPower e γ) u|≤(|e|+|γ|)*shortInteriorLowPower e γ u:=by
  have H:=congrArg abs (shortInteriorLowPower_jets e γ hu).1
  rw [abs_mul,abs_of_pos hu,abs_mul,abs_of_pos (shortInteriorLowPower_pos hu e γ)] at H
  rw [H,mul_comm]
  exact mul_le_mul_of_nonneg_right (by simpa only [abs_neg] using (shortInteriorHighSlope_bound (A:=1) (by norm_num) hu (-e) γ).1) (shortInteriorLowPower_pos hu e γ).le

theorem shortInteriorLowPower_variation (e γ:ℝ):∃C>0,∀ᶠ A:ℝ in atTop,1≤A ∧
    (∀u∈Icc 1 (2*A),shortInteriorLowPower e γ u≤C*shortInteriorLowBudget e γ A) ∧
    (∫u in Icc 1 (2*A),|deriv (shortInteriorLowPower e γ) u|)≤C*shortInteriorLowBudget e γ A ∧
    (∫u in Icc 1 (2*A),u* |deriv (deriv (shortInteriorLowPower e γ)) u|)≤C*shortInteriorLowBudget e γ A:=by
  obtain ⟨C,hC,R,hR,hS,hPos,hNeg,hZero⟩:=shortInteriorLowSlope_control e γ
  let f:=shortInteriorLowPower e γ
  let S:=shortInteriorHighSlope (-e) γ 1
  have hsmooth:=shortInteriorLowPower_smooth e γ
  have hd:ContDiffOn ℝ ∞ (deriv f) (Ioi 0):=hsmooth.deriv_of_isOpen isOpen_Ioi (by simp)
  have hdd:ContinuousOn (deriv (deriv f)) (Ioi 0):=(hd.deriv_of_isOpen isOpen_Ioi (m:=∞) (by simp)).continuousOn
  have hD:∀u>0,HasDerivAt f (deriv f u) u:=fun u hu=>((hsmooth.differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have hSign:(∀u≥R,0≤deriv f u)∨(∀u≥R,deriv f u≤0):=by
    have H:(∀u≥R,0≤S u)∨(∀u≥R,S u≤0):=by
      rcases lt_trichotomy e 0 with he|he|he
      · exact Or.inr (hNeg he)
      · rcases le_total 0 γ with hγ|hγ
        · exact Or.inr ((hZero he).1 hγ)
        · exact Or.inl ((hZero he).2 hγ)
      · exact Or.inl (hPos he)
    rcases H with H|H
    · left;intro u hu;have hu0:0<u:=by linarith
      apply nonneg_of_mul_nonneg_right _ hu0
      rw [shortInteriorLowPower_jets e γ hu0 |>.1];exact mul_nonneg (shortInteriorLowPower_pos hu0 e γ).le (H u hu)
    · right;intro u hu;have hu0:0<u:=by linarith
      apply nonpos_of_mul_nonpos_right _ hu0
      rw [shortInteriorLowPower_jets e γ hu0 |>.1];exact mul_nonpos_of_nonneg_of_nonpos (shortInteriorLowPower_pos hu0 e γ).le (H u hu)
  have hMon:MonotoneOn f (Ici R)∨AntitoneOn f (Ici R):=by
    have hFc:ContinuousOn f (Ici R):=hsmooth.continuousOn.mono (fun u hu=>show 0<u from by linarith [show R≤u from hu])
    have hFd:DifferentiableOn ℝ f (interior (Ici R)):=by
      rw [interior_Ici];exact hsmooth.differentiableOn (by simp) |>.mono (fun u hu=>show 0<u from by linarith [show R<u from hu])
    rcases hSign with H|H
    · exact Or.inl (monotoneOn_of_deriv_nonneg (convex_Ici _) hFc hFd (fun u hu=>H u (by rw [interior_Ici] at hu;exact hu.le)))
    · exact Or.inr (antitoneOn_of_deriv_nonpos (convex_Ici _) hFc hFd (fun u hu=>H u (by rw [interior_Ici] at hu;exact hu.le)))
  have hCore:ContinuousOn f (Icc 1 R):=hsmooth.continuousOn.mono (fun u hu=>show 0<u from zero_lt_one.trans_le hu.1)
  obtain ⟨B,hB⟩:=isCompact_Icc.bddAbove_image hCore
  let B₀:=max 1 B
  have hB₀:0<B₀:=zero_lt_one.trans_le (le_max_left _ _)
  let K:=(2:ℝ)^|e| *(4:ℝ)^|γ|
  have hK:0<K:=by unfold K;positivity
  let I₁:=∫u in Icc 1 R,|deriv f u|
  let I₂:=∫u in Icc 1 R,u* |deriv (deriv f) u|
  have hI₁:0≤I₁:=integral_nonneg (fun u=>abs_nonneg _)
  have hI₂:0≤I₂:=by apply integral_nonneg_of_ae;filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu;exact mul_nonneg (zero_le_one.trans hu.1) (abs_nonneg _)
  let F:=1+B₀+K+I₁+I₂+(2*C+1)*(B₀+K)
  have hF:0<F:=by unfold F;positivity
  refine ⟨F,hF,?_⟩
  filter_upwards [eventually_ge_atTop R] with A hA
  have hA1:1≤A:=hR.trans hA
  have hA0:0<A:=zero_lt_one.trans_le hA1
  have hAR:R≤2*A:=by linarith
  let P:=shortInteriorLowBudget e γ A
  have hP:1≤P:=le_max_left _ _
  have hP0:0≤P:=zero_le_one.trans hP
  have hTwo:f (2*A)≤K*f A:=by
    have hComp:=shortInterior_rpow_compare (shortInteriorLog_pos A) (shortInteriorLog_bounds hA1 (x:=2*A) (by rw [abs_of_nonneg (by positivity)];constructor <;> linarith)) (-γ)
    have hE:(2:ℝ)^e≤(2:ℝ)^|e|:=Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_abs_self _)
    unfold f shortInteriorLowPower K
    rw [Real.mul_rpow (by norm_num) hA0.le]
    simp only [abs_neg] at hComp
    calc
      _≤((2:ℝ)^|e| *A^e)*((4:ℝ)^|γ| *shortInteriorLog A^(-γ)):=mul_le_mul (mul_le_mul_of_nonneg_right hE (by positivity)) hComp.2 (Real.rpow_nonneg (actualLogLevel_pos 1 _).le _) (by positivity)
      _=_:=by ring
  have hBR:f R≤B₀:=(hB (mem_image_of_mem _ (show R∈Icc 1 R from ⟨hR,le_rfl⟩))).trans (le_max_right _ _)
  have hEnd:f (2*A)≤K*P:=hTwo.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hK.le)
  have hSup:∀u∈Icc 1 (2*A),f u≤(B₀+K)*P:=by
    intro u hu
    rcases le_total u R with hU|hU
    · have H:f u≤B₀:=(hB (mem_image_of_mem _ (show u∈Icc 1 R from ⟨hu.1,hU⟩))).trans (le_max_right _ _)
      exact H.trans (by nlinarith)
    · rcases hMon with H|H
      · exact (H hU hAR hu.2).trans (hEnd.trans (by nlinarith))
      · exact (H (show R∈Ici R from le_rfl) hU hU).trans (hBR.trans (by nlinarith))
  have hVar2:∀u≥R,u* |deriv (deriv f) u|≤(2*C+1)* |deriv f u|:=by
    intro u hu
    have hu0:0<u:=by linarith
    have hJ:=congrArg abs (shortInteriorLowPower_jets e γ hu0).1
    rw [abs_mul,abs_of_pos hu0,abs_mul,abs_of_pos (shortInteriorLowPower_pos hu0 e γ)] at hJ
    have H:=congrArg abs (shortInteriorLowPower_jets e γ hu0).2
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_pos (shortInteriorLowPower_pos hu0 e γ)] at H
    have HB:|S u^2-S u+u*deriv S u|≤(2*C+1)* |S u|:=by
      refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
      rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_pos hu0]
      have hSq:=mul_le_mul_of_nonneg_right (hS u hu).1 (abs_nonneg (S u))
      change |S u| * |S u|≤C* |S u| at hSq
      rw [←pow_two,sq_abs] at hSq
      nlinarith [(hS u hu).2]
    apply le_of_mul_le_mul_left _ hu0
    calc
      _=u^2* |deriv (deriv f) u|:=by ring
      _=f u* |S u^2-S u+u*deriv S u|:=H
      _≤f u*((2*C+1)* |S u|):=mul_le_mul_of_nonneg_left HB (shortInteriorLowPower_pos hu0 e γ).le
      _=u*((2*C+1)* |deriv f u|):=by rw [←mul_left_comm (2*C+1) (f u),←hJ];ring
  have hTail1: (∫u in Icc R (2*A),|deriv f u|)≤(B₀+K)*P:=by
    have hFTC: (∫u in Icc R (2*A),deriv f u)=f (2*A)-f R:=by
      rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hAR]
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro u hu
        rw [uIcc_of_le hAR] at hu
        exact hD u (by linarith [hu.1])
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hAR]
        exact hd.continuousOn.mono (fun u hu=>show 0<u from by linarith [hu.1])
    rcases hSign with H|H
    · have hE:(∫u in Icc R (2*A),|deriv f u|)=∫u in Icc R (2*A),deriv f u:=by apply integral_congr_ae;filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu;exact abs_of_nonneg (H u hu.1)
      rw [hE,hFTC]
      have hfR:0<f R:=shortInteriorLowPower_pos (by linarith) _ _
      nlinarith [hEnd,hfR,mul_pos hB₀ (by linarith:0<P)]
    · have hE:(∫u in Icc R (2*A),|deriv f u|)=∫u in Icc R (2*A),-deriv f u:=by apply integral_congr_ae;filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu;exact abs_of_nonpos (H u hu.1)
      rw [hE,integral_neg,hFTC]
      have hfA:0<f (2*A):=shortInteriorLowPower_pos (by positivity) _ _
      nlinarith [hBR,hfA,mul_nonneg hB₀.le (show 0≤P-1 by linarith),mul_pos hK (by linarith:0<P)]
  have hTail2:(∫u in Icc R (2*A),u* |deriv (deriv f) u|)≤(2*C+1)*(B₀+K)*P:=by
    have hI:IntegrableOn (fun u=> (2*C+1)* |deriv f u|) (Icc R (2*A)):=((hd.continuousOn.mono (fun u hu=>show 0<u from by linarith [hu.1])).abs.integrableOn_compact isCompact_Icc).const_mul _
    have H:=integral_mono_of_nonneg (μ:=volume.restrict (Icc R (2*A))) (f:=fun u=>u* |deriv (deriv f) u|) (g:=fun u=>(2*C+1)* |deriv f u|)
      (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu;exact mul_nonneg (by linarith [hu.1]) (abs_nonneg _)) hI
      (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu;exact hVar2 u hu.1)
    rw [integral_const_mul] at H
    exact H.trans ((mul_le_mul_of_nonneg_left hTail1 (by positivity)).trans_eq (by ring))
  have hSplit (g:ℝ→ℝ)(hG:ContinuousOn g (Icc 1 (2*A))):
      (∫u in Icc 1 (2*A),g u)=(∫u in Icc 1 R,g u)+(∫u in Icc R (2*A),g u):=by
    have hI:IntervalIntegrable g volume 1 R:=by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hR]
      exact hG.mono (fun u hu=>⟨hu.1,hu.2.trans hAR⟩)
    have hI':IntervalIntegrable g volume R (2*A):=by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hAR]
      exact hG.mono (fun u hu=>⟨hR.trans hu.1,hu.2⟩)
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ←intervalIntegral.integral_of_le (hR.trans hAR),←intervalIntegral.integral_of_le hR,←intervalIntegral.integral_of_le hAR,
      intervalIntegral.integral_add_adjacent_intervals hI hI']
  have hSum1:(∫u in Icc 1 (2*A),|deriv f u|)≤I₁+(B₀+K)*P:=by
    rw [hSplit _ (hd.continuousOn.mono (fun u hu=>show 0<u from by linarith [hu.1])).abs]
    exact add_le_add le_rfl hTail1
  have hSum2:(∫u in Icc 1 (2*A),u* |deriv (deriv f) u|)≤I₂+(2*C+1)*(B₀+K)*P:=by
    rw [hSplit (fun u=>u* |deriv (deriv f) u|) (continuous_id.continuousOn.mul ((hdd.mono (fun u hu=>show 0<u from by linarith [hu.1])).abs))]
    exact add_le_add le_rfl hTail2
  change 1≤A ∧ (∀u∈Icc 1 (2*A),f u≤F*P) ∧ (∫u in Icc 1 (2*A),|deriv f u|)≤F*P ∧ (∫u in Icc 1 (2*A),u* |deriv (deriv f) u|)≤F*P
  have hF1:B₀+K≤F:=by unfold F;linarith [show 0≤(2*C+1)*(B₀+K) by positivity]
  have hF2:I₁+B₀+K≤F:=by unfold F;linarith [show 0≤(2*C+1)*(B₀+K) by positivity]
  have hF3:I₂+(2*C+1)*(B₀+K)≤F:=by unfold F;linarith
  refine ⟨hA1,fun u hu=>(hSup u hu).trans (mul_le_mul_of_nonneg_right hF1 hP0),hSum1.trans ?_,hSum2.trans ?_⟩
  · calc
      _≤(I₁+B₀+K)*P:=by nlinarith [mul_nonneg hI₁ (show 0≤P-1 by linarith)]
      _≤_:=mul_le_mul_of_nonneg_right hF2 hP0
  · calc
      _≤(I₂+(2*C+1)*(B₀+K))*P:=by nlinarith [mul_nonneg hI₂ (show 0≤P-1 by linarith)]
      _≤_:=mul_le_mul_of_nonneg_right hF3 hP0

end
end R532
