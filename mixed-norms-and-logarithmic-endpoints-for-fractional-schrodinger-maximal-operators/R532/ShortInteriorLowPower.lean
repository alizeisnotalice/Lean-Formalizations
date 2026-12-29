module
public import R532.ShortInteriorBesselSobolev

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorLowPower (e γ u:ℝ):ℝ:=u^e*shortInteriorLog u^(-γ)
def shortInteriorLowBudget (e γ A:ℝ):ℝ:=max 1 (shortInteriorLowPower e γ A)

theorem shortInteriorLowPower_pos {u:ℝ}(hu:0<u)(e γ:ℝ):0 < shortInteriorLowPower e γ u:=by unfold shortInteriorLowPower;positivity [shortInteriorLog_pos u]

theorem shortInteriorLowPower_eq (e γ:ℝ):shortInteriorLowPower e γ=(fun u=>shortInteriorLog 1^(-γ)*shortInteriorHighFactor (-e) γ 1 u):=by
  funext u
  unfold shortInteriorLowPower shortInteriorHighFactor
  rw [neg_neg,one_mul,Real.div_rpow (shortInteriorLog_pos u).le (shortInteriorLog_pos 1).le]
  field_simp [(Real.rpow_pos_of_pos (shortInteriorLog_pos 1) (-γ)).ne']

theorem shortInteriorLowPower_smooth (e γ:ℝ):ContDiffOn ℝ ∞ (shortInteriorLowPower e γ) (Ioi 0):=by
  rw [shortInteriorLowPower_eq]
  exact contDiffOn_const.mul (shortInteriorHighFactor_smooth (-e) γ 1)

theorem shortInteriorLowPower_jets (e γ:ℝ){u:ℝ}(hu:0<u):
    u*deriv (shortInteriorLowPower e γ) u=shortInteriorLowPower e γ u*shortInteriorHighSlope (-e) γ 1 u ∧
    u^2*deriv (deriv (shortInteriorLowPower e γ)) u=shortInteriorLowPower e γ u*((shortInteriorHighSlope (-e) γ 1 u)^2-shortInteriorHighSlope (-e) γ 1 u+u*deriv (shortInteriorHighSlope (-e) γ 1) u):=by
  rw [shortInteriorLowPower_eq]
  let f:=shortInteriorHighFactor (-e) γ 1
  let c:=shortInteriorLog 1^(-γ)
  have hF:∀v>0,deriv (fun u=>c*f u) v=c*deriv f v:=by intro v hv;exact ((shortInteriorHighFactor_hasDeriv (-e) γ 1 hv).const_mul c).deriv
  have h1:=hF u hu
  have h2:deriv (deriv (fun u=>c*f u)) u=c*deriv (deriv f) u:=by
    have hE:deriv (fun u=>c*f u)=ᶠ[𝓝 u] fun v=>c*deriv f v:=(eventually_gt_nhds hu).mono (fun v hv=>hF v hv)
    rw [hE.deriv_eq]
    have hS:ContDiffOn ℝ ∞ (deriv f) (Ioi 0):=(shortInteriorHighFactor_smooth _ _ _).deriv_of_isOpen isOpen_Ioi (by simp)
    exact (((hS.differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt.const_mul c).deriv
  change u*deriv (fun u=>c*f u) u=_ ∧ u^2*deriv (deriv (fun u=>c*f u)) u=_
  rw [h1,h2]
  constructor
  · calc
      _=c*(u*deriv f u):=by ring
      _=_:=by rw [shortInteriorHighFactor_deriv hu];unfold c;ring
  · calc
      _=c*(u^2*deriv (deriv f) u):=by ring
      _=_:=by rw [shortInteriorHighFactor_deriv2 hu];unfold c;ring

theorem shortInteriorLowSlope_control (e γ:ℝ):∃C>0,∃R≥1,
    (∀u≥R,|shortInteriorHighSlope (-e) γ 1 u|≤C ∧ u* |deriv (shortInteriorHighSlope (-e) γ 1) u|≤C*|shortInteriorHighSlope (-e) γ 1 u|) ∧
    (0<e→∀u≥R,0≤ shortInteriorHighSlope (-e) γ 1 u) ∧
    (e<0→∀u≥R,shortInteriorHighSlope (-e) γ 1 u≤0) ∧
    (e=0→(0≤γ→∀u≥R,shortInteriorHighSlope (-e) γ 1 u≤0) ∧ (γ≤0→∀u≥R,0≤ shortInteriorHighSlope (-e) γ 1 u)):=by
  by_cases he:e=0
  · subst e
    refine ⟨|γ|+6,by positivity,1,le_rfl,?_,by simp,by simp,?_⟩
    · intro u hu
      have hu0:0<u:=by linarith
      have hP:=shortInteriorLogSlope_bounds hu0
      have hB:=shortInteriorHighSlope_bound (A:=1) (by norm_num) hu0 0 γ
      rw [neg_zero]
      simp only [abs_zero,zero_add,one_mul] at hB
      refine ⟨hB.1.trans (by linarith),hB.2.trans ?_⟩
      unfold shortInteriorHighSlope
      rw [neg_zero,zero_sub,abs_neg,abs_mul,one_mul,abs_of_pos hP.1]
      nlinarith [mul_nonneg (abs_nonneg γ) hP.1.le]
    · intro _
      constructor <;> intro hγ u hu <;> unfold shortInteriorHighSlope <;> simp only [neg_zero,zero_sub,one_mul]
      · exact neg_nonpos.mpr (mul_nonneg hγ (shortInteriorLogSlope_bounds (by linarith:0<u)).1.le)
      · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hγ (shortInteriorLogSlope_bounds (by linarith:0<u)).1.le)
  · obtain ⟨R,hR⟩:=eventually_atTop.mp ((actualLogLevel_atTop 1).eventually_ge_atTop (2*|γ|/|e|))
    let C:=|e|+|γ|+10*|γ|/|e|+1
    have he':0< |e|:=abs_pos.mpr he
    have hC:0<C:=by unfold C;positivity
    let S:=max R 1
    have hS:1≤S:=le_max_right _ _
    have hBound:∀u≥S,|γ| *shortInteriorLogSlope u≤|e|/2:=by
      intro u hu
      have hu0:0<u:=by linarith
      have H:=hR u ((le_max_left R 1).trans hu)
      refine (mul_le_mul_of_nonneg_left (shortInteriorLogSlope_bounds hu0).2 (abs_nonneg γ)).trans ?_
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (shortInteriorLog_pos u)).2
      have HH:2*|γ|≤ shortInteriorLog u*|e|:=(div_le_iff₀ he').mp H
      nlinarith
    have hdiff:∀u≥S,|shortInteriorHighSlope (-e) γ 1 u-e|≤|e|/2:=by
      intro u hu
      unfold shortInteriorHighSlope
      rw [neg_neg,one_mul,show e-γ*shortInteriorLogSlope u-e=-(γ*shortInteriorLogSlope u) by ring,abs_neg,abs_mul,abs_of_pos (shortInteriorLogSlope_bounds (by linarith:0<u)).1]
      exact hBound u hu
    refine ⟨C,hC,S,hS,?_,?_,?_,by simp [he]⟩
    · intro u hu
      have hu0:0<u:=by linarith
      have H:=shortInteriorHighSlope_bound (A:=1) (by norm_num) hu0 (-e) γ
      simp only [abs_neg,one_mul] at H
      have hC1:|e|+|γ|≤C:=by unfold C;linarith [show 0≤10*|γ|/|e| by positivity]
      have hL:|e|/2≤|shortInteriorHighSlope (-e) γ 1 u|:=by
        have HA:=abs_add_le (shortInteriorHighSlope (-e) γ 1 u) (e-shortInteriorHighSlope (-e) γ 1 u)
        rw [show shortInteriorHighSlope (-e) γ 1 u+(e-shortInteriorHighSlope (-e) γ 1 u)=e by ring,abs_sub_comm e] at HA
        linarith [hdiff u hu]
      refine ⟨H.1.trans hC1,H.2.trans ?_⟩
      calc
        _≤5*|γ|:=mul_le_of_le_one_right (by positivity) (shortInteriorLogSlope_le_one hu0)
        _=(10*|γ|/|e|)*(|e|/2):=by field_simp;ring
        _≤C*|shortInteriorHighSlope (-e) γ 1 u|:=mul_le_mul (by unfold C;linarith [abs_nonneg e,abs_nonneg γ]) hL (by positivity) hC.le
    · intro h u hu
      have H:=hdiff u hu
      rw [abs_of_pos h,abs_le] at H;linarith [H.1]
    · intro h u hu
      have H:=hdiff u hu
      rw [abs_of_neg h,abs_le] at H;linarith [H.2]

end
end R532
