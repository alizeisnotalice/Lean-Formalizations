module
public import R587.ActualCornerWaveGeometry
@[expose] public section
noncomputable section
namespace R587
open Complex

theorem cornerWaveF_plus (δ t tj θ:ℝ):
    cornerWaveF δ (tj+Real.pi/2) (tj-Real.pi/2) (toeplitzPhase (t+θ))=
      cornerUsefulPlus δ (t-tj) (θ-Real.pi/2)+cornerReversePlus δ (t-tj) (θ-Real.pi/2):=by
  unfold cornerWaveF cornerUsefulPlus cornerReversePlus
  rw [toeplitzPhase_mul_add,toeplitzPhase_mul_add]
  congr 1
  · congr 1;ring
  · rw [show -(tj-Real.pi/2)+(t+θ)=(t-tj+(θ-Real.pi/2))+Real.pi by ring,cornerPhase_add_pi]

theorem cornerWaveF_minus (δ t tj θ:ℝ):
    cornerWaveF δ (tj+Real.pi/2) (tj-Real.pi/2) (toeplitzPhase (t-θ))=
      cornerUsefulMinus δ (t-tj) (θ-Real.pi/2)+cornerReverseMinus δ (t-tj) (θ-Real.pi/2):=by
  unfold cornerWaveF cornerUsefulMinus cornerReverseMinus
  rw [toeplitzPhase_mul_add,toeplitzPhase_mul_add]
  rw [show -(tj+Real.pi/2)+(t-θ)=(t-tj-(θ-Real.pi/2))-Real.pi by ring,cornerPhase_sub_pi]
  rw [show -(tj-Real.pi/2)+(t-θ)=t-tj-(θ-Real.pi/2) by ring]
  ring

theorem cornerWaveError_central {δ h s η:ℝ}(hδ:0<δ)(hδ1:δ≤1/2)(hh:0<h)(hh1:h≤1/100)
    (hs:|s|≤4*h)(hη:|η|≤Real.pi/4):
    let θ:=Real.pi/2+η
    let A:=cornerUsefulPlus δ s η
    let B:=cornerUsefulMinus δ s η
    let R:=cornerReversePlus δ s η
    let S:=cornerReverseMinus δ s η
    ‖R+S+Complex.I*((Real.cos θ/Real.sin θ:ℝ):ℂ)*(B+S-(A+R))‖≤
      120*δ+24*h*(‖A‖+‖B‖):=by
  dsimp only
  let θ:=Real.pi/2+η
  let A:=cornerUsefulPlus δ s η
  let B:=cornerUsefulMinus δ s η
  let R:=cornerReversePlus δ s η
  let S:=cornerReverseMinus δ s η
  let C:=Real.cos θ/Real.sin θ
  have hC:=cornerCot_central hη
  have hη1:|η|≤1:=hη.trans (by linarith [Real.pi_lt_four])
  obtain ⟨hR,hS⟩:=cornerReverse_bound hδ hδ1 (show |s|≤1/25 by linarith) (hη.trans (by linarith [Real.pi_pos]))
  change ‖R+S+Complex.I*(C:ℂ)*(B+S-(A+R))‖≤_
  have H:‖R+S+Complex.I*(C:ℂ)*(B+S-(A+R))‖≤
      ‖R‖+‖S‖+|C| * (‖B‖+‖S‖+ (‖A‖+‖R‖)):=by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (norm_add_le _ _) (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))) (abs_nonneg _))
  have Hconst:‖R‖+‖S‖+|C| * (‖S‖+‖R‖)≤72*δ:=by
    have hC2:|C|≤2:=by linarith
    have H:=mul_le_mul hC2 (show ‖S‖+‖R‖≤24*δ by linarith) (by positivity) (by norm_num:0≤(2:ℝ))
    linarith
  have Huse:|C| * (‖A‖+‖B‖)≤48*δ+24*h*(‖A‖+‖B‖):=by
    by_cases hNear:|η|≤12*h
    · have hc':|C|≤24*h:=by linarith
      exact (mul_le_mul_of_nonneg_right hc' (by positivity)).trans (by linarith)
    · have hc:=cornerUseful_far hδ hδ1 hh hh1 hs (hη.trans (by linarith [Real.pi_pos])) (lt_of_not_ge hNear)
      have H:=mul_le_mul_of_nonneg_right hC (show 0≤‖A‖+‖B‖ by positivity)
      nlinarith [hc.1,hc.2,mul_nonneg hh.le (show 0≤‖A‖+‖B‖ by positivity)]
  linarith [H.trans (by
    have hE:‖R‖+‖S‖+|C| * (‖B‖+‖S‖+(‖A‖+‖R‖))=
      (‖R‖+‖S‖+|C| * (‖S‖+‖R‖))+|C| * (‖A‖+‖B‖):=by ring
    rw [hE])]

theorem cornerWave_endpoint_chords {s η:ℝ}(hs:|s|≤1/25)(hη:|η|≤Real.pi/2)(hFar:Real.pi/4< |η|):
    (1/3:ℝ)≤‖1-toeplitzPhase (s+η)‖ ∧ (1/3:ℝ)≤‖1-toeplitzPhase (s-η)‖ ∧
      (1/3:ℝ)≤‖1+toeplitzPhase (s+η)‖ ∧ (1/3:ℝ)≤‖1+toeplitzPhase (s-η)‖:=by
  have hP:|s+η|≤5/3:=(abs_add_le s η).trans (by linarith [Real.pi_lt_d2])
  have hM:|s-η|≤5/3:=by rw [sub_eq_add_neg];exact (abs_add_le s (-η)).trans (by rw [abs_neg];linarith [Real.pi_lt_d2])
  have hPL:(2/3:ℝ)≤ |s+η|:=by
    have H:=abs_sub_abs_le_abs_sub η (-s)
    rw [abs_neg,sub_neg_eq_add,add_comm] at H
    linarith [Real.pi_gt_three]
  have hML:(2/3:ℝ)≤ |s-η|:=by
    have H:=abs_sub_abs_le_abs_sub η s
    rw [abs_sub_comm η s] at H
    linarith [Real.pi_gt_three]
  exact ⟨by linarith [cornerPhase_chord_lower (hP.trans (by linarith [Real.pi_gt_three]))],
    by linarith [cornerPhase_chord_lower (hM.trans (by linarith [Real.pi_gt_three]))],
    cornerPhase_reverse_chord hP,cornerPhase_reverse_chord hM⟩

theorem cornerWaveF_endpoint_diff {δ s η:ℝ}(hδ:0<δ)(hδ1:δ≤1/2)(hs:|s|≤1/25)
    (hη:|η|≤Real.pi/2)(hFar:Real.pi/4< |η|):
    ‖cornerUsefulMinus δ s η+cornerReverseMinus δ s η-
       (cornerUsefulPlus δ s η+cornerReversePlus δ s η)‖≤288*δ* |Real.sin (Real.pi/2+η)|:=by
  obtain ⟨hP,hM,hRP,hRM⟩:=cornerWave_endpoint_chords hs hη hFar
  have hΦ:‖toeplitzPhase (s+η)-(-toeplitzPhase (s-η))‖=2* |Real.sin (Real.pi/2+η)|:=by
    have H:=cornerPhase_diff_norm (s-Real.pi/2) (Real.pi/2+η)
    rw [show s-Real.pi/2+(Real.pi/2+η)=s+η by ring,
      show s-Real.pi/2-(Real.pi/2+η)=s-η-Real.pi by ring,cornerPhase_sub_pi] at H
    exact H
  have hΦ':‖(-toeplitzPhase (s+η))-toeplitzPhase (s-η)‖=2* |Real.sin (Real.pi/2+η)|:=by
    rw [show -toeplitzPhase (s+η)-toeplitzPhase (s-η)=-(toeplitzPhase (s+η)-(-toeplitzPhase (s-η))) by ring,norm_neg,hΦ]
  have H₁:=blaschkeWave_sub_far hδ hδ1 (d:=1/3) (by norm_num) (toeplitzPhase_norm (s+η)) 
    (show ‖-toeplitzPhase (s-η)‖=1 by rw [norm_neg,toeplitzPhase_norm]) hP (by simpa [sub_neg_eq_add] using hRM)
  have H₂:=blaschkeWave_sub_far hδ hδ1 (d:=1/3) (by norm_num)
    (show ‖-toeplitzPhase (s+η)‖=1 by rw [norm_neg,toeplitzPhase_norm])
    (toeplitzPhase_norm (s-η)) (by simpa [sub_neg_eq_add] using hRP) hM
  rw [hΦ] at H₁
  rw [hΦ'] at H₂
  change ‖cornerUsefulPlus δ s η-cornerReverseMinus δ s η‖≤_ at H₁
  change ‖cornerReversePlus δ s η-cornerUsefulMinus δ s η‖≤_ at H₂
  rw [show cornerUsefulMinus δ s η+cornerReverseMinus δ s η-
       (cornerUsefulPlus δ s η+cornerReversePlus δ s η)=
       -(cornerUsefulPlus δ s η-cornerReverseMinus δ s η + (cornerReversePlus δ s η-cornerUsefulMinus δ s η)) by ring,norm_neg]
  norm_num at H₁ H₂
  exact (norm_add_le _ _).trans (by nlinarith)

theorem actual_cornerWaveU_error {δ h:ℝ}(hδ:0<δ)(hδ1:δ≤1/2)(hh:0<h)(hh1:h≤1/100)
    (t tj θ:ℝ)(hs:|t-tj|≤4*h)(hθ:θ∈Set.Ioo 0 Real.pi):
    ‖cornerWaveUScalar δ (tj+Real.pi/2) (tj-Real.pi/2) t (Real.cos θ)-
      cornerTwoWave δ (t-tj) (θ-Real.pi/2)‖≤
      312*δ+24*h*(‖cornerUsefulPlus δ (t-tj) (θ-Real.pi/2)‖+‖cornerUsefulMinus δ (t-tj) (θ-Real.pi/2)‖):=by
  let s:=t-tj
  let η:=θ-Real.pi/2
  let A:=cornerUsefulPlus δ s η
  let B:=cornerUsefulMinus δ s η
  let R:=cornerReversePlus δ s η
  let S:=cornerReverseMinus δ s η
  let C:=Real.cos θ/Real.sin θ
  have hη:|η|≤Real.pi/2:=by rw [abs_le];dsimp [η];constructor <;> linarith [hθ.1,hθ.2]
  have hSin:0<Real.sin θ:=Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [cornerWaveUScalar_formula hδ (by linarith) _ _ _ _ hSin.ne',cornerWaveF_plus,cornerWaveF_minus]
  change ‖1+(1-Complex.I*(C:ℂ))*(A+R)+(1+Complex.I*(C:ℂ))*(B+S)-(1+A+B)‖≤_
  rw [show 1+(1-Complex.I*(C:ℂ))*(A+R)+(1+Complex.I*(C:ℂ))*(B+S)-(1+A+B)=
    R+S+Complex.I*(C:ℂ)*(B+S-(A+R)) by ring]
  by_cases hC:|η|≤Real.pi/4
  · have H:=cornerWaveError_central hδ hδ1 hh hh1 hs hC
    dsimp [s,η] at H
    rw [show Real.pi/2+(θ-Real.pi/2)=θ by ring] at H
    exact H.trans (by linarith)
  · obtain ⟨hR,hS⟩:=cornerReverse_bound hδ hδ1 (show |s|≤1/25 by linarith) hη
    have H:=cornerWaveF_endpoint_diff hδ hδ1 (show |s|≤1/25 by linarith) hη (lt_of_not_ge hC)
    rw [show Real.pi/2+η=θ by dsimp [η];ring] at H
    have hC':|C| * ‖B+S-(A+R)‖≤288*δ:=by
      have H':=mul_le_mul_of_nonneg_left H (abs_nonneg C)
      change |C| * ‖B+S-(A+R)‖≤_ at H'
      refine H'.trans ?_
      unfold C
      rw [abs_div,abs_of_pos hSin]
      have he:|Real.cos θ|/Real.sin θ*(288*δ*Real.sin θ)=288*δ* |Real.cos θ|:=by
        field_simp
        <;> ring
      rw [he]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (by positivity:0≤288*δ)
    calc
      _≤‖R‖+‖S‖+|C| * ‖B+S-(A+R)‖:=by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
        exact add_le_add (norm_add_le _ _) le_rfl
      _≤_:=by nlinarith [norm_nonneg A,norm_nonneg B,mul_nonneg hh.le (add_nonneg (norm_nonneg A) (norm_nonneg B))]

end R587
