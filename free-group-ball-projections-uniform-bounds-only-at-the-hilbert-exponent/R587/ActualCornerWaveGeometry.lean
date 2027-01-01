module
public import R587.ActualCornerWaveReplacement
@[expose] public section
noncomputable section
namespace R587
open Complex

theorem cornerPhase_chord_lower {x:ℝ}(hx:|x|≤Real.pi):|x|/2≤‖1-toeplitzPhase x‖:=by
  have H:=cornerPhase_diff_norm (x/2) (x/2)
  rw [show x/2+x/2=x by ring,sub_self,show toeplitzPhase 0=1 by simp [toeplitzPhase],norm_sub_rev] at H
  rw [H]
  have h₁:|x/2|≤Real.pi/2:=by rwa [abs_div,abs_of_pos (by norm_num:0<(2:ℝ)),div_le_div_iff_of_pos_right (by norm_num)]
  have h:=Real.mul_abs_le_abs_sin h₁
  rw [abs_div,abs_of_pos (by norm_num:0<(2:ℝ))] at h
  have hC:(1/2:ℝ)≤2/Real.pi:=(le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have H':(1/2:ℝ)*(|x|/2)≤|Real.sin (x/2)|:=
    (mul_le_mul_of_nonneg_right hC (by positivity)).trans h
  linarith

theorem cornerPhase_pi:toeplitzPhase Real.pi= -1:=by
  apply Complex.ext <;> simp [toeplitzPhase,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,Real.cos_pi,Real.sin_pi]

theorem cornerPhase_add_pi (x:ℝ):toeplitzPhase (x+Real.pi)= -toeplitzPhase x:=by
  rw [←toeplitzPhase_mul_add,cornerPhase_pi,mul_neg,mul_one]

theorem cornerPhase_sub_pi (x:ℝ):toeplitzPhase (x-Real.pi)= -toeplitzPhase x:=by
  rw [sub_eq_add_neg,←toeplitzPhase_mul_add,toeplitzPhase_neg,cornerPhase_pi,star_neg,star_one,mul_neg,mul_one]

theorem cornerPhase_reverse_chord {x:ℝ}(hx:|x|≤5/3):
    (1/3:ℝ)≤‖1+toeplitzPhase x‖:=by
  have H:=norm_sub_le (2:ℂ) (1-toeplitzPhase x)
  rw [show (2:ℂ)-(1-toeplitzPhase x)=1+toeplitzPhase x by ring] at H
  have H':‖(2:ℂ)‖≤‖1+toeplitzPhase x‖+‖1-toeplitzPhase x‖:=by
    have H:=norm_add_le (1+toeplitzPhase x) (1-toeplitzPhase x)
    rwa [show 1+toeplitzPhase x+(1-toeplitzPhase x)=(2:ℂ) by ring] at H
  rw [Complex.norm_ofNat] at H'
  linarith [toeplitzPhase_chord x]

theorem cornerCot_central {η:ℝ}(hη:|η|≤Real.pi/4):
    |Real.cos (Real.pi/2+η)/Real.sin (Real.pi/2+η)|≤2 * |η|:=by
  have hCos:1/2≤Real.cos η:=by
    have H:=Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg η) (by linarith [Real.pi_pos]:Real.pi/4≤Real.pi) hη
    rw [Real.cos_abs,Real.cos_pi_div_four] at H
    have hS:1≤Real.sqrt 2:=by simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤2 by norm_num)
    linarith
  simp only [Real.cos_add,Real.sin_add,Real.cos_pi_div_two,Real.sin_pi_div_two,zero_mul,one_mul,zero_sub,zero_add,add_zero,
    abs_div,abs_neg,abs_of_pos (by linarith:0<Real.cos η)]
  apply (div_le_iff₀ (by linarith:0<Real.cos η)).mpr
  have H:|Real.sin η|≤|η|:=Real.abs_sin_le_abs
  nlinarith [mul_nonneg (abs_nonneg η) (sub_nonneg.mpr hCos)]

def cornerUsefulPlus (δ s η:ℝ):ℂ:=blaschkeWave δ (toeplitzPhase (s+η))
def cornerUsefulMinus (δ s η:ℝ):ℂ:=blaschkeWave δ (toeplitzPhase (s-η))
def cornerReversePlus (δ s η:ℝ):ℂ:=blaschkeWave δ (-toeplitzPhase (s+η))
def cornerReverseMinus (δ s η:ℝ):ℂ:=blaschkeWave δ (-toeplitzPhase (s-η))
def cornerTwoWave (δ s η:ℝ):ℂ:=1+cornerUsefulPlus δ s η+cornerUsefulMinus δ s η

theorem cornerReverse_bound {δ s η:ℝ}(hδ:0<δ)(hδ1:δ≤1/2)(hs:|s|≤1/25)(hη:|η|≤Real.pi/2):
    ‖cornerReversePlus δ s η‖≤12*δ ∧ ‖cornerReverseMinus δ s η‖≤12*δ:=by
  have hP:|s+η|≤5/3:=(abs_add_le s η).trans (by linarith [Real.pi_lt_d2])
  have hM:|s-η|≤5/3:=by rw [sub_eq_add_neg];exact (abs_add_le s (-η)).trans (by rw [abs_neg];linarith [Real.pi_lt_d2])
  have H (x:ℝ)(hx:|x|≤5/3):‖blaschkeWave δ (-toeplitzPhase x)‖≤12*δ:=by
    have h:=blaschkeWave_chord_le hδ hδ1 (z:= -toeplitzPhase x) (by rw [norm_neg,toeplitzPhase_norm])
    rw [sub_neg_eq_add] at h
    have H:=mul_le_mul_of_nonneg_left (cornerPhase_reverse_chord hx) (norm_nonneg (blaschkeWave δ (-toeplitzPhase x)))
    linarith
  exact ⟨H _ hP,H _ hM⟩

theorem cornerUseful_far {δ h s η:ℝ}(hδ:0<δ)(hδ1:δ≤1/2)(hh:0<h)(hh1:h≤1/100)
    (hs:|s|≤4*h)(hη:|η|≤Real.pi/2)(hFar:12*h < |η|):
    ‖cornerUsefulPlus δ s η‖ * |η|≤12*δ ∧ ‖cornerUsefulMinus δ s η‖ * |η|≤12*δ:=by
  have hc (x:ℝ)(hx:|x|≤Real.pi)(hL:(2/3:ℝ)*|η|≤|x|):‖blaschkeWave δ (toeplitzPhase x)‖ * |η|≤12*δ:=by
    have h:=blaschkeWave_chord_le hδ hδ1 (toeplitzPhase_norm x)
    have h' :=cornerPhase_chord_lower hx
    have hC:(1/3:ℝ)*|η|≤‖1-toeplitzPhase x‖:=by linarith
    have hM:=mul_le_mul_of_nonneg_left hC (norm_nonneg (blaschkeWave δ (toeplitzPhase x)))
    linarith
  have hP:|s+η|≤Real.pi:=(abs_add_le s η).trans (by linarith [Real.pi_gt_three])
  have hM:|s-η|≤Real.pi:=by rw [sub_eq_add_neg];exact (abs_add_le s (-η)).trans (by rw [abs_neg];linarith [Real.pi_gt_three])
  have hPL:(2/3:ℝ)*|η|≤|s+η|:=by
    have H:=abs_sub_abs_le_abs_sub η (-s)
    rw [abs_neg,sub_neg_eq_add,add_comm] at H
    linarith
  have hML:(2/3:ℝ)*|η|≤|s-η|:=by
    have H:=abs_sub_abs_le_abs_sub η s
    rw [abs_sub_comm η s] at H
    linarith
  exact ⟨hc _ hP hPL,hc _ hM hML⟩

end R587
