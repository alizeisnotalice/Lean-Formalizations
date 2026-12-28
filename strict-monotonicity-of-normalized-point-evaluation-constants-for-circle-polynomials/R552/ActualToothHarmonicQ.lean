module
public import R552.ActualToothInverseBoundaryLimit
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial InnerProductSpace
open scoped ENNReal BigOperators ComplexConjugate

def stripCayley (v : ℂ) : ℂ := Complex.I*((1-v)/(1+v))

def stripTan (z : ℂ) : ℂ := stripCayley (periodicExp (z/2))

theorem stripCayley_im (v : ℂ) : (stripCayley v).im=(1-‖v‖^2)/‖1+v‖^2 := by
  unfold stripCayley
  rw [Complex.mul_im]
  simp only [Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add]
  rw [Complex.div_re,Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq v,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_add,zero_sub]
  congr 1
  ring

theorem stripTan_im_positive {z : ℂ} (hz : z∈upperHalfPlane) : 0<(stripTan z).im := by
  have hz' : z/2∈upperHalfPlane := by
    change 0<(z/2).im
    have H : z/2=z*((1/2:ℝ):ℂ) := by push_cast; ring
    rw [H,Complex.mul_im]; simp
    exact hz
  have hv := periodicExp_norm_lt hz'
  have hne : 1+periodicExp (z/2)≠0 := by
    intro h
    have he : periodicExp (z/2)=-1 := by linear_combination h
    rw [he,norm_neg,norm_one] at hv; linarith
  rw [stripTan,stripCayley_im]
  exact div_pos (by nlinarith [norm_nonneg (periodicExp (z/2))]) (sq_pos_of_pos (norm_pos_iff.mpr hne))

theorem actual_stripTan_analyticAt {z : ℂ} (hz : z∈upperHalfPlane) : AnalyticAt ℂ stripTan z := by
  have hz' : z/2∈upperHalfPlane := by
    change 0<(z/2).im
    have H : z/2=z*((1/2:ℝ):ℂ) := by push_cast; ring
    rw [H,Complex.mul_im]; simp
    exact hz
  have hv := periodicExp_norm_lt hz'
  have hne : 1+periodicExp (z/2)≠0 := by
    intro h
    have he : periodicExp (z/2)=-1 := by linear_combination h
    rw [he,norm_neg,norm_one] at hv; linarith
  have hE : AnalyticAt ℂ (fun z : ℂ => periodicExp (z/2)) z :=
    analyticAt_cexp.comp ((analyticAt_id.div_const (c:=(2:ℂ))).mul analyticAt_const)
  unfold stripTan stripCayley
  exact analyticAt_const.mul ((analyticAt_const.sub hE).div (analyticAt_const.add hE) hne)

theorem stripTan_eq_tan {z : ℂ} (hz : z∈upperHalfPlane) : stripTan z=Complex.tan (z/4) := by
  let a := Complex.exp (z/4*Complex.I)
  have ha : a≠0 := Complex.exp_ne_zero _
  have hsq : a^2=periodicExp (z/2) := by unfold a periodicExp; rw [pow_two,←Complex.exp_add]; congr 1; ring
  have hz' : z/2∈upperHalfPlane := by
    change 0<(z/2).im
    have H : z/2=z*((1/2:ℝ):ℂ) := by push_cast; ring
    rw [H,Complex.mul_im]; simp
    exact hz
  have hv := periodicExp_norm_lt hz'
  have hne : 1+a^2≠0 := by
    intro h; rw [hsq] at h
    have he : periodicExp (z/2)=-1 := by linear_combination h
    rw [he,norm_neg,norm_one] at hv; linarith
  unfold stripTan stripCayley Complex.tan Complex.sin Complex.cos
  rw [←hsq,neg_mul,Complex.exp_neg]
  change Complex.I*((1-a^2)/(1+a^2))=((a⁻¹-a)*Complex.I/2)/((a+a⁻¹)/2)
  have hden : a+a⁻¹≠0 := by intro h; apply hne; field_simp [ha] at h; linear_combination h
  field_simp [ha,hne,hden]
  ring_nf
  field_simp [hne]
  ring

def toothQLog (n : ℕ) (hn : 0<n) (p : StrictExponent) (w : ℂ) : ℂ :=
  Complex.log (stripTan (actualToothInverse n hn p w))

def toothQ (n : ℕ) (hn : 0<n) (p : StrictExponent) (w : ℂ) : ℝ := (toothQLog n hn p w).im

theorem toothQ_range {n : ℕ} (hn : 0<n) (p : StrictExponent) {w : ℂ}
    (hw : w∈actualToothDomain n p) : 0<toothQ n hn p w ∧ toothQ n hn p w<Real.pi := by
  have h := stripTan_im_positive (actualToothInverse_right hn p hw).1
  unfold toothQ toothQLog
  rw [Complex.log_im]
  refine ⟨?_,Complex.arg_lt_pi_iff.mpr (Or.inr h.ne')⟩
  by_contra! H
  have H' := Complex.arg_nonneg_iff.mpr h.le
  have he := le_antisymm H H'
  exact h.ne' (Complex.arg_eq_zero_iff.mp he).2

theorem toothQLog_analytic {n : ℕ} (hn : 0<n) (p : StrictExponent) : AnalyticOnNhd ℂ (toothQLog n hn p) (actualToothDomain n p) := by
  intro w hw
  have hz := (actualToothInverse_right hn p hw).1
  have hs := stripTan_im_positive hz
  have hA : AnalyticAt ℂ (fun v => stripTan (actualToothInverse n hn p v)) w :=
    (actual_stripTan_analyticAt hz).comp (actualToothInverse_analytic hn p w hw)
  exact hA.clog (Or.inr hs.ne')

theorem toothQ_harmonic {n : ℕ} (hn : 0<n) (p : StrictExponent) : HarmonicOnNhd (toothQ n hn p) (actualToothDomain n p) := by
  intro w hw
  exact (toothQLog_analytic hn p w hw).harmonicAt_im
end R552
