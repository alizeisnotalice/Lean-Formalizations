module
public import R532.ShortInteriorTest
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem shortInterior_sin_lower {b:ℝ}(hb:0≤b)(hb':b≤1/2):b/2≤Real.sin b:=by
  have H:=Real.mul_le_sin hb (show b≤Real.pi/2 by linarith [Real.pi_gt_three])
  have H':1/2≤2/Real.pi:=(le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  exact (show b/2≤2/Real.pi*b by nlinarith [mul_le_mul_of_nonneg_right H' hb]).trans H

theorem shortInterior_phase_im_lower {a b:ℝ}(ha:|a|≤1/4)(hb:0≤b)(hb':b≤1/2):
    b/4≤(Complex.exp ((a:ℂ)*Complex.I)*(Complex.exp ((b:ℂ)*Complex.I)-1)).im:=by
  let A:=Complex.exp ((a:ℂ)*Complex.I)
  let B:=Complex.exp ((b:ℂ)*Complex.I)-1
  have hA:‖A-1‖≤1/4:=by
    unfold A
    rw [mul_comm]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by simpa only [Real.norm_eq_abs] using ha)
  have hB:‖B‖≤b:=by
    unfold B
    rw [mul_comm]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_of_nonneg hb)
  have hBI:B.im=Real.sin b:=by
    unfold B
    simp [Complex.exp_im,Complex.mul_im]
  have hE:‖A*B-B‖≤b/4:=by
    rw [←sub_one_mul,norm_mul]
    exact (mul_le_mul hA hB (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hI:|((A*B).im-B.im)|≤b/4:=by
    simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (A*B-B)).trans hE
  change b/4≤(A*B).im
  linarith [(abs_le.mp hI).1,shortInterior_sin_lower hb hb']

theorem shortInterior_phase_range {α A t x η:ℝ}(hα:0<α)(hα1:α≤1)(hA:0<A)
    (ht:0≤t)(ht':t≤(1/4)*A^(-α))(hx:|x|≤1/(8*A))
    (hη:A/4≤|2*Real.pi*η|∧|2*Real.pi*η|≤2*A):
    |2*Real.pi*η*x|≤1/4 ∧ 0≤t*|2*Real.pi*η|^α ∧ t*|2*Real.pi*η|^α≤1/2:=by
  refine ⟨?_,by positivity,?_⟩
  · rw [abs_mul]
    calc
      _≤(2*A)*(1/(8*A)):=mul_le_mul hη.2 hx (abs_nonneg _) (by positivity)
      _=1/4:=by field_simp <;> ring
  · have H:=Real.rpow_le_rpow (abs_nonneg (2*Real.pi*η)) hη.2 hα.le
    have h2: (2:ℝ)^α≤2:=by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num:1≤(2:ℝ)) hα1
    calc
      _≤((1/4)*A^(-α))*((2*A)^α):=mul_le_mul ht' H (by positivity) (by positivity)
      _=(1/4)*2^α:=by
        rw [Real.mul_rpow (by norm_num:0≤(2:ℝ)) hA.le,Real.rpow_neg hA.le]
        field_simp [Real.rpow_pos_of_pos hA α |>.ne']
      _≤1/2:=by linarith

end
end R532
