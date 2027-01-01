module
public import R604.ActualCurveHilbert

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

def curveInner (m:ℝ):ℝ:=(Real.sqrt m)⁻¹

def curveLogWeight (m s:ℝ):ℝ:=Real.log m/(4*Real.pi*s)

theorem curveInner_bounds {m:ℝ} (hm:1<m) (hlog:100≤Real.log m):
    0<curveInner m ∧ curveInner m<1/4 ∧ m⁻¹<curveInner m/2 ∧
      Real.log ((1/4)/curveInner m)≥Real.log m/4 :=by
  have hm0:0<m:=by linarith
  have hSq:0<Real.sqrt m:=Real.sqrt_pos.mpr hm0
  have hA:0<curveInner m:=inv_pos.mpr hSq
  have hLogA:Real.log (curveInner m)=-(Real.log m/2):=by rw [curveInner,Real.log_inv,Real.log_sqrt hm0.le]
  have hLog4:Real.log 4≤3:=by linarith [Real.log_le_sub_one_of_pos (by norm_num:0<(4:ℝ))]
  have hA4:curveInner m<1/4:=by
    by_contra! H
    have H':=Real.log_le_log (by norm_num:0<(1/4:ℝ)) H
    rw [show (1/4:ℝ)=4⁻¹ by norm_num,Real.log_inv,hLogA] at H'
    linarith
  have hSq4:2<Real.sqrt m:=by
    by_contra! H
    have HH:1/2≤curveInner m:=by
      unfold curveInner
      simpa only [one_div] using (inv_le_inv₀ (by norm_num:0<(2:ℝ)) hSq).mpr H
    linarith
  have hA2:m⁻¹<curveInner m/2:=by
    unfold curveInner
    have H:Real.sqrt m*Real.sqrt m=m:=Real.mul_self_sqrt hm0.le
    have H':2*Real.sqrt m<m:=by nlinarith [mul_lt_mul_of_pos_right hSq4 hSq]
    field_simp
    nlinarith
  refine ⟨hA,hA4,hA2,?_⟩
  rw [Real.log_div (by norm_num) hA.ne',hLogA,show (1/4:ℝ)=4⁻¹ by norm_num,Real.log_inv]
  linarith

theorem curveLog_point {m:ℕ} (hm:1<(m:ℝ)) (hlog:100≤Real.log (m:ℝ))
    (q:Fin 1→Fin m) {x:Ambient 2}
    (hx:x∈curveStrip (curveInner m) (1/4) (1/(10*(m:ℝ))) (gridSlope q 0)):
    curveLogWeight m (x 0)≤lineAverage (gridDirection q) (x 0) (curveInput m) x ∧
    curveLogWeight m (x 0)≤‖lineHilbertTruncation (gridDirection q) (x 0/4) (curveInput m) x‖:=by
  obtain ⟨hA,hA4,hA2,hMass⟩:=curveInner_bounds hm hlog
  have hs:0<x 0:=hA.trans hx.1
  have hs1:x 0<1:=by linarith [hx.2.1]
  have hsm:(m:ℝ)⁻¹<x 0/2:=by linarith [hx.1]
  have hLogA:Real.log (curveInner m)=-(Real.log (m:ℝ)/2):=by rw [curveInner,Real.log_inv,Real.log_sqrt (by positivity)]
  have hLogS:=Real.log_le_log hA hx.1.le
  rw [hLogA] at hLogS
  have hLog2:Real.log 2≤1:=by linarith [Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
  have hLog:Real.log ((m:ℝ)*x 0/2)-4≥Real.log (m:ℝ)/4:=by
    rw [Real.log_div (by positivity) (by norm_num),Real.log_mul (by positivity) hs.ne']
    linarith
  have hL:Real.log (m:ℝ)/4≤Real.log ((m:ℝ)*x 0/2):=by linarith
  constructor
  · apply (curvePositive_lower hm q hx hs hs1 hsm).trans' 
    unfold curveLogWeight
    rw [show 4*Real.pi*x 0=4*(Real.pi*x 0) by ring,←div_div]
    have hC:2*x 0≤Real.pi*x 0:=mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) hs.le
    exact (div_le_div_of_nonneg_left (by linarith) (by positivity) hC).trans (div_le_div_of_nonneg_right hL (by positivity))
  · apply (curveHilbert_lower hm q hx hs hs1 hsm).trans'
    unfold curveLogWeight
    rw [show 4*Real.pi*x 0=4*(Real.pi*x 0) by ring,←div_div]
    exact div_le_div_of_nonneg_right hLog (by positivity)

/-- Exact weighted mass on disjoint actual strips in the target plane.
This integrates the full radial interval, not a one-scale estimate. -/
theorem curveLog_strip_mass {m:ℕ} (hm:1<(m:ℝ)) (hlog:100≤Real.log (m:ℝ))
    (G:Finset (Fin 1→Fin m)):
    ENNReal.ofReal ((G.card:ℝ)*(Real.log (m:ℝ))^3/(320*Real.pi^2*(m:ℝ)))≤
      ∫⁻x in ⋃q∈G,curveStrip (curveInner m) (1/4) (1/(10*(m:ℝ))) (gridSlope q 0),
        ENNReal.ofReal ((curveLogWeight m (x 0))^2) ∂volume:=by
  obtain ⟨hA,hA4,hA2,hMass⟩:=curveInner_bounds hm hlog
  have hm0:0<(m:ℝ):=by linarith
  have hmN:0<m:=by exact_mod_cast hm0
  have hD:0<1/(10*(m:ℝ)):=by positivity
  have hSmall:2*(1/(10*(m:ℝ)))≤1/(m:ℝ):=by field_simp <;> norm_num
  rw [curveStrips_lintegral hmN hA.le hD hSmall G (w:=fun s=>ENNReal.ofReal ((curveLogWeight m s)^2)) (by unfold curveLogWeight;fun_prop)]
  let C:ℝ:=(Real.log (m:ℝ))^2/(80*Real.pi^2*(m:ℝ))
  have hC:0≤C:=by dsimp [C];positivity
  have hEq:(∫⁻s in Ioo (curveInner m) (1/4),ENNReal.ofReal (curveLogWeight m s^2)*
      ENNReal.ofReal (2*(1/(10*(m:ℝ)))*s))=
      ENNReal.ofReal C*ENNReal.ofReal (Real.log ((1/4)/curveInner m)):=by
    have H:(∫⁻s in Ioo (curveInner m) (1/4),ENNReal.ofReal (curveLogWeight m s^2)*
        ENNReal.ofReal (2*(1/(10*(m:ℝ)))*s))=
        ∫⁻s in Ioo (curveInner m) (1/4),ENNReal.ofReal C*ENNReal.ofReal s⁻¹:=by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs0:0<s:=hA.trans hs.1
      rw [←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul hC]
      congr 1
      unfold curveLogWeight C
      field_simp
      <;> ring
    rw [H,lintegral_const_mul _ (by fun_prop),curve_inv_lintegral hA hA4]
  rw [hEq,←ENNReal.ofReal_mul hC,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity:(0:ℝ)≤G.card)]
  apply ENNReal.ofReal_le_ofReal
  calc _=(G.card:ℝ)*(C*(Real.log (m:ℝ)/4)):=by unfold C;ring
       _≤_:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMass hC) (by positivity)

end
end R604
