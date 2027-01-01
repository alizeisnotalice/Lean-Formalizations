module
public import R604.ActualCurveInput

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

def curveV {m:ℕ} (q:Fin 1→Fin m) (x:Ambient 2) (t:ℝ):ℝ:=
  curveInputReal (m:ℝ) (x-t • gridDirection q)

theorem curveV_measurable {m:ℕ} (q:Fin 1→Fin m) (x:Ambient 2):
    Measurable (curveV q x):=(curveInputReal_measurable _).comp (by fun_prop)

theorem curveV_zero_off {m:ℕ} (q:Fin 1→Fin m) (x:Ambient 2) (t:ℝ)
    (h:x 0-t≤(m:ℝ)⁻¹ ∨ 1≤x 0-t):curveV q x t=0 :=by
  apply curveInputReal_zero_off
  change x 0-t*(1:ℝ)≤(m:ℝ)⁻¹ ∨ 1≤x 0-t*(1:ℝ)
  simpa using h

theorem curveV_integrable {m:ℕ} (hm:1<(m:ℝ)) (q:Fin 1→Fin m)
    (x:Ambient 2) (hx:0<x 0) (hx1:x 0<1):Integrable (curveV q x):=by
  have hBig:Integrable ((Ioo (-1:ℝ) 1).indicator (fun _=>(m:ℝ))):=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by finiteness))
  apply hBig.mono' (curveV_measurable q x).aestronglyMeasurable
  filter_upwards [] with t
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤curveV q x t from curveInputReal_nonneg hm _)]
  by_cases ht:t∈Ioo (-1:ℝ) 1
  · rw [indicator_of_mem ht];exact curveInputReal_bound hm _
  · rw [indicator_of_notMem ht]
    have ht': t≤ -1 ∨ 1≤t:=by
      by_contra! H
      exact ht ⟨H.1,H.2⟩
    rw [curveV_zero_off q x t (ht'.elim (fun h=>Or.inr (by linarith)) (fun h=>Or.inl (by linarith [inv_nonneg.mpr (show (0:ℝ)≤m by positivity)])))]

theorem curveV_hit {m:ℕ} (hm:1<(m:ℝ)) (q:Fin 1→Fin m)
    {a b:ℝ} {x:Ambient 2} (hx:x∈curveStrip a b (1/(10*(m:ℝ))) (gridSlope q 0))
    (hs:0<x 0) (hs1:x 0<1) {t:ℝ} (ht:t∈Ioo (x 0/2) (x 0-(m:ℝ)⁻¹)):
    curveV q x t=(x 0-t)⁻¹:=by
  have hI:0<(m:ℝ)⁻¹:=inv_pos.mpr (zero_lt_one.trans hm)
  have hU:(m:ℝ)⁻¹<x 0-t:=by linarith [ht.2]
  have hU2:x 0-t<x 0/2:=by linarith [ht.1]
  have hS:x 0-t<1:=by linarith
  have hSlope:0≤gridSlope q 0:=gridSlope_nonneg _ _
  have hSlope':gridSlope q 0≤1:=(gridSlope_lt_one (by exact_mod_cast (zero_lt_one.trans hm)) q 0).le
  have hB:=hx.2.2
  have hB': |x (Fin.succ (0:Fin 1))-gridSlope q 0*x 0| < x 0/(10*(m:ℝ)):=by convert hB using 1 <;> ring
  have hC:x 0/(10*(m:ℝ))≤(m:ℝ)⁻¹:=by
    rw [div_eq_mul_inv,show (10*(m:ℝ))⁻¹=(10:ℝ)⁻¹*(m:ℝ)⁻¹ by field_simp]
    nlinarith [mul_le_mul_of_nonneg_right (show x 0*(10:ℝ)⁻¹≤1 by linarith) hI.le]
  have hHit:x-t • gridDirection q∈curveStrip (m:ℝ)⁻¹ 1 2 0:=by
    refine ⟨?_,?_,?_⟩
    · change (m:ℝ)⁻¹<x 0-t*1;simpa
    · change x 0-t*1<1;simpa
    · change |x (Fin.succ (0:Fin 1))-t*gridSlope q 0-0*(x 0-t*1)|<2*(x 0-t*1)
      rw [zero_mul,sub_zero,mul_one]
      have H:=abs_add_le (x (Fin.succ (0:Fin 1))-gridSlope q 0*x 0) ((x 0-t)*gridSlope q 0)
      rw [show x (Fin.succ (0:Fin 1))-gridSlope q 0*x 0+(x 0-t)*gridSlope q 0=
        x (Fin.succ (0:Fin 1))-t*gridSlope q 0 by ring,abs_mul,abs_of_nonneg hSlope,
        abs_of_pos (hI.trans hU)] at H
      have H':(x 0-t)*gridSlope q 0≤x 0-t:=mul_le_of_le_one_right (hI.trans hU).le hSlope'
      linarith
  unfold curveV curveInputReal
  rw [indicator_of_mem hHit]
  change (x 0-t*1)⁻¹=_
  rw [mul_one]

theorem curveV_good_integral {m:ℕ} (hm:1<(m:ℝ)) (q:Fin 1→Fin m)
    {a b:ℝ} {x:Ambient 2} (hx:x∈curveStrip a b (1/(10*(m:ℝ))) (gridSlope q 0))
    (hs:0<x 0) (hs1:x 0<1) (hsm:(m:ℝ)⁻¹ < x 0/2):
    (∫t in Ioo (x 0/2) (x 0-(m:ℝ)⁻¹),curveV q x t)=Real.log ((m:ℝ)*x 0/2):=by
  rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht=>curveV_hit hm q hx hs hs1 ht)]
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_left,show x 0-(x 0-(m:ℝ)⁻¹)=(m:ℝ)⁻¹ by ring,
    show x 0-x 0/2=x 0/2 by ring]
  rw [integral_inv_of_pos (by positivity) (by positivity)]
  congr 1
  field_simp
  <;> ring

theorem curvePositive_lower {m:ℕ} (hm:1<(m:ℝ)) (q:Fin 1→Fin m)
    {a b:ℝ} {x:Ambient 2} (hx:x∈curveStrip a b (1/(10*(m:ℝ))) (gridSlope q 0))
    (hs:0<x 0) (hs1:x 0<1) (hsm:(m:ℝ)⁻¹ < x 0/2):
    Real.log ((m:ℝ)*x 0/2)/(2*x 0) ≤ lineAverage (gridDirection q) (x 0) (curveInput m) x :=by
  have hI:=curveV_integrable hm q x hs hs1
  have hSub:Ioo (x 0/2) (x 0-(m:ℝ)⁻¹)⊆Ioc (-x 0) (x 0):=by
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2,inv_pos.mpr (zero_lt_one.trans hm)]⟩
  have H:=setIntegral_mono_set (hI.integrableOn (s:=Ioc (-x 0) (x 0)))
    (Filter.Eventually.of_forall (fun _=>curveInputReal_nonneg hm _)) (Filter.Eventually.of_forall hSub)
  rw [curveV_good_integral hm q hx hs hs1 hsm] at H
  unfold lineAverage
  have hEq:∀t:ℝ,‖curveInput m (x-t • gridDirection q)‖=curveV q x t:=by
    intro t
    rw [curveInput,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (curveInputReal_nonneg hm _)]
    rfl
  simp_rw [hEq,intervalIntegral.integral_of_le (by linarith: -x 0≤x 0)]
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left H (by positivity)

end
end R604
