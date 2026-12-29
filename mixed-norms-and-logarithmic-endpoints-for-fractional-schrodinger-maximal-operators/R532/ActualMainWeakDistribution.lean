module
public import R532.ActualMainTimeSupremum
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform
open scoped Classical ENNReal NNReal Topology ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

/-- Literal usual finite-q distribution definition of weak type.
The output restriction remains the same actual measurable U. -/
def actualMixedDistributionBound (α s γ κ τ:ℝ)(p q:ℝ≥0∞)(U:Set ℝ):Prop:=
  ∃C:ℝ,0<C∧∀g:GlideSchwartz,∀t>0,
    volume {x∈U | ENNReal.ofReal t<actualEndpointMaximal α s γ κ τ g x}≤
      (ENNReal.ofReal C*eLpNorm g p volume/ENNReal.ofReal t)^q.toReal

theorem actualMain_weak_distribution_iff {α s γ κ τ:ℝ}(hα:0<α){p q:ℝ≥0∞}
    (hq:1≤q)(hqt:q≠⊤){U:Set ℝ}(hU:MeasurableSet U):
    actualMixedWeakBound α s γ κ τ p q U↔actualMixedDistributionBound α s γ κ τ p q U:=by
  let b:=q.toReal
  have hb:0<b:=ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqt
  have hv:(1/q).toReal=1/b:=by simp only [b,one_div,ENNReal.toReal_inv]
  constructor
  · rintro ⟨C,hC,H⟩
    refine ⟨C,hC,?_⟩
    intro g t ht
    let V:={x∈U | ENNReal.ofReal t<actualEndpointMaximal α s γ κ τ g x}
    have hV:MeasurableSet V:=hU.inter (measurableSet_lt measurable_const (actualMain_maximal_measurable hα s γ κ τ g))
    let A:=ENNReal.ofReal C*eLpNorm g p volume
    let R:=(A/ENNReal.ofReal t)^b
    change volume V≤R
    by_contra! hh
    obtain ⟨E,hE,hEV,hRE,hEf⟩:=Measure.exists_subset_measure_lt_top hV hh
    have hEP:0<volume E:=bot_le.trans_lt hRE
    have hEU:E⊆U:=fun x hx=>(hEV hx).1
    have hTest:=H g E hE hEU hEP hEf t ht (by
      filter_upwards [ae_restrict_mem hE] with x hx
      exact (hEV hx).2.le)
    rw [hv] at hTest
    have hT:(ENNReal.ofReal t)≠0:=ENNReal.ofReal_ne_zero_iff.mpr ht
    have h := mul_le_mul_of_nonneg_left hTest (by positivity:0≤(ENNReal.ofReal t)⁻¹)
    rw [←mul_assoc,ENNReal.inv_mul_cancel hT ENNReal.ofReal_ne_top,one_mul] at h
    have hR:=ENNReal.rpow_le_rpow h hb.le
    rw [←ENNReal.rpow_mul,show (1/b)*b=1 by field_simp,ENNReal.rpow_one] at hR
    apply hRE.not_ge
    change volume E≤(A/ENNReal.ofReal t)^b
    unfold A
    simpa only [div_eq_mul_inv,mul_comm] using hR
  · rintro ⟨C,hC,H⟩
    refine ⟨2*C,by positivity,?_⟩
    intro g E hE hEU hEP hEF ell hell hTest
    let t:=ell/2
    have ht:0<t:=by unfold t;positivity
    let V:={x∈U | ENNReal.ofReal t<actualEndpointMaximal α s γ κ τ g x}
    have hlt:ENNReal.ofReal t<ENNReal.ofReal ell:=ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le |>.2 (by unfold t;linarith)
    have hSub:∀ᵐ x∂volume,x∈E→x∈V:=
      ((ae_restrict_iff' hE).1 hTest).mono (fun x hx hxE=>⟨hEU hxE,hlt.trans_le (hx hxE)⟩)
    have hD:volume E≤(ENNReal.ofReal C*eLpNorm g p volume/ENNReal.ofReal t)^b:=
      (measure_mono_ae hSub).trans (H g t ht)
    have hP:=ENNReal.rpow_le_rpow hD (by positivity:0≤1/b)
    rw [←ENNReal.rpow_mul,show b*(1/b)=1 by field_simp,ENNReal.rpow_one] at hP
    rw [hv]
    refine (mul_le_mul_of_nonneg_left hP (by positivity)).trans_eq ?_
    have he:ENNReal.ofReal t=ENNReal.ofReal ell/2:=by unfold t;rw [ENNReal.ofReal_div_of_pos (by norm_num:0<(2:ℝ))];norm_num
    rw [he]
    have hInv:(ENNReal.ofReal ell/2)⁻¹=2/ENNReal.ofReal ell:=
      ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))
    simp only [div_eq_mul_inv] at hInv ⊢
    rw [hInv]
    have hT:(ENNReal.ofReal ell)≠0:=ENNReal.ofReal_ne_zero_iff.mpr hell
    rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),show ENNReal.ofReal 2=2 by norm_num]
    calc
      _= (ENNReal.ofReal ell*(ENNReal.ofReal ell)⁻¹)*(2*ENNReal.ofReal C*eLpNorm g p volume):=by ac_rfl
      _=_:=by rw [ENNReal.mul_inv_cancel hT ENNReal.ofReal_ne_top,one_mul]

end
end R532
