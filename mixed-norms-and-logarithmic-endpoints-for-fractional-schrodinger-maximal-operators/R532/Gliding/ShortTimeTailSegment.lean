module
public import R532.Gliding.ShortTimeAverage

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval
noncomputable section

theorem shortInverseWeight_segment_lower {γ:ℝ}(hγ:1<γ):
    ∃c>0,∀A≥Real.exp 1,
      c*(actualLogLevel 1 A)^(1-γ)≤∫x in A^2..A^4,shortInverseWeight γ x:=by
  obtain ⟨c,hc,hComp⟩:=shortInverseWeight_compare (γ:=γ) (by linarith)
  let K:=((2:ℝ)^(1-γ)-(4:ℝ)^(1-γ))/(γ-1)
  have hK:0<K:=div_pos (sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by linarith))) (by linarith)
  refine ⟨c*K,by positivity,?_⟩
  intro A hA
  have hA₁:1<A:=(Real.one_lt_exp_iff.mpr (by norm_num:0<(1:ℝ))).trans_le hA
  have hA₀:0<A:=zero_lt_one.trans hA₁
  have hA₂:A≤A^2:=by nlinarith only [mul_le_mul_of_nonneg_right hA₁.le hA₀.le]
  have hA₄:A^2≤A^4:=by
    calc
      _≤A^2*A^2:=le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA₁.le)
      _=_:=by ring
  have hA₂':1<A^2:=hA₁.trans_le hA₂
  have hL:0<Real.log A:=Real.log_pos hA₁
  have hInt:IntervalIntegrable (shortLogDensity γ) volume (A^2) (A^4):=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hA₄]
    exact (shortLogDensity_tail hγ hA₂').1.mono_set Ioc_subset_Ioi_self
  have hSeg: (∫x in A^2..A^4,shortLogDensity γ x)=K*(Real.log A)^(1-γ):=by
    rw [shortLogDensity_segment hγ hA₂' hA₄,Real.log_pow,Real.log_pow]
    push_cast
    rw [Real.mul_rpow (by norm_num) hL.le,Real.mul_rpow (by norm_num) hL.le]
    unfold K;ring
  have hCmp:(actualLogLevel 1 A)^(1-γ)≤(Real.log A)^(1-γ):=
    Real.rpow_le_rpow_of_nonpos hL (glideLogLevel_one_bounds hA₁.le).1 (by linarith)
  calc
    _≤(c*K)*(Real.log A)^(1-γ):=mul_le_mul_of_nonneg_left hCmp (by positivity)
    _=c*(∫x in A^2..A^4,shortLogDensity γ x):=by rw [hSeg];ring
    _≤_:=by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hA₄ (hInt.const_mul c) ((shortInverseWeight_continuous γ).intervalIntegrable _ _)
      intro x hx
      exact (hComp x (hA.trans (hA₂.trans hx.1))).1

end
end R532
