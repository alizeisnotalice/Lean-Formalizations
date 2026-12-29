module
public import R532.ActualLorentzWeight
public import R532.ActualTimeWeak

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def actualLorentzOutWeight (p:ℝ)(k:ℤ):ℝ≥0∞:=
  ENNReal.ofReal ((2:ℝ)^(-(k:ℝ)*(1-1/p)))

def actualLorentzRank (k:ℤ):ℝ:=(2:ℝ)^(-2*k)

theorem actualLorentzOutWeight_pos (p:ℝ)(k:ℤ):0<actualLorentzOutWeight p k:=
  ENNReal.ofReal_pos.mpr (by positivity)

theorem actualLorentzRank_pos(k:ℤ):0<actualLorentzRank k:=by unfold actualLorentzRank;positivity

theorem actualLorentzScale_out (p a:ℝ)(k:ℤ):
    actualLorentzScale p a k*actualLorentzOutWeight a k=actualLorentzOutWeight p k:=by
  unfold actualLorentzScale actualLorentzOutWeight
  rw [←ENNReal.ofReal_mul (by positivity),←Real.rpow_add (by norm_num:0<(2:ℝ))]
  congr 2
  ring

theorem actualLorentzOutWeight_eq (p:ℝ)(k:ℤ):
    actualLorentzOutWeight p k=ENNReal.ofReal ((actualLorentzRank k)^((1-1/p)/2)):=by
  unfold actualLorentzOutWeight actualLorentzRank
  rw [←Real.rpow_intCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
  congr 2
  push_cast
  ring

theorem actualQuantile_add {X:Type*}[MeasurableSpace X]{μ:Measure X}{f g h:X→ℂ}
    (hf:Measurable f)(hg:Measurable g)(he:h=ᵐ[μ]fun x=>f x+g x)
    (hvf:ActualTailVanishing μ f)(hvg:ActualTailVanishing μ g){a b:ℝ}(ha:0<a)(hb:0<b):
    actualQuantile μ h (a+b)≤actualQuantile μ f a+actualQuantile μ g b:=by
  apply actualQuantile_le (add_nonneg (actualQuantile_nonneg hvf ha) (actualQuantile_nonneg hvg hb))
  have hA:actualTail μ h (actualQuantile μ f a+actualQuantile μ g b)≤
      μ ({x|actualQuantile μ f a<‖f x‖}∪{x|actualQuantile μ g b<‖g x‖}):=by
    apply measure_mono_ae
    filter_upwards [he] with x hx H
    by_contra hN
    have hN':¬actualQuantile μ f a<‖f x‖∧¬actualQuantile μ g b<‖g x‖:=by simpa using hN
    have hle:= (norm_add_le (f x) (g x)).trans (add_le_add (not_lt.mp hN'.1) (not_lt.mp hN'.2))
    change actualQuantile μ f a+actualQuantile μ g b<‖h x‖ at H
    rw [hx] at H
    exact not_lt_of_ge hle H
  refine hA.trans (measure_union_le _ _ |>.trans ?_)
  exact (add_le_add (actualQuantile_tail hvf ha) (actualQuantile_tail hvg hb)).trans_eq
    (ENNReal.ofReal_add ha.le hb.le).symm

theorem actualLorentz_indicator_norm {X:Type*}[MeasurableSpace X](μ:Measure X)
    (f:X→ℂ){E:Set X}(hE:MeasurableSet E){a:ℝ}(ha:0<a):
    eLpNorm' (E.indicator f) a μ=(∫⁻x in E,‖f x‖ₑ^a∂μ)^(1/a):=by
  unfold eLpNorm'
  congr 1
  rw [←lintegral_indicator hE]
  apply lintegral_congr
  intro x
  by_cases hx:x∈E
  · simp [indicator_of_mem hx]
  · simp [indicator_of_notMem hx,ENNReal.zero_rpow_of_pos ha,ha]

theorem actualLorentz_indicator_memLp {X:Type*}[MeasurableSpace X](μ:Measure X)
    (f:X→ℂ)(hf:Measurable f){E:Set X}(hE:MeasurableSet E){a:ℝ}(ha:0<a)
    {S:ℝ≥0∞}(hS:0<S)(hSF:S≠⊤)
    {B:ℝ≥0∞}(hB:B≠⊤)
    (hNorm:S*(∫⁻x in E,‖f x‖ₑ^a∂μ)^(1/a)≤B):
    MemLp (E.indicator f) (ENNReal.ofReal a) μ:=by
  apply (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr ha)).2
  rw [actualNorm_finite μ (hf.indicator hE).aestronglyMeasurable ha,actualLorentz_indicator_norm μ f hE ha]
  by_contra hn
  have hT:(∫⁻x in E,‖f x‖ₑ^a∂μ)^(1/a)=⊤:=top_unique (not_lt.mp hn)
  rw [hT,ENNReal.mul_top hS.ne'] at hNorm
  exact hB (top_unique hNorm)

end
end R532
