module
public import R532.ActualBilinearCoefficient

@[expose] public section
namespace R532.Bilinear
open Complex Set Filter MeasureTheory Finset
open scoped Topology Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 3500000

variable {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)

abbrev BilinearL2:=Lp ℂ 2 μ

def interpSimpleMap (f:SimpleFunc Ω ℂ)(p:ℝ)(z:ℂ):SimpleFunc Ω ℂ:=f.map (fun c=>interpCoeff p c z)

theorem interpSimpleMap_memLp (f:SimpleFunc Ω ℂ)(hf:MemLp f 2 μ)(p:ℝ)(z:ℂ)(q:ℝ≥0∞)(hq:q≠⊤):
    MemLp (interpSimpleMap f p z) q μ:=by
  have H: f.FinMeasSupp μ:=(SimpleFunc.memLp_iff_finMeasSupp (p:=2) (by norm_num)).mp hf
  exact (SimpleFunc.memLp_iff_finMeasSupp hq).mpr (H.map (interpCoeff_zero p z))

def interpSimplePath (f:SimpleFunc Ω ℂ)(hf:MemLp f 2 μ)(p:ℝ)(z:ℂ):BilinearL2 μ:=
  (interpSimpleMap_memLp μ f hf p z 2 (by norm_num)).toLp (interpSimpleMap f p z)

theorem interpSimplePath_ae (f:SimpleFunc Ω ℂ)(hf:MemLp f 2 μ)(p:ℝ)(z:ℂ):
    (interpSimplePath μ f hf p z:Ω→ℂ)=ᵐ[μ] fun x=>interpCoeff p (f x) z:=by
  exact MemLp.coeFn_toLp _

def interpSimpleBasis (f:SimpleFunc Ω ℂ)(hf:MemLp f 2 μ)(c:ℂ):BilinearL2 μ:=
  if hc:c=0 then 0 else
    indicatorConstLp 2 (f.measurable (measurableSet_singleton c)).nullMeasurableSet
      (f.measure_preimage_lt_top_of_memLp (by norm_num) hf c hc).ne 1

theorem interpSimpleBasis_ae (f:SimpleFunc Ω ℂ)(hf:MemLp f 2 μ)(c:ℂ):
    (interpSimpleBasis μ f hf c:Ω→ℂ)=ᵐ[μ] fun x=>if c≠0∧f x=c then (1:ℂ) else 0:=by
  by_cases h:c=0
  · simp only [interpSimpleBasis,h,dif_pos,ne_eq,not_true_eq_false, false_and,if_false]
    exact Lp.coeFn_zero ℂ 2 μ
  · rw [interpSimpleBasis,dif_neg h]
    filter_upwards [indicatorConstLp_coeFn (p:=2) (hs:=(f.measurable (measurableSet_singleton c)).nullMeasurableSet)
      (hμs:=(f.measure_preimage_lt_top_of_memLp (by norm_num) hf c h).ne) (c:=(1:ℂ))] with x hx
    rw [hx]
    by_cases hx':f x=c <;> simp [h,hx']

theorem interpSimplePath_sum (f:SimpleFunc Ω ℂ)(hf:MemLp f 2 μ)(p:ℝ)(z:ℂ):
    interpSimplePath μ f hf p z=∑c∈f.range,interpCoeff p c z • interpSimpleBasis μ f hf c:=by
  apply Lp.ext
  have hB:∀c∈f.range, (↑(interpCoeff p c z • interpSimpleBasis μ f hf c):Ω→ℂ)=ᵐ[μ]
      (fun x=>interpCoeff p c z*(if c≠0∧f x=c then 1 else 0)):=by
    intro c hc
    filter_upwards [Lp.coeFn_smul (interpCoeff p c z) (interpSimpleBasis μ f hf c),
      interpSimpleBasis_ae μ f hf c] with x h1 h2
    change (interpCoeff p c z • interpSimpleBasis μ f hf c) x=_
    rw [h1]
    change interpCoeff p c z*interpSimpleBasis μ f hf c x=_
    rw [h2]
  filter_upwards [interpSimplePath_ae μ f hf p z,
    Lp.coeFn_fun_finsetSum f.range (fun c=>interpCoeff p c z • interpSimpleBasis μ f hf c),
    (Filter.eventually_all_finset f.range).mpr hB] with x hP hS hX
  rw [hP,hS]
  change interpCoeff p (f x) z=∑c∈f.range,(interpCoeff p c z • interpSimpleBasis μ f hf c) x
  rw [Finset.sum_congr rfl hX]
  by_cases h:f x=0
  · rw [h,interpCoeff_zero]
    symm
    apply Finset.sum_eq_zero
    intro c hc
    by_cases hc':c=0
    · simp [hc']
    · simp [h,hc',Ne.symm hc']
  · rw [Finset.sum_eq_single_of_mem (f x) (f.mem_range_self x)]
    · simp [h]
    · intro c hc hne
      simp [Ne.symm hne]

theorem interpSimplePath_theta (f:SimpleFunc Ω ℂ)(hf:MemLp f 2 μ){p θ:ℝ}(hp:0<p)
    (hθ:0≤θ∧θ≤1)(hP:p*((1-θ)/2+θ/3)=1):
    interpSimplePath μ f hf p θ=hf.toLp f:=by
  apply Lp.ext
  filter_upwards [interpSimplePath_ae μ f hf p θ,MemLp.coeFn_toLp hf] with x h1 h2
  rw [h1,h2,interpCoeff_at_real hp hθ hP]

theorem interpSimplePath_memLp (f:SimpleFunc Ω ℂ)(hf:MemLp f 2 μ)(p:ℝ)(z:ℂ)(q:ℝ≥0∞)(hq:q≠⊤):
    MemLp (interpSimplePath μ f hf p z) q μ:=
  MemLp.ae_eq (interpSimplePath_ae μ f hf p z).symm (interpSimpleMap_memLp μ f hf p z q hq)

end
end R532.Bilinear
