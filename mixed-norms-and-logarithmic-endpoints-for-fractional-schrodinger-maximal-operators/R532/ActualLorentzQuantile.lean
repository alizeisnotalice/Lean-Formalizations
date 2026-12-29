module
public import R532.ActualNormInterpolation
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.MeasureTheory.Integral.Layercake

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def actualTail {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℂ)(t:ℝ):ℝ≥0∞:=
  μ {x|t<‖f x‖}

def actualQuantile {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℂ)(a:ℝ):ℝ:=
  sInf {t:ℝ|0≤t∧actualTail μ f t≤ENNReal.ofReal a}

def ActualTailVanishing {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℂ):Prop:=
  ∀a>0,∃t≥0,actualTail μ f t≤ENNReal.ofReal a

theorem actualTail_antitone {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℂ):
    Antitone (actualTail μ f):=fun x y h=>measure_mono fun _ hx=>lt_of_le_of_lt h hx

theorem actualTailVanishing_of_memLp {X:Type*}[MeasurableSpace X](μ:Measure X)
    {f:X→ℂ}{p:ℝ}(hp:0<p)(hf:MemLp f (ENNReal.ofReal p) μ):
    ActualTailVanishing μ f:=by
  intro a ha
  let K:ℝ:=(eLpNorm f (ENNReal.ofReal p) μ).toReal
  have hK:0≤K:=ENNReal.toReal_nonneg
  let t:ℝ:=max 1 (K/a^(1/p))
  have ht:0<t:=zero_lt_one.trans_le (le_max_left _ _)
  have he:(ENNReal.ofReal t)≠0:=ENNReal.ofReal_ne_zero_iff.mpr ht
  have H:=meas_ge_le_mul_pow_eLpNorm_eNorm μ (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
    (f:=f) he (by simp)
  have hSub:actualTail μ f t≤μ {x|ENNReal.ofReal t≤‖f x‖ₑ}:=measure_mono fun x hx=>by
    change ENNReal.ofReal t≤‖f x‖ₑ
    rw [←ofReal_norm];exact ENNReal.ofReal_le_ofReal hx.le
  refine ⟨t,ht.le,hSub.trans (H.trans ?_)⟩
  rw [ENNReal.toReal_ofReal hp.le,←ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne,
    ←ENNReal.ofReal_inv_of_pos ht,ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr ht.le) hp.le,
    ENNReal.ofReal_rpow_of_nonneg hK hp.le,←ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr ht.le) _)]
  apply ENNReal.ofReal_le_ofReal
  rw [←Real.mul_rpow (inv_nonneg.mpr ht.le) hK]
  have ha':0<a^(1/p):=Real.rpow_pos_of_pos ha _
  have hK':K≤t*a^(1/p):=(div_le_iff₀ ha').mp (le_max_right _ _)
  have hKa:t⁻¹*K≤a^(1/p):=by
    rw [←div_eq_inv_mul]
    exact (div_le_iff₀ ht).2 (by rwa [mul_comm])
  exact (Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr ht.le) hK) hKa hp.le).trans_eq (by
    rw [←Real.rpow_mul ha.le,show (1/p)*p=1 by field_simp,Real.rpow_one])

theorem actualQuantile_nonneg {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    (hf:ActualTailVanishing μ f){a:ℝ}(ha:0<a):0≤actualQuantile μ f a:=by
  obtain ⟨t,ht,hT⟩:=hf a ha
  exact le_csInf ⟨t,ht,hT⟩ fun x hx=>hx.1

theorem actualQuantile_le {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    {a t:ℝ}(ht:0≤t)(hm:actualTail μ f t≤ENNReal.ofReal a):actualQuantile μ f a≤t:=
  csInf_le ⟨0,fun x hx=>hx.1⟩ ⟨ht,hm⟩

theorem actualQuantile_tail_lt {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    (hf:ActualTailVanishing μ f){a t:ℝ}(ha:0<a)(ht:actualQuantile μ f a<t):
    actualTail μ f t≤ENNReal.ofReal a:=by
  obtain ⟨b,hb,hbt⟩:=exists_lt_of_csInf_lt (show {r:ℝ|0≤r∧actualTail μ f r≤ENNReal.ofReal a}.Nonempty by
    obtain ⟨x,hx,hY⟩:=hf a ha;exact ⟨x,hx,hY⟩) ht
  exact (actualTail_antitone μ f hbt.le).trans hb.2

theorem actualQuantile_tail {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    (hf:ActualTailVanishing μ f){a:ℝ}(ha:0<a):
    actualTail μ f (actualQuantile μ f a)≤ENNReal.ofReal a:=by
  let d:=actualQuantile μ f a
  let s:ℕ→Set X:=fun n=>{x|d+1/((n:ℝ)+1)<‖f x‖}
  have hS:Monotone s:=by
    intro i j hij x hx
    have H:1/((j:ℝ)+1)≤1/((i:ℝ)+1):=one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
    change d+1/((j:ℝ)+1)<‖f x‖
    change d+1/((i:ℝ)+1)<‖f x‖ at hx
    exact lt_of_le_of_lt (add_le_add_right H d) hx
  have hUnion:(⋃n,s n)={x|d<‖f x‖}:=by
    ext x
    simp only [mem_iUnion,mem_setOf_eq]
    constructor
    · rintro ⟨n,hn⟩
      exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity:0<1/((n:ℝ)+1))) hn.le
    · intro hx
      obtain ⟨n,hn⟩:=exists_nat_one_div_lt (sub_pos.mpr hx)
      exact ⟨n,by change d+1/((n:ℝ)+1)<‖f x‖;linarith⟩
  unfold actualTail
  change μ {x|d<‖f x‖}≤ENNReal.ofReal a
  rw [←hUnion,hS.measure_iUnion]
  apply iSup_le
  intro n
  exact actualQuantile_tail_lt hf ha (by change d<d+1/((n:ℝ)+1);exact lt_add_of_pos_right _ (by positivity))

theorem actualQuantile_antitone {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    (hf:ActualTailVanishing μ f){a b:ℝ}(ha:0<a)(hab:a≤b):
    actualQuantile μ f b≤actualQuantile μ f a:=
  actualQuantile_le (actualQuantile_nonneg hf ha) ((actualQuantile_tail hf ha).trans (ENNReal.ofReal_le_ofReal hab))

theorem actualQuantile_pos_threshold {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    {a t:ℝ}(ht:0≤t)(h: t<actualQuantile μ f a):ENNReal.ofReal a<actualTail μ f t:=
  lt_of_not_ge fun hm=>not_lt_of_ge (actualQuantile_le ht hm) h

end
end R532
