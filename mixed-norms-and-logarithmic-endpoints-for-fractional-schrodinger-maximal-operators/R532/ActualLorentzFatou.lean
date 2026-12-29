module
public import R532.ActualCrossingHighSum

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

/-- Pointwise convergence of genuine bounded functions controls the
strict distribution tails; this uses a real Fatou argument and not
any assumption of convergence in the Lorentz norm. -/
theorem actualTail_fatou {X:Type*}[MeasurableSpace X](μ:Measure X)
    (f:ℕ→X→ℂ)(g:X→ℂ)(hf:∀n,Measurable (f n))(hg:Measurable g)
    (hL:∀x,Tendsto (fun n=>f n x) atTop (𝓝 (g x)))(t:ℝ):
    actualTail μ g t≤atTop.liminf (fun n=>actualTail μ (f n) t):=by
  let A:ℕ→Set X:=fun n=>{x|t<‖f n x‖}
  let B:Set X:={x|t<‖g x‖}
  have hA (n:ℕ):MeasurableSet (A n):=measurableSet_lt measurable_const (hf n).norm
  have hB:MeasurableSet B:=measurableSet_lt measurable_const hg.norm
  have hM (n:ℕ):Measurable ((A n).indicator (1:X→ℝ≥0∞)):=
    measurable_const.indicator (hA n)
  change μ B≤atTop.liminf (fun n=>μ (A n))
  simp_rw [←lintegral_indicator_one hB,←lintegral_indicator_one (hA _)]
  refine (lintegral_mono fun x=>?_).trans (lintegral_liminf_le hM)
  by_cases hx:x∈B
  · rw [indicator_of_mem hx,Pi.one_apply]
    have H:∀ᶠ n in atTop,x∈A n:=(hL x).norm.eventually (lt_mem_nhds (show t<‖g x‖ from hx))
    apply le_liminf_of_le (by isBoundedDefault)
    filter_upwards [H] with n hn
    rw [indicator_of_mem hn,Pi.one_apply]
  · rw [indicator_of_notMem hx]
    exact zero_le

theorem actualQuantile_bounded_all {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℂ)
    {B:ℝ}(hB:0≤B)(hf:∀x,‖f x‖≤B):
    (∀a:ℝ,0≤actualQuantile μ f a∧actualQuantile μ f a≤B)∧Antitone (actualQuantile μ f):=by
  have hT:actualTail μ f B=0:=by
    unfold actualTail
    rw [show {x|B<‖f x‖}=∅ by ext x;simp [not_lt_of_ge (hf x)],measure_empty]
  have hNon (a:ℝ):{t:ℝ|0≤t∧actualTail μ f t≤ENNReal.ofReal a}.Nonempty:=
    ⟨B,hB,by rw [hT];exact zero_le⟩
  have hBd (a:ℝ):BddBelow {t:ℝ|0≤t∧actualTail μ f t≤ENNReal.ofReal a}:=
    ⟨0,fun x hx=>hx.1⟩
  refine ⟨fun a=>⟨le_csInf (hNon a) (fun x hx=>hx.1),
    actualQuantile_le hB (by rw [hT];exact zero_le)⟩,?_⟩
  intro a b hab
  unfold actualQuantile
  exact csInf_le_csInf (hBd b) (hNon a) (fun t ht=>⟨ht.1,ht.2.trans (ENNReal.ofReal_le_ofReal hab)⟩)

theorem actualQuantile_fatou {X:Type*}[MeasurableSpace X](μ:Measure X)
    (f:ℕ→X→ℂ)(g:X→ℂ)(hf:∀n,Measurable (f n))(hg:Measurable g)
    (hL:∀x,Tendsto (fun n=>f n x) atTop (𝓝 (g x)))
    {B:ℝ}(hB:0≤B)(hfb:∀n x,‖f n x‖≤B)(hgb:∀x,‖g x‖≤B){a:ℝ}(ha:0<a):
    actualQuantile μ g a≤atTop.liminf (fun n=>actualQuantile μ (f n) a):=by
  have hQ (n:ℕ):0≤actualQuantile μ (f n) a∧actualQuantile μ (f n) a≤B:=
    (actualQuantile_bounded_all μ (f n) hB (hfb n)).1 a
  have hG:0≤actualQuantile μ g a:=(actualQuantile_bounded_all μ g hB hgb).1 a |>.1
  have hCo:IsCoboundedUnder (· ≥ ·) atTop (fun n=>actualQuantile μ (f n) a):=
    isCoboundedUnder_ge_of_le atTop (fun n=>(hQ n).2)
  have hz:0≤atTop.liminf (fun n=>actualQuantile μ (f n) a):=
    le_liminf_of_le hCo (Eventually.of_forall fun n=>(hQ n).1)
  by_contra! H
  obtain ⟨r,hr⟩:=exists_between H
  have hr0:0≤r:=hz.trans hr.1.le
  have hTail:=actualTail_fatou μ f g hf hg hL r
  have hT:ENNReal.ofReal a<atTop.liminf (fun n=>actualTail μ (f n) r):=
    (actualQuantile_pos_threshold hr0 hr.2).trans_le hTail
  have hE:=eventually_lt_of_lt_liminf hT
  have hV (n:ℕ):ActualTailVanishing μ (f n):=by
    intro a ha
    refine ⟨B,hB,?_⟩
    unfold actualTail
    rw [show {x|B<‖f n x‖}=∅ by ext x;simp [not_lt_of_ge (hfb n x)],measure_empty]
    exact zero_le
  have hR:∀ᶠ n in atTop,r≤actualQuantile μ (f n) a:=by
    filter_upwards [hE] with n hn
    by_contra! hz
    exact not_lt_of_ge (actualQuantile_tail_lt (hV n) ha hz) hn
  exact not_lt_of_ge (le_liminf_of_le hCo hR) hr.1

theorem actualLorentzPower_bounded_fatou {X:Type*}[MeasurableSpace X](μ:Measure X)
    (f:ℕ→X→ℂ)(g:X→ℂ)(hf:∀n,Measurable (f n))(hg:Measurable g)
    (hL:∀x,Tendsto (fun n=>f n x) atTop (𝓝 (g x)))
    {B:ℝ}(hB:0≤B)(hfb:∀n x,‖f n x‖≤B)(hgb:∀x,‖g x‖≤B){p:ℝ}(hp:1<p):
    actualLorentzPower μ g p≤atTop.liminf (fun n=>actualLorentzPower μ (f n) p):=by
  let v:=actualCrossingOutputInv p
  have hv:0≤v:=by change 0≤(1-1/p)/2;have H:1/p≤1:=(div_le_one (by linarith)).2 (by linarith);linarith
  have hp0:0<p:=by linarith
  let H:ℝ→ℝ→ℝ≥0∞:=fun a z=>ENNReal.ofReal (a^v*z)^p*(ENNReal.ofReal a)⁻¹
  have hQ (n:ℕ):Measurable (actualQuantile μ (f n)):=
    ((actualQuantile_bounded_all μ (f n) hB (hfb n)).2).measurable
  have hm (n:ℕ):Measurable (fun a=>H a (actualQuantile μ (f n) a)):=by
    unfold H
    exact (ENNReal.continuous_rpow_const.measurable.comp (ENNReal.continuous_ofReal.measurable.comp
      ((Real.continuous_rpow_const hv).measurable.mul (hQ n)))).mul
      ((continuous_inv : Continuous (fun x:ℝ≥0∞=>x⁻¹)).measurable.comp ENNReal.continuous_ofReal.measurable)
  unfold actualLorentzPower
  change (∫⁻a in Ioi 0,H a (actualQuantile μ g a))≤atTop.liminf (fun n=>∫⁻a in Ioi 0,H a (actualQuantile μ (f n) a))
  refine (lintegral_mono_ae ?_).trans (lintegral_liminf_le hm)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  have hM:Monotone (H a):=by
    intro x y hxy
    exact mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hxy (Real.rpow_nonneg ha.le _))) hp0.le) le_rfl
  have hC:Continuous (H a):=by
    have hI:(ENNReal.ofReal a)⁻¹≠⊤:=ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr ha)
    exact (ENNReal.continuous_mul_const hI).comp (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)))
  have hBq:∀n,0≤actualQuantile μ (f n) a∧actualQuantile μ (f n) a≤B:=
    fun n=>(actualQuantile_bounded_all μ (f n) hB (hfb n)).1 a
  have hCo:IsCoboundedUnder (· ≥ ·) atTop (fun n=>actualQuantile μ (f n) a):=
    isCoboundedUnder_ge_of_le atTop (fun n=>(hBq n).2)
  have hBd:IsBoundedUnder (· ≥ ·) atTop (fun n=>actualQuantile μ (f n) a):=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n=>(hBq n).1)
  exact (hM (actualQuantile_fatou μ f g hf hg hL hB hfb hgb ha)).trans_eq
    (hM.map_liminf_of_continuousAt _ hC.continuousAt hCo hBd)

end
end R532
