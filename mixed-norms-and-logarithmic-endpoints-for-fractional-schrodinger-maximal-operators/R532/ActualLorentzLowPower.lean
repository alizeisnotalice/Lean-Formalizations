module
public import R532.ActualCrossingLowPower
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem actualQuantile_power_control {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℂ)
    (hf:Measurable f){p a:ℝ}(hp:0<p)(ha:0<a)(hV:ActualTailVanishing μ f):
    (ENNReal.ofReal (actualQuantile μ f a))^p*ENNReal.ofReal a≤∫⁻x,‖f x‖ₑ^p∂μ:=by
  let d:=actualQuantile μ f a
  have hd:0≤d:=actualQuantile_nonneg hV ha
  by_cases hd0:d=0
  · simp [d,hd0,ENNReal.zero_rpow_of_pos hp]
  let r:ℕ→ℝ:=fun n=>d*(1-1/((n:ℝ)+2))
  have hr(n:ℕ):0≤r n∧r n<d:=by
    have H:0<1/((n:ℝ)+2):=by positivity
    have H':1/((n:ℝ)+2)≤1:=(div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    exact ⟨mul_nonneg hd (sub_nonneg.mpr H'),mul_lt_of_lt_one_right (lt_of_le_of_ne hd (Ne.symm hd0)) (by linarith)⟩
  have hN(n:ℕ):(ENNReal.ofReal (r n))^p*ENNReal.ofReal a≤∫⁻x,‖f x‖ₑ^p∂μ:=by
    have hT:=actualQuantile_pos_threshold (μ:=μ) (f:=f) (hr n).1 (hr n).2
    have hS:actualTail μ f (r n)≤μ {x|(ENNReal.ofReal (r n))^p≤‖f x‖ₑ^p}:=
      measure_mono fun x hx=>ENNReal.rpow_le_rpow (by rw [←ofReal_norm];exact ENNReal.ofReal_le_ofReal hx.le) hp.le
    exact (mul_le_mul_right (hT.le.trans hS) _).trans
      (mul_meas_ge_le_lintegral (hf.enorm.pow_const p) _)
  have hR:Tendsto r atTop (𝓝 d):=by
    have H:Tendsto (fun n:ℕ=>(n:ℝ)+2) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hZ:Tendsto (fun n:ℕ=>1/((n:ℝ)+2)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop H
    simpa [r] using ((tendsto_const_nhds (x:=(1:ℝ))).sub hZ).const_mul d
  have hL:Tendsto (fun n=>(ENNReal.ofReal (r n))^p*ENNReal.ofReal a) atTop
      (𝓝 ((ENNReal.ofReal d)^p*ENNReal.ofReal a)):=
    ((ENNReal.continuous_mul_const ENNReal.ofReal_ne_top).comp
      (ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal)).continuousAt.tendsto.comp hR
  exact le_of_tendsto hL (Eventually.of_forall hN)

theorem actualQuantile_power_sup {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℂ)
    {p:ℝ}(hp:0<p){K:ℝ≥0∞}(hK:K≠⊤)(h:∀x,‖f x‖ₑ^p≤K)(a:ℝ):
    (ENNReal.ofReal (actualQuantile μ f a))^p≤K:=by
  let B:ℝ≥0∞:=K^(1/p)
  have hB:B≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by positivity) hK
  have hNorm(x: X):‖f x‖ₑ≤B:=by
    apply (ENNReal.rpow_le_rpow_iff hp).mp
    unfold B
    rw [←ENNReal.rpow_mul,show (1/p)*p=1 by field_simp [hp.ne'],ENNReal.rpow_one]
    exact h x
  have hR:∀x,‖f x‖≤B.toReal:=fun x=>by simpa only [toReal_eNorm] using ENNReal.toReal_mono hB (hNorm x)
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ((actualQuantile_bounded_all μ f ENNReal.toReal_nonneg hR).1 a).2) hp.le).trans_eq ?_
  rw [ENNReal.ofReal_toReal hB]
  unfold B
  rw [←ENNReal.rpow_mul,show (1/p)*p=1 by field_simp [hp.ne'],ENNReal.rpow_one]

theorem actualLorentzIntegrand_eq {p a d:ℝ}(hp:0<p)(ha:0<a)(hd:0≤d):
    (ENNReal.ofReal (a^(actualCrossingOutputInv p)*d))^p*(ENNReal.ofReal a)⁻¹=
      ENNReal.ofReal (a^(actualCrossingOutputInv p*p-1))*(ENNReal.ofReal d)^p:=by
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _),ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ha.le _) hp.le,←Real.rpow_mul ha.le]
  calc
    _=(ENNReal.ofReal (a^(actualCrossingOutputInv p*p))*(ENNReal.ofReal a)⁻¹)*(ENNReal.ofReal d)^p:=by ac_rfl
    _=_:=by
      rw [←ENNReal.ofReal_inv_of_pos ha,←ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _),←Real.rpow_neg_one,←Real.rpow_add ha,sub_eq_add_neg]

theorem actualLorentzLow_bound {p:ℝ}(hp:2<p)(hp3:p<3):
    ∃J:ℝ≥0∞,J≠⊤∧∀(f:ℝ→ℂ),Measurable f→∀C D M:ℝ≥0∞,C≠⊤→D≠⊤→M≠⊤→
      (∫⁻x,‖f x‖ₑ^p)≤C*M→(∀x,‖f x‖ₑ^p≤D*M)→
      actualLorentzPower volume f p≤J*(C+D)*M:=by
  let w:=actualCrossingOutputInv p*p
  have hwE:w=(p-1)/2:=by dsimp [w,actualCrossingOutputInv];field_simp [show p≠0 by linarith]
  have hw:0<w∧w<1:=by rw [hwE];constructor <;> linarith
  have hp0:0<p:=by linarith
  let I:Set ℝ:=Ioc 0 1
  let V:Set ℝ:=Ioi 1
  let A:ℝ≥0∞:=∫⁻a in I,ENNReal.ofReal (a^(w-1))
  let B:ℝ≥0∞:=∫⁻a in V,ENNReal.ofReal (a^(w-2))
  have hA:A≠⊤:=by
    have hI:IntegrableOn (fun x:ℝ=>x^(w-1)) I:=by
      have H:IntegrableOn (fun x:ℝ=>x^(w-1)) (Ioo 0 1):=(intervalIntegral.integrableOn_Ioo_rpow_iff (show (0:ℝ)<1 by norm_num)).mpr (by linarith [hw.1])
      exact H.congr_set_ae Ioo_ae_eq_Ioc.symm
    unfold A
    rw [←ofReal_integral_eq_lintegral_ofReal hI (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha;exact Real.rpow_nonneg ha.1.le _)]
    exact ENNReal.ofReal_ne_top
  have hB:B≠⊤:=by
    have hI:IntegrableOn (fun x:ℝ=>x^(w-2)) V:=integrableOn_Ioi_rpow_of_lt (by linarith [hw.2]) zero_lt_one
    unfold B
    rw [←ofReal_integral_eq_lintegral_ofReal hI (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha;exact Real.rpow_nonneg (zero_lt_one.trans ha).le _)]
    exact ENNReal.ofReal_ne_top
  refine ⟨A+B,ENNReal.add_ne_top.mpr ⟨hA,hB⟩,?_⟩
  intro f hf C D M hC hD hM hPower hSup
  have hDM:D*M≠⊤:=ENNReal.mul_ne_top hD hM
  have hCM:C*M≠⊤:=ENNReal.mul_ne_top hC hM
  have hm:MemLp f (ENNReal.ofReal p) volume:=
    (memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top hf.aestronglyMeasurable).2
      (by simpa only [ENNReal.toReal_ofReal hp0.le] using lt_of_le_of_lt hPower hCM.lt_top)
  have hV:=actualTailVanishing_of_memLp volume hp0 hm
  let G:ℝ→ℝ≥0∞:=fun a=>(ENNReal.ofReal (a^(actualCrossingOutputInv p)*actualQuantile volume f a))^p*(ENNReal.ofReal a)⁻¹
  have hG(a:ℝ)(ha:0<a):G a=ENNReal.ofReal (a^(w-1))*(ENNReal.ofReal (actualQuantile volume f a))^p:=
    actualLorentzIntegrand_eq hp0 ha (actualQuantile_nonneg hV ha)
  have hI:(∫⁻a in I,G a)≤A*(D*M):=by
    refine (lintegral_mono_ae (g:=fun a=>ENNReal.ofReal (a^(w-1))*(D*M)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      rw [hG a ha.1]
      exact mul_le_mul_right (actualQuantile_power_sup volume f hp0 hDM hSup a) _
    · exact lintegral_mul_const' _ _ hDM
  have hJ:(∫⁻a in V,G a)≤B*(C*M):=by
    refine (lintegral_mono_ae (g:=fun a=>ENNReal.ofReal (a^(w-2))*(C*M)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      have ha0:0<a:=zero_lt_one.trans ha
      rw [hG a ha0]
      have hQ: (ENNReal.ofReal (actualQuantile volume f a))^p≤(C*M)*(ENNReal.ofReal a)⁻¹:=by
        have H:=(actualQuantile_power_control volume f hf hp0 ha0 hV).trans hPower
        have H':=(mul_le_mul_left H ((ENNReal.ofReal a)⁻¹))
        rwa [mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr ha0) ENNReal.ofReal_ne_top,mul_one] at H'
      refine (mul_le_mul_right hQ _).trans_eq ?_
      rw [←mul_assoc,mul_comm (ENNReal.ofReal (a^(w-1))) _,mul_assoc,mul_comm (C*M) _,
        ←mul_assoc,←ENNReal.ofReal_inv_of_pos ha0,←ENNReal.ofReal_mul (Real.rpow_nonneg ha0.le _),
        ←Real.rpow_neg_one,←Real.rpow_add ha0,show w-1+(-1)=w-2 by ring,mul_assoc]
    · exact lintegral_mul_const' _ _ hCM
  have hU:I∪V=Ioi (0:ℝ):=by
    ext x
    simp only [I,V,mem_union,mem_Ioc,mem_Ioi]
    constructor
    · intro h;rcases h with h|h;exact h.1;linarith
    · intro h
      by_cases h':x≤1
      · exact Or.inl ⟨h,h'⟩
      · exact Or.inr (lt_of_not_ge h')
  unfold actualLorentzPower
  change (∫⁻a in Ioi 0,G a)≤_
  rw [←hU]
  refine (lintegral_union_le G I V).trans ((add_le_add hI hJ).trans ?_)
  calc
    _≤A*((C+D)*M)+B*((C+D)*M):=add_le_add
      (mul_le_mul_right (mul_le_mul_left le_add_self _) _)
      (mul_le_mul_right (mul_le_mul_left le_self_add _) _)
    _=_:=by rw [←add_mul,mul_assoc]

end
end R532
