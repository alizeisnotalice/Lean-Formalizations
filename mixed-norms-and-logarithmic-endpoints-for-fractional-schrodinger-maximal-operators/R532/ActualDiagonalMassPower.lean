module
public import R532.ActualAnnularFractionalFinal
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

theorem diagonal_restricted_tail {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (g:Ω→ℂ)(hg:Measurable g)(hI:Integrable (fun x=>‖g x‖) μ)
    (q B:ℝ)(hq:1<q)(hB:0≤B)
    (hMass:∀S,MeasurableSet S→(∫x in S,‖g x‖∂μ)≤B*(μ.real S)^(1-1/q)):
    ∀t>0,μ {x|t<‖g x‖}≤ENNReal.ofReal ((B/t)^q):=by
  intro t ht
  let S:={x|t<‖g x‖}
  let m:=μ.real S
  have hm:0≤m:=measureReal_nonneg
  have H:=setIntegral_mono_on (integrable_const t) hI.integrableOn (measurableSet_lt measurable_const hg.norm)
      (fun x hx=>(show t<‖g x‖ from hx).le)
  rw[setIntegral_const,smul_eq_mul] at H
  have H':m*t≤B*m^(1-1/q):=H.trans (hMass S (measurableSet_lt measurable_const hg.norm))
  have HM:m≤(B/t)^q:=by
    by_cases hz:m=0
    · rw[hz];positivity
    have hmp:0<m:=lt_of_le_of_ne hm (Ne.symm hz)
    have hq0:0<q:=by linarith
    have hPow:m=m^(1-1/q)*m^(1/q):=by rw[←Real.rpow_add hmp,show (1-1/q)+(1/q)=1 by ring,Real.rpow_one]
    have H1:m^(1/q)*t≤B:=by
      apply (mul_le_mul_iff_of_pos_left (Real.rpow_pos_of_pos hmp _)).mp
      calc
        _=m*t:=by rw[←mul_assoc,←hPow]
        _≤B*m^(1-1/q):=H'
        _=_:=by ring
    have H2:m^(1/q)≤B/t:=(le_div_iff₀ ht).mpr H1
    have H3:=Real.rpow_le_rpow (Real.rpow_nonneg hm _) H2 hq0.le
    rw[←Real.rpow_mul hm,show (1/q)*q=1 by field_simp,Real.rpow_one] at H3
    exact H3
  change μ S≤_
  rw[←ENNReal.ofReal_toReal (measure_ne_top μ S)]
  exact ENNReal.ofReal_le_ofReal HM

/-- Genuine finite-measure weak-to-strong upgrade, exact constants by
integration of the full distribution, not an interpolatory premise. -/
theorem diagonal_power_of_tail {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (g:Ω→ℂ)(hg:Measurable g)(hI:Integrable (fun x=>‖g x‖) μ)(hIp:∀p:ℝ,0<p→Integrable (fun x=>‖g x‖^p) μ)
    (p q B:ℝ)(hp:0<p)(hpq:p<q)(hB:0≤B)(hq:1<q)
    (hMass:∀S,MeasurableSet S→(∫x in S,‖g x‖∂μ)≤B*(μ.real S)^(1-1/q)):
    (∫x,‖g x‖^p∂μ)≤(1+p/(q-p))*B^p*(μ.real univ)^(1-p/q):=by
  let m:=μ.real univ
  have hm:0≤m:=measureReal_nonneg
  by_cases hmz:m=0
  · have H:μ univ=0:=by rw[←ENNReal.ofReal_toReal (measure_ne_top μ univ)];change ENNReal.ofReal m=0;rw[hmz,ENNReal.ofReal_zero]
    have Hμ:μ=0:=Measure.measure_univ_eq_zero.mp H
    simp[Hμ];positivity
  have hm0:0<m:=lt_of_le_of_ne hm (Ne.symm hmz)
  by_cases hBz:B=0
  · have H:=hMass univ MeasurableSet.univ
    rw[setIntegral_univ,hBz,zero_mul] at H
    have hh: (fun x=>‖g x‖)=ᵐ[μ] 0:=(integral_eq_zero_iff_of_nonneg (fun _=>norm_nonneg _) hI).mp (le_antisymm H (integral_nonneg fun _=>norm_nonneg _))
    have H0:(fun x=>‖g x‖^p)=ᵐ[μ](fun _=>0):=by filter_upwards[hh] with x hx;rw[show ‖g x‖=0 from hx,Real.zero_rpow hp.ne']
    rw[integral_congr_ae H0]
    simp[hBz,Real.zero_rpow hp.ne']
  have hB0:0<B:=lt_of_le_of_ne hB (Ne.symm hBz)
  let T:=B*m^(-1/q)
  have hT:0<T:=by unfold T;positivity
  have hTail:=diagonal_restricted_tail μ g hg hI q B hq hB hMass
  let F:=fun t:ℝ=>μ {x|t<‖g x‖}*ENNReal.ofReal (p*t^(p-1))
  have hF1:∀ᵐt∂volume.restrict (Ioo (0:ℝ) T),F t≤ENNReal.ofReal (p*m)*ENNReal.ofReal (t^(p-1)):=by
    filter_upwards[ae_restrict_mem measurableSet_Ioo] with t ht
    unfold F
    rw[ENNReal.ofReal_mul hp.le]
    have H:μ {x|t<‖g x‖}≤ENNReal.ofReal m:=by
      unfold m Measure.real
      rw[ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact measure_mono (subset_univ _)
    calc
      _≤ENNReal.ofReal m*(ENNReal.ofReal p*ENNReal.ofReal (t^(p-1))):=mul_le_mul' H le_rfl
      _=_:=by rw[←mul_assoc,←ENNReal.ofReal_mul hm,mul_comm m p]
  have hF2:∀ᵐt∂volume.restrict (Ici T),F t≤ENNReal.ofReal (p*B^q)*ENNReal.ofReal (t^(-(q-p)-1)):=by
    filter_upwards[ae_restrict_mem measurableSet_Ici] with t ht
    have ht0:0<t:=hT.trans_le ht
    have H:=mul_le_mul' (hTail t ht0) (le_refl (ENNReal.ofReal (p*t^(p-1))))
    unfold F
    refine H.trans_eq ?_
    rw[←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw[Real.div_rpow hB ht0.le,div_eq_mul_inv,←Real.rpow_neg ht0.le]
    calc
      _=p*B^q*(t^(-q)*t^(p-1)):=by ring
      _=_:=by rw[←Real.rpow_add ht0];congr 2;ring
  have hInt:(ENNReal.ofReal (∫x,‖g x‖^p∂μ))=∫⁻x,‖g x‖ₑ^p∂μ:=by
    rw[ofReal_integral_eq_lintegral_ofReal (hIp p hp) (ae_of_all _ fun _=>Real.rpow_nonneg (norm_nonneg _) _)]
    apply lintegral_congr
    intro x
    rw[←ofReal_norm,←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw[←ENNReal.ofReal_le_ofReal_iff (by positivity),hInt,layercake_power_actual μ hg hp]
  change (∫⁻t in Ioi (0:ℝ),F t)≤_
  have hsplit:Ioi (0:ℝ)=Ioo 0 T∪Ici T:=by
    ext t
    constructor
    · intro ht
      rcases lt_or_ge t T with h|h
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr h
    · rintro (h|h)
      · exact h.1
      · exact hT.trans_le h
  rw[hsplit,lintegral_union measurableSet_Ici (by apply Set.disjoint_left.mpr;exact fun t ht ht'=>not_lt_of_ge ht' ht.2)]
  apply (add_le_add (lintegral_mono_ae hF1) (lintegral_mono_ae hF2)).trans
  rw[lintegral_const_mul _ (show Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-1))) from (measurable_id.pow_const _).ennreal_ofReal),
    lintegral_const_mul _ (show Measurable (fun t:ℝ=>ENNReal.ofReal (t^(-(q-p)-1))) from (measurable_id.pow_const _).ennreal_ofReal)]
  rw[positive_power_interval p T hp hT.le,negative_power_tail (q-p) T (by linarith) hT]
  rw[←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hT1:T^p=B^p*m^(-p/q):=by unfold T;rw[Real.mul_rpow hB (Real.rpow_nonneg hm _),←Real.rpow_mul hm];congr 1;ring
  have hT2:T^(-(q-p))=B^(-(q-p))*m^(1-p/q):=by
    unfold T
    rw[Real.mul_rpow hB (Real.rpow_nonneg hm _),←Real.rpow_mul hm]
    congr 1
    have hq0:0<q:=by linarith
    field_simp
  rw[hT1,hT2]
  have h1:m*m^(-p/q)=m^(1-p/q):=by
    conv_lhs=>enter [1];rw[←Real.rpow_one m]
    rw[←Real.rpow_add hm0]
    congr 1;ring
  have h2:B^q*B^(-(q-p))=B^p:=by rw[←Real.rpow_add hB0];congr 1;ring
  calc
    _=m*m^(-p/q)*B^p+(p/(q-p))*(B^q*B^(-(q-p)))*m^(1-p/q):=by field_simp <;> ring
    _=(1+p/(q-p))*B^p*m^(1-p/q):=by rw[h1,h2];ring
    _≤_:=le_rfl
end
end R532
