module
public import R532.ActualAnnularCubicFinalMass

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

theorem restricted_mass_cube_tail {α:Type*}[MeasurableSpace α](μ:Measure α)[IsFiniteMeasure μ]
    (g:α→ℂ)(hg:Measurable g)(hI:Integrable (fun x=>‖g x‖) μ)(B ε:ℝ)(hB:0≤B)(hε:0≤ε)(hε1:ε<1/3)
    (hMass:∀S: Set α,MeasurableSet S→(∫x in S,‖g x‖∂μ)≤B*(μ.real S)^(2/3+ε)):
    ∀t>0,(μ {x|t<‖g x‖})≤ENNReal.ofReal ((B*(μ.real univ)^ε)^3*t^(-3:ℝ)):=by
  intro t ht
  let S:={x:α|t<‖g x‖}
  let m:=μ.real univ
  let s:=μ.real S
  have hs:0≤s:=measureReal_nonneg
  have hm:0≤m:=measureReal_nonneg
  have hsm:s≤m:=measureReal_mono (subset_univ _) (measure_ne_top _ _)
  have HS:MeasurableSet S:=measurableSet_lt measurable_const hg.norm
  by_cases hz:s=0
  · change μ S≤_
    rw[←ENNReal.ofReal_toReal (measure_ne_top μ S)]
    change ENNReal.ofReal s≤_
    rw[hz,ENNReal.ofReal_zero]
    exact bot_le
  have hs0:0<s:=lt_of_le_of_ne hs (Ne.symm hz)
  have hL:t*s≤B*s^(2/3+ε):=by
    have H:=setIntegral_mono_on (integrable_const t) hI.integrableOn HS (fun x hx=>hx.le)
    rw[setIntegral_const,smul_eq_mul,mul_comm] at H
    exact H.trans (hMass S HS)
  have hT:t*s^(1/3:ℝ)≤B*m^ε:=by
    have h1:(s^(2/3:ℝ))>0:=Real.rpow_pos_of_pos hs0 _
    have H:t*s^(1/3:ℝ)*s^(2/3:ℝ)≤B*m^ε*s^(2/3:ℝ):=by
      have hE:s^(1/3:ℝ)*s^(2/3:ℝ)=s:=by rw[←Real.rpow_add hs0];norm_num
      have hE':s^(2/3+ε)=s^ε*s^(2/3:ℝ):=by rw[←Real.rpow_add hs0];congr 1;ring
      calc
        _=t*s:=by rw[mul_assoc,hE]
        _≤B*s^(2/3+ε):=hL
        _≤_:=by rw[hE',←mul_assoc];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hsm hε) hB) (Real.rpow_nonneg hs _)
    exact le_of_mul_le_mul_right H h1
  have hDiv:s^(1/3:ℝ)≤B*m^ε/t:=(le_div_iff₀ ht).mpr (by simpa[mul_comm] using hT)
  have H:=pow_le_pow_left₀ (Real.rpow_nonneg hs _) hDiv 3
  rw[←Real.rpow_mul_natCast hs] at H
  norm_num at H
  have hEnd:s≤(B*m^ε)^3*t^(-3:ℝ):=by
    rw[Real.rpow_neg ht.le,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
    rw[←div_eq_mul_inv,←div_pow]
    exact H
  change μ S≤_
  rw[←ENNReal.ofReal_toReal (measure_ne_top μ S)]
  exact ENNReal.ofReal_le_ofReal hEnd

theorem restricted_mass_square {α:Type*}[MeasurableSpace α](μ:Measure α)[IsFiniteMeasure μ]
    (g:α→ℂ)(hg:Measurable g)(hI:Integrable (fun x=>‖g x‖) μ)
    (hI2:Integrable (fun x=>‖g x‖^2) μ)
    (B ε:ℝ)(hB:0≤B)(hε:0≤ε)(hε1:ε<1/3)
    (hMass:∀S:Set α,MeasurableSet S→(∫x in S,‖g x‖∂μ)≤B*(μ.real S)^(2/3+ε)):
    (∫x,‖g x‖^2∂μ)≤3*B^2*(μ.real univ)^(1/3+2*ε):=by
  let m:=μ.real univ
  have hm:0≤m:=measureReal_nonneg
  by_cases hmz:m=0
  · have H:μ univ=0:=by rw[←ENNReal.ofReal_toReal (measure_ne_top μ univ)];change ENNReal.ofReal m=0;rw[hmz,ENNReal.ofReal_zero]
    have Hμ:μ=0:=Measure.measure_univ_eq_zero.mp H
    simp[Hμ];positivity
  have hm0:0<m:=lt_of_le_of_ne hm (Ne.symm hmz)
  by_cases hBz:B=0
  · have hZero:(∫x,‖g x‖∂μ)=0:=by
      have H:=hMass univ MeasurableSet.univ
      rw[setIntegral_univ,hBz,zero_mul] at H
      exact le_antisymm H (integral_nonneg fun _=>norm_nonneg _)
    have hh: (fun x=>‖g x‖)=ᵐ[μ] 0:=(integral_eq_zero_iff_of_nonneg (fun _=>norm_nonneg _) hI).mp hZero
    have H:(fun x=>‖g x‖^2)=ᵐ[μ](fun _=>0):=by filter_upwards[hh] with x hx;rw[show ‖g x‖=0 from hx];norm_num
    rw[integral_congr_ae H]
    simp[hBz]
  have hB0:0<B:=lt_of_le_of_ne hB (Ne.symm hBz)
  let D:=B*m^ε
  let T:=D*m^(-1/3:ℝ)
  have hD:0<D:=by unfold D;positivity
  have hT:0<T:=by unfold T;positivity
  have hTail:=restricted_mass_cube_tail μ g hg hI B ε hB hε hε1 hMass
  let F:=fun t:ℝ=>μ {x|t<‖g x‖}*ENNReal.ofReal (2*t^(2-1:ℝ))
  have hF1:∀ᵐt∂volume.restrict (Ioo (0:ℝ) T),F t≤ENNReal.ofReal (2*m)*ENNReal.ofReal (t^(2-1:ℝ)):=by
    filter_upwards[ae_restrict_mem measurableSet_Ioo] with t ht
    unfold F
    rw[ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
    have H:μ {x|t<‖g x‖}≤ENNReal.ofReal m:=by
      unfold m Measure.real
      rw[ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact measure_mono (subset_univ _)
    calc
      _≤ENNReal.ofReal m*(ENNReal.ofReal 2*ENNReal.ofReal (t^(2-1:ℝ))):=mul_le_mul' H le_rfl
      _=_:=by rw[←mul_assoc,←ENNReal.ofReal_mul hm]; ring_nf
  have hF2:∀ᵐt∂volume.restrict (Ici T),F t≤ENNReal.ofReal (2*D^3)*ENNReal.ofReal (t^(-1-1:ℝ)):=by
    filter_upwards[ae_restrict_mem measurableSet_Ici] with t ht
    have ht0:0<t:=hT.trans_le ht
    have H:=mul_le_mul' (hTail t ht0) (le_refl (ENNReal.ofReal (2*t^(2-1:ℝ))))
    unfold F
    change _≤_
    refine H.trans_eq ?_
    change ENNReal.ofReal (D^3*t^(-3:ℝ))*ENNReal.ofReal (2*t^(2-1:ℝ))=_
    rw[←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw[show (D^3*t^(-3:ℝ))*(2*t^(2-1:ℝ))=2*D^3*(t^(-3:ℝ)*t^(2-1:ℝ)) by ring,
      ←Real.rpow_add ht0]
    congr 2;ring
  have hInt:(ENNReal.ofReal (∫x,‖g x‖^2∂μ))=∫⁻x,‖g x‖ₑ^(2:ℝ)∂μ:=by
    rw[ofReal_integral_eq_lintegral_ofReal hI2 (ae_of_all _ fun _=>sq_nonneg _)]
    apply lintegral_congr
    intro x
    rw[←ofReal_norm,show (2:ℝ)=(2:ℕ) by norm_num,ENNReal.rpow_natCast,←ENNReal.ofReal_pow (norm_nonneg _)]
  rw[←ENNReal.ofReal_le_ofReal_iff (by positivity),hInt,layercake_power_actual μ hg (by norm_num:0<(2:ℝ))]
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
  rw[lintegral_const_mul _ (show Measurable (fun t:ℝ=>ENNReal.ofReal (t^(2-1:ℝ))) from (measurable_id.pow_const _).ennreal_ofReal),
    lintegral_const_mul _ (show Measurable (fun t:ℝ=>ENNReal.ofReal (t^(-1-1:ℝ))) from (measurable_id.pow_const _).ennreal_ofReal)]
  rw[positive_power_interval 2 T (by norm_num) hT.le,negative_power_tail 1 T (by norm_num) hT]
  rw[←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hT2:T^(2:ℝ)=D^2*m^(-2/3:ℝ):=by
    unfold T
    rw[Real.mul_rpow hD.le (by positivity),←Real.rpow_mul hm,Real.rpow_two]
    congr 1;ring
  have hTinv:T^(-1:ℝ)=D⁻¹*m^(1/3:ℝ):=by
    unfold T
    rw[Real.mul_rpow hD.le (by positivity),←Real.rpow_mul hm,Real.rpow_neg_one]
    congr 1;ring
  rw[hT2,hTinv,div_one]
  have he₁:m*m^(-2/3:ℝ)=m^(1/3:ℝ):=by
    conv_lhs=>enter [1];rw[←Real.rpow_one m]
    rw[←Real.rpow_add hm0];norm_num
  have he₂:D^3*D⁻¹=D^2:=by field_simp[hD.ne'] <;> ring
  calc
    _=D^2*(m*m^(-2/3:ℝ))+2*(D^3*D⁻¹)*m^(1/3:ℝ):=by ring
    _=3*D^2*m^(1/3:ℝ):=by rw[he₁,he₂];ring
    _=3*B^2*m^(1/3+2*ε):=by
      unfold D
      rw[mul_pow,←Real.rpow_mul_natCast hm,show ε*(2:ℕ)=2*ε by push_cast;ring]
      rw[show 3*(B^2*m^(2*ε))*m^(1/3:ℝ)=3*B^2*(m^(2*ε)*m^(1/3:ℝ)) by ring,←Real.rpow_add hm0]
      congr 2;ring
    _≤_:=le_rfl

end
end R532.CFJLZSelection
