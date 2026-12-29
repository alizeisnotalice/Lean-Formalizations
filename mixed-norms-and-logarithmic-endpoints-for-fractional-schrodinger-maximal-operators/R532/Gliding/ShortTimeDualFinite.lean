module
public import R532.Gliding.ShortTimeDualCore

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

def shortDualPower (b:ℝ)(z:ℂ):ℂ:=((‖z‖^(b-2):ℝ):ℂ)*(starRingEnd ℂ z)

theorem shortDualPower_norm {b:ℝ}(hb:1<b)(z:ℂ):‖shortDualPower b z‖=‖z‖^(b-1):=by
  by_cases h:z=0
  · subst z
    simp [shortDualPower,Real.zero_rpow (show b-1≠0 by linarith)]
  · have H:0<‖z‖:=norm_pos_iff.mpr h
    unfold shortDualPower
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg H.le _),Complex.norm_conj]
    calc
      _=‖z‖^(b-2)*‖z‖^(1:ℝ):=by rw [Real.rpow_one]
      _=_:=by rw [←Real.rpow_add H];congr 1;ring

theorem shortDualPower_pair {b:ℝ}(hb:1<b)(z:ℂ):
    z*shortDualPower b z=((‖z‖^b:ℝ):ℂ):=by
  by_cases h:z=0
  · subst z
    simp [shortDualPower,Real.zero_rpow (show b≠0 by linarith)]
  · have H:0<‖z‖:=norm_pos_iff.mpr h
    unfold shortDualPower
    rw [mul_left_comm,Complex.mul_conj']
    change ((‖z‖^(b-2):ℝ):ℂ)*(‖z‖:ℂ)^2=_
    rw [←Complex.ofReal_pow,←Complex.ofReal_mul,←Real.rpow_two,←Real.rpow_add H]
    congr 1;ring

theorem shortDualPower_measurable {K:ℝ→ℂ}(hK:Measurable K)(b:ℝ):
    Measurable (fun x=>shortDualPower b (K x)):=by
  unfold shortDualPower
  exact (Complex.continuous_ofReal.measurable.comp (shortNonneg_rpow_measurable hK.norm (fun _=>norm_nonneg _) _)).mul
    (Complex.continuous_conj.measurable.comp hK)

theorem shortDualPower_integral_norm {K:ℝ→ℂ}(hK:Measurable K){b:ℝ}(hb:1<b)
    (hI:Integrable (fun x=>‖K x‖^b)):
    let q:=Real.conjExponent b
    MemLp (fun x=>shortDualPower b (K x)) (ENNReal.ofReal q) volume ∧
      eLpNorm (fun x=>shortDualPower b (K x)) (ENNReal.ofReal q) volume=
        ENNReal.ofReal ((∫x,‖K x‖^b)^(1/q)):=by
  dsimp only
  let q:=Real.conjExponent b
  have hq:Real.HolderConjugate b q:=Real.HolderConjugate.conjExponent hb
  let h:=fun x=>shortDualPower b (K x)
  have hm:Measurable h:=shortDualPower_measurable hK b
  have hPow:∀x:ℝ,‖h x‖^q=‖K x‖^b:=by
    intro x
    unfold h
    rw [shortDualPower_norm hb,←Real.rpow_mul (norm_nonneg _),hq.sub_one_mul_conj]
  have hq0:0<q:=hq.symm.pos
  have hMem:MemLp h (ENNReal.ofReal q) volume:=by
    apply (integrable_norm_rpow_iff hm.aestronglyMeasurable (by positivity) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hq0.le]
    exact hI.congr (ae_of_all _ (fun x=>(hPow x).symm))
  refine ⟨hMem,?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top hm.aestronglyMeasurable,ENNReal.toReal_ofReal hq0.le]
  have H:(∫⁻ x,‖h x‖ₑ^q)=∫⁻ x,ENNReal.ofReal (‖K x‖^b):=by
    apply lintegral_congr
    intro x
    rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,hPow]
  rw [H,←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun x=>Real.rpow_nonneg (norm_nonneg _) _)),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg (fun x=>Real.rpow_nonneg (norm_nonneg _) _)) (one_div_nonneg.mpr hq0.le)]

theorem shortDual_finite_exact {K:ℝ→ℂ}(hK:Measurable K){b:ℝ}(hb:1<b)
    (hMem:MemLp K (ENNReal.ofReal b) volume){p:ℝ≥0∞}[ENNReal.HolderConjugate (ENNReal.ofReal b) p]
    (S:ℝ≥0∞)(hBound:∀g:GlideSchwartz,‖∫x,K x*g x‖ₑ≤S*eLpNorm g p volume):
    (∫⁻ x,‖K x‖ₑ^b)^(1/b)≤S:=by
  by_cases hS:S=∞
  · rw [hS];exact le_top
  let q:=Real.conjExponent b
  have hq:Real.HolderConjugate b q:=Real.HolderConjugate.conjExponent hb
  letI:ENNReal.HolderConjugate (ENNReal.ofReal b) (ENNReal.ofReal q):=hq.ennrealOfReal
  have hp:p=ENNReal.ofReal q:=ENNReal.HolderConjugate.unique (ENNReal.ofReal b) p (ENNReal.ofReal q)
  have hb0:0<b:=hq.pos
  have hq0:0<q:=hq.symm.pos
  have hI:Integrable (fun x=>‖K x‖^b):=by
    simpa only [ENNReal.toReal_ofReal hb0.le] using hMem.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  let h:=fun x=>shortDualPower b (K x)
  obtain ⟨hh,hn⟩:=shortDualPower_integral_norm hK hb hI
  have H:=shortDual_finite_extension (K:=K) (h:=h) (p:=ENNReal.ofReal b) (q:=ENNReal.ofReal q)
    ENNReal.ofReal_ne_top hMem hh S hS (by intro g;simpa only [hp] using hBound g)
  let U:=∫x,‖K x‖^b
  have hU:0≤U:=integral_nonneg (fun x=>Real.rpow_nonneg (norm_nonneg _) _)
  have hEq:(∫x,K x*h x)=(U:ℂ):=by
    unfold U h
    simp_rw [shortDualPower_pair hb]
    exact integral_complex_ofReal (μ:=volume) (f:=fun x:ℝ=>‖K x‖^b)
  rw [hEq,←ofReal_norm,Complex.norm_real,Real.norm_of_nonneg hU,hn] at H
  have HU:(∫⁻ x,‖K x‖ₑ^b)=ENNReal.ofReal U:=by
    unfold U
    rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun x=>Real.rpow_nonneg (norm_nonneg _) _))]
    apply lintegral_congr
    intro x
    rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hb0.le]
  rw [HU]
  by_cases hU0:U=0
  · rw [hU0,ENNReal.ofReal_zero,ENNReal.zero_rpow_of_pos (one_div_pos.mpr hb0)]
    exact zero_le
  have hUpos:0<U:=lt_of_le_of_ne hU (Ne.symm hU0)
  have Hpow:U=U^(1/b)*U^(1/q):=by
    rw [←Real.rpow_add hUpos,one_div,one_div,hq.inv_add_inv_eq_one,Real.rpow_one]
  have HH:=ENNReal.toReal_mono (ENNReal.mul_ne_top hS ENNReal.ofReal_ne_top) H
  rw [ENNReal.toReal_ofReal hU,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hU _)] at HH
  change U≤S.toReal*U^(1/q) at HH
  conv_lhs at HH=>rw [Hpow]
  have H' := le_of_mul_le_mul_right HH (Real.rpow_pos_of_pos hUpos (1/q))
  rw [ENNReal.ofReal_rpow_of_nonneg hU (one_div_nonneg.mpr hb0.le)]
  exact (ENNReal.ofReal_le_ofReal H').trans_eq (ENNReal.ofReal_toReal hS)

end
end R532
