module
public import R532.OtherEdge.CZBadIntegral
public import R532.OtherEdge.LPSquareNorm
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section
namespace R532.OtherEdge
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

theorem lpMeasure_square {s:ℝ}(hs:0<s)(I:Finset ℕ){g:ℝ→ℂ}(hg:Measurable g){t:ℝ}(ht:0<t):
    ENNReal.ofReal (t^2)*volume {x:ℝ|t<lpMagnitude s I g x}≤∫⁻x,ENNReal.ofReal (lpMagnitude s I g x^2):=by
  refine (mul_le_mul_right (measure_mono ?_) _).trans
    (mul_meas_ge_le_lintegral ((lpMagnitude_measurable hs I hg).pow_const (2:ℕ)).ennreal_ofReal (ENNReal.ofReal (t^2)))
  intro x hx
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le hx.le 2)

theorem lpMeasure_bad {s:ℝ}(hs:0<s)(I:Finset ℕ){g:ℝ→ℂ}(hg:Measurable g)(E:Set ℝ){t:ℝ}(ht:0<t):
    ENNReal.ofReal t*(volume.restrict E) {x:ℝ|t<lpMagnitude s I g x}≤∫⁻x in E,ENNReal.ofReal (lpAbsoluteSum s I g x):=by
  refine (mul_le_mul_right (measure_mono ?_) _).trans
    (mul_meas_ge_le_lintegral (μ:=volume.restrict E) (lpAbsoluteSum_measurable hs I hg).ennreal_ofReal (ENNReal.ofReal t))
  intro x hx
  exact ENNReal.ofReal_le_ofReal (hx.le.trans (lpMagnitude_le_sum s I g x))

theorem lpMagnitude_weakOne {s:ℝ}(hs:0<s):
    ∃C>0,∀(I:Finset ℕ){f:ℝ→ℂ},Continuous f→Integrable f→∀t>0,
      ENNReal.ofReal t*volume {x:ℝ|2*t<lpMagnitude s I f x}≤
        ENNReal.ofReal C*(∫⁻x,ENNReal.ofReal ‖f x‖):=by
  obtain ⟨D,hD,hBad⟩:=lpBad_L1_off hs
  let L:ℝ:=4*((2:ℝ)^s)^2
  have hL:0<L:=by unfold L;positivity
  refine ⟨4+2*L+2*D,by positivity,?_⟩
  intro I f hf hI t ht
  let g:=goodPart f t
  let b:=badPart f t
  let E:=enlargedBadSet f t
  let X:={x:ℝ|2*t<lpMagnitude s I f x}
  let G:={x:ℝ|t<lpMagnitude s I g x}
  let B:={x:ℝ|t<lpMagnitude s I b x}
  let A:=∫⁻x,ENNReal.ofReal ‖f x‖
  have hg:Measurable g:=goodPart_measurable hf.measurable _
  have hb:Measurable b:=badPart_measurable hf.measurable _
  have hgi:Integrable g:=goodPart_integrable hf.measurable hI _
  have hbi:Integrable b:=badPart_integrable hf.measurable hI _
  have hG:MeasurableSet G:=measurableSet_lt measurable_const (lpMagnitude_measurable hs I hg)
  have hB:MeasurableSet B:=measurableSet_lt measurable_const (lpMagnitude_measurable hs I hb)
  have he:f=g+b:=by unfold g b badPart;abel
  have hSub:X⊆E∪(G∪(B∩Eᶜ)):=by
    intro x hx
    by_cases h:x∈E
    · exact Or.inl h
    right
    have h':2*t<lpMagnitude s I (g+b) x:=by rw [←he];exact hx
    rcases lpMagnitude_large_split hs I hgi hbi ht h' with h1|h2
    · exact Or.inl h1
    · exact Or.inr ⟨h2,h⟩
  have hE:ENNReal.ofReal t*volume E≤ENNReal.ofReal 4*A:=by
    refine (mul_le_mul_right (enlargedBadSet_budget hI ht) _).trans_eq ?_
    rw [←mul_assoc,←ENNReal.ofReal_mul ht.le]
    congr 2
    field_simp
  have hgood:ENNReal.ofReal t*volume G≤ENNReal.ofReal (2*L)*A:=by
    have H:= (lpMeasure_square hs I hg ht).trans ((lpMagnitude_L2 hs I hg hgi (goodPart_memLp_two hf hI ht)).trans
      (mul_le_mul_right (goodPart_square_integral hf hI ht) _))
    have HH:=mul_le_mul_right H (ENNReal.ofReal (1/t))
    change ENNReal.ofReal (1/t)*(ENNReal.ofReal (t^2)*volume G)≤ENNReal.ofReal (1/t)*(ENNReal.ofReal L*(ENNReal.ofReal (2*t)*A)) at HH
    rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity),show 1/t*t^2=t by field_simp,
      ←mul_assoc,←mul_assoc,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
      show 1/t*L*(2*t)=2*L by field_simp <;> ring] at HH
    exact HH
  have hbad:ENNReal.ofReal t*volume (B∩Eᶜ)≤ENNReal.ofReal (2*D)*A:=by
    rw [←Measure.restrict_apply hB]
    refine (lpMeasure_bad hs I hb Eᶜ ht).trans ?_
    simp_rw [lpAbsoluteSum_enorm]
    refine (hBad hf.measurable hI t I).trans ?_
    simp_rw [←ofReal_norm]
    refine (mul_le_mul_right (badPart_mass hf.measurable hI t) _).trans_eq ?_
    rw [←mul_assoc,show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul hD.le,mul_comm D]
  change ENNReal.ofReal t*volume X≤_
  refine (mul_le_mul_right ((measure_mono hSub).trans
    ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _))) _).trans ?_
  rw [mul_add,mul_add]
  refine (add_le_add hE (add_le_add hgood hbad)).trans_eq ?_
  rw [←add_mul,←add_mul,←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end
end R532.OtherEdge
