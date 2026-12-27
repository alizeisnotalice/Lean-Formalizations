module

public import R543.ActualCurveUniformMoment

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

def commonLineExponent (D β:ℝ):ℝ:= min 1 (reverseExponent D β)/2

def commonLineConstant (D β:ℝ):ℝ :=
  β⁻¹*16^(reverseExponent D β)+2+256^(commonLineExponent D β)

theorem commonLineExponent_pos {D β:ℝ}(hD:1< D)(hβ:0< β)(hβ1:β< 1):
    0< commonLineExponent D β:=by unfold commonLineExponent;have:=reverseExponent_pos hD hβ hβ1;positivity

theorem commonLineConstant_pos {D β:ℝ}(hβ:0< β):0< commonLineConstant D β:=by unfold commonLineConstant;positivity

def parameterCutoff (dstar:ℝ):ℝ :=min 1 (dstar/4)

theorem parameterCurve_model {n k:ℕ}(hk:2 ≤ k)
    (γ:ℝ→ EVec (n+1)){a b:ℝ}(hγ:finiteTypeCurve γ a b k)
    (μ:Measure ℝ)[IsProbabilityMeasure μ](hSupport:μ.support⊆Icc a b)
    {dstar D β:ℝ}(hdstar:0< dstar)(hdiam:dstar ≤ Metric.diam μ.support)
    (hD:1< D)(hβ:0< β)(hβ1:β< 1)(hUP:uniformlyPerfect μ D β):
    ∃P:CurveGroupModel (n+1) 1 (reverseExponent D β/((k-1:ℕ):ℝ)) (commonLineConstant D β) (commonLineExponent D β),
      P.μ=μ ∧ P.g=clippedCurveJet γ a b 0 :=by
  let δ:=reverseExponent D β
  let r₀:=parameterCutoff dstar
  have hδ:0< δ:=reverseExponent_pos hD hβ hβ1
  have hr₀:0< r₀:=lt_min zero_lt_one (by positivity)
  have hcut:2*r₀ ≤ dstar/2:=by unfold r₀ parameterCutoff;linarith [min_le_right (1:ℝ) (dstar/4)]
  have hSep:=separated_of_support_diam μ hdstar hdiam
  have hμ:μ (Icc a b)ᶜ=0:=measure_mono_null (compl_subset_compl.mpr hSupport) Measure.measure_compl_support
  have hAbs:=uniformlyPerfect_ball_all μ (show 0< dstar/2 by positivity) hr₀ hcut hD hβ hβ1 hUP hSep
  obtain ⟨Qt,hQt,hT⟩:=actual_normal_tangent_mass (by omega) hk γ hγ μ (by simp) hμ hδ
    (show 0 ≤ β⁻¹*r₀^(-δ) by positivity) hAbs
  obtain ⟨C,hC,hC'⟩:=curveJet_uniform_bound (j:=1) γ hγ (by omega)
  obtain ⟨K,hK,hK'⟩:=curveJet_lipschitz (j:=1) γ hγ (by omega)
  let g:=clippedCurveJet γ a b 0
  let G':=clippedCurveJet γ a b 1
  have hgeg:∀x∈Icc a b,g x=γ x:=by
    intro x hx
    simp [g,clippedCurveJet,clampReal_eq hx,curveJet_zero]
  have hDer:∀x∈Icc a b,HasDerivWithinAt g (G' x) (Icc a b) x :=by
    intro x hx
    have hh:=curveJet_hasDerivWithinAt (j:=0) γ hγ.1 hγ.2.1 (by omega) hx
    rw [curveJet_zero] at hh
    have he:G' x=curveJet γ a b 1 x:=by simp [G',clippedCurveJet,clampReal_eq hx]
    rw [he]
    exact hh.congr hgeg (hgeg x hx)
  have hHolder:∀x∈Icc a b,∀y∈Icc a b,‖G' x-G' y‖ ≤ K*|x-y|^(1/(1:ℝ)):=by
    intro x hx y hy
    simpa [G',clippedCurveJet,clampReal_eq hx,clampReal_eq hy] using hK' x hx y hy
  have hLine:lineWideDecay μ 25 r₀ (commonLineConstant D β) (commonLineExponent D β) :=by
    apply lineWideDecay_weaken μ (by norm_num : (1:ℝ) ≤ 25) (inv_nonneg.mpr hβ.le) _
      (show commonLineExponent D β ≤ δ by unfold commonLineExponent;linarith [min_le_right (1:ℝ) δ])
      (uniformlyPerfect_line_decay μ hcut hD hβ hβ1 hUP hSep)
    have hInv:1 ≤ β⁻¹:=(one_le_inv₀ hβ).mpr hβ1.le
    have hPow:1 ≤ (16:ℝ)^δ:=Real.one_le_rpow (by norm_num) hδ.le
    unfold commonLineConstant
    nlinarith [mul_le_mul_of_nonneg_left hPow (inv_nonneg.mpr hβ.le),Real.rpow_nonneg (by norm_num :0 ≤ (256:ℝ)) (commonLineExponent D β)]
  let R:=max |a| |b|
  have hR:0 ≤ R:=(abs_nonneg a).trans (le_max_left _ _)
  have hμae:∀ᵐx∂μ,x∈Icc a b:=hμ
  have hRBound:∀ᵐx∂μ,|x| ≤ R :=by
    filter_upwards [hμae] with x hx
    apply abs_le.mpr
    have ha: -R ≤ a:=(neg_le_neg (le_max_left _ _)).trans (neg_abs_le a)
    have hb:b ≤ R:=(le_abs_self b).trans (le_max_right _ _)
    exact ⟨ha.trans hx.1,hx.2.trans hb⟩
  let P:CurveGroupModel (n+1) 1 (δ/((k-1:ℕ):ℝ)) (commonLineConstant D β) (commonLineExponent D β) :=
    { a:=a
      b:=b
      hab:=hγ.1.le
      g:=g
      D:=G'
      gMeas:=(clippedCurveJet_continuous γ hγ (by omega :0 ≤ k)).measurable
      DMeas:=(clippedCurveJet_continuous γ hγ (by omega :1 ≤ k)).measurable
      C:=C
      K:=K
      Cpos:=hC
      Kpos:=zero_le_one.trans hK
      Dbound:=fun t ht=>by simpa [G',clippedCurveJet,clampReal_eq ht] using hC' t ht
      chord:=chordControl_of_derivative g G' (zero_le_one.trans hK) (by norm_num) hDer (by simpa using hHolder)
      μ:=μ
      ν:=μ
      μFinite:=inferInstance
      μMass:=by simp
      μSupport:=hμ
      νProb:=inferInstance
      dom:=le_rfl
      Qt:=Qt
      Qtpos:=hQt
      tangent:=fun θ hθ s hs hs1=>(measure_mono (show {x| |⟪θ,G' x⟫| < s}⊆{x| |⟪θ,G' x⟫| ≤ s} from by intro x hx; change |⟪θ,G' x⟫| ≤ s; change |⟪θ,G' x⟫| < s at hx; exact hx.le)).trans (hT θ hθ s hs hs1)
      r₀:=r₀
      r₀pos:=hr₀
      lineDecay:=hLine
      R:=R
      Rpos:=hR
      νBound:=hRBound }
  exact ⟨P,rfl,rfl⟩

/-- Literal actual parameter-pushforward conclusion of original main
theorem. The positive even exponent is selected before curve, cutoff,
diameter and parameter probability. -/
theorem actual_finite_type_parameter_flattening (n k:ℕ)(hk:2 ≤ k)
    {D β ε:ℝ}(hD:1< D)(hβ:0< β)(hβ1:β< 1)(hε:0< ε):
    ∃p:ℕ,0< p ∧ Even p ∧ ∀γ:ℝ→ EVec (n+1),∀a b:ℝ,finiteTypeCurve γ a b k→
      ∀μ:Measure ℝ,IsProbabilityMeasure μ→ μ.support⊆Icc a b→
      ∀dstar>0,dstar ≤ Metric.diam μ.support→ uniformlyPerfect μ D β→
      ∃K:ℝ,0 ≤ K ∧ ∀R≥ 1,ballFourierMoment (μ.map γ) p R ≤ K*R^ε :=by
  let δ:=reverseExponent D β
  have hδ:0< δ:=reverseExponent_pos hD hβ hβ1
  have hβtan:0< δ/((k-1:ℕ):ℝ):=div_pos hδ (by exact_mod_cast (show 0< k-1 by omega))
  obtain ⟨p,hp,hEven,hMain⟩:=actual_curve_model_uniform_moment n 1 (by norm_num)
    hβtan (commonLineConstant_pos (D:=D) hβ).le (commonLineExponent_pos hD hβ hβ1) hε
  refine ⟨p,hp,hEven,?_⟩
  intro γ a b hγ μ hProb hSupport dstar hdstar hdiam hUP
  letI:=hProb
  obtain ⟨P,hPμ,hPg⟩:=parameterCurve_model hk γ hγ μ hSupport hdstar hdiam hD hβ hβ1 hUP
  obtain ⟨K,hK,h⟩:=hMain P
  refine ⟨K,hK,?_⟩
  intro R hR
  have hMap:μ.map γ=P.μ.map P.g:=by
    rw [hPμ,hPg]
    apply Measure.map_congr
    have hμ:μ (Icc a b)ᶜ=0:=measure_mono_null (compl_subset_compl.mpr hSupport) Measure.measure_compl_support
    have hAE:∀ᵐx∂μ,x∈Icc a b:=hμ
    filter_upwards [hAE] with x hx
    simp [clippedCurveJet,clampReal_eq hx,curveJet_zero]
  rw [hMap]
  exact h R hR

end
end R543.Actual
