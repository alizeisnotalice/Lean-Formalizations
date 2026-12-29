module
public import R532.MixedNecessityLogTransfer

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 5000000

theorem mixedNecessity_log_inverse_eq (s s₀ γ:ℝ)(f:GlideSchwartz):
    mixedNecessityInverse s γ 0 0 (shortWeightedInput (s-s₀) γ f)=mixedNecessityInverse s₀ 0 0 0 f:=by
  unfold mixedNecessityInverse shortWeightedInput
  simp only [neg_zero]
  rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
    (glidePaperSymbol_temperate _ _ _ _) (glidePaperSymbol_temperate _ _ _ _)]
  have H:glidePaperSymbol (-s) (-γ) 0 0 * glidePaperSymbol (s-s₀) γ 0 0=glidePaperSymbol (-s₀) 0 0 0:=by
    funext η
    change glidePaperSymbol (-s) (-γ) 0 0 η*glidePaperSymbol (s-s₀) γ 0 0 η=_
    unfold glidePaperSymbol actualLogWeight
    simp only [Real.rpow_zero,mul_one]
    rw [←Complex.ofReal_mul]
    congr 1
    let J:=actualJapanese (2*Real.pi*η)
    let L:=actualLogLevel 1 (2*Real.pi*η)
    have hJ:0<J:=zero_lt_one.trans_le (actualJapanese_ge_one _)
    have hL:0<L:=actualLogLevel_pos _ _
    change (J^(-s)*L^(-γ))*(J^(s-s₀)*L^γ)=J^(-s₀)
    calc
      _=(J^(-s)*J^(s-s₀))*(L^(-γ)*L^γ):=by ring
      _=_:=by rw [←Real.rpow_add hJ,←Real.rpow_add hL,neg_add_cancel,Real.rpow_zero,mul_one];congr 1;ring
  rw [H]

theorem mixedNecessity_log_maximal_eq (α s s₀ γ:ℝ)(f:GlideSchwartz)(x:ℝ):
    actualEndpointMaximal α s γ 0 0 (shortWeightedInput (s-s₀) γ f) x=
      actualEndpointMaximal α s₀ 0 0 0 f x:=by
  unfold actualEndpointMaximal
  simp_rw [mixedNecessity_physical_evolution,mixedNecessity_log_inverse_eq]

theorem actualMixed_local_cubic_strict_log_failure {α s γ:ℝ}(hα:0<α)(hα1:α<1)(hs:s<α/6)
    {p q:ℝ≥0∞}(hp:2≤p){U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty):
    ¬actualMixedWeakBound α s γ 0 0 p q U:=by
  intro hWeak
  let D:=α/6-s
  have hD:0<D:=sub_pos.mpr hs
  obtain ⟨K,hK,hTransfer⟩:=mixedNecessityLogTransfer_bound hD γ hp
  obtain ⟨C,hC,H⟩:=hWeak
  have hWeak0:actualMixedWeakBound α (α/6) 0 0 0 p q U:=by
    refine ⟨C*K,by positivity,?_⟩
    intro f E hE hSub hE0 hEfin ell hell hMax
    let g:=shortWeightedInput (-D) γ f
    have hg:g=shortWeightedInput (s-α/6) γ f:=by unfold g D;congr 1;ring
    have HMax:∀ᵐx∂volume.restrict E,ENNReal.ofReal ell≤actualEndpointMaximal α s γ 0 0 g x:=by
      filter_upwards [hMax] with x hx
      rw [hg,mixedNecessity_log_maximal_eq]
      exact hx
    refine (H g E hE hSub hE0 hEfin ell hell HMax).trans ?_
    calc
      _≤ENNReal.ofReal C*(ENNReal.ofReal K*eLpNorm f p volume):=mul_le_mul_right (hTransfer f) _
      _=_:=by rw [←mul_assoc,←ENNReal.ofReal_mul hC.le]
  exact actualMixed_local_cubic_weak_failure hα hα1 (s:=α/6) le_rfl hp hU hUn hWeak0

/-- Necessary part of the exact q<p local pure-power classification
from the original manuscript, with the strict endpoint for p≥3
and the distinction at q>3. -/
theorem actualMixed_q_lt_p_local_all_necessary {α s:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hq:1≤q)(hqp:q<p){U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty)
    (hWeak:actualMixedWeakBound α s 0 0 0 p q U):
    (3<q→ α*(1/2-(1/q).toReal)≤ s) ∧
    (q≤3→p<3→ α/2*(1/p).toReal≤ s) ∧
    (q≤3→3≤p→ α/6< s):=by
  have hp:1≤p:=hq.trans hqp.le
  refine ⟨fun hq3=>(actualMixed_q_lt_p_local_necessary hα hα1 hq3 hqp hU hUn hWeak).1,
    fun _ _=>actualMixed_local_moving_necessary hα hα1 hp hU hUn hWeak,?_⟩
  intro _ hp3
  by_contra! hs
  exact actualMixed_local_cubic_weak_failure hα hα1 hs ((by norm_num : (2:ℝ≥0∞)≤3).trans hp3) hU hUn hWeak

/-- All strict lower power boundaries survive arbitrary fixed first
logarithmic factors in the original local q<p ranges. -/
theorem actualMixed_q_lt_p_local_log_power_necessary {α s γ:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hq:1≤q)(hqp:q<p){U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty)
    (hWeak:actualMixedWeakBound α s γ 0 0 p q U):
    (3<q→ α*(1/2-(1/q).toReal)≤ s ∧ (s=α*(1/2-(1/q).toReal)→0≤γ)) ∧
    (q≤3→p<3→ α/2*(1/p).toReal≤ s) ∧
    (q≤3→3≤p→ α/6≤ s):=by
  have hp:1≤p:=hq.trans hqp.le
  refine ⟨fun hq3=>actualMixed_q_lt_p_local_necessary hα hα1 hq3 hqp hU hUn hWeak,
    fun _ _=>actualMixed_local_moving_necessary hα hα1 hp hU hUn hWeak,?_⟩
  intro _ hp3
  by_contra! hs
  exact actualMixed_local_cubic_strict_log_failure hα hα1 hs ((by norm_num : (2:ℝ≥0∞)≤3).trans hp3) hU hUn hWeak

end
end R532
