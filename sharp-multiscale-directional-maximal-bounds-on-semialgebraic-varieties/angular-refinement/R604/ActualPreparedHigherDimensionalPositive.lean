module
public import R604.ActualPreparedHigherDimensionalHard

@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- Genuine positive group operator in the prepared higher-dimensional
case: only the lower-dimensional induction estimate remains as an
input; the single sampled partition and error are already actual. -/
theorem actual_prepared_higherDimensional_positive (n s m:ℕ)(hm:2≤m):
    ∃M:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀{E:ℕ}{α:Type*}[Fintype α]
      (P:SamplingPreparedCell m (n+1) s E α)(Q:ℕ[X])(hQ:P.K≤((Q.eval E:ℕ):ℝ))
      (hN:1≤Fintype.card α)(f:AmbientL2 (n+1))
      (L:ℝ≥0∞)
      (hInd:∀(T:Finset (Ambient m)){S:Set (Ambient m)}{W:Ambient m→Fin (s*(n+1))→Ambient (n+1)},
        GroupCarrier ((samplingGroupComplexityPoly m (n+1) s P.b).eval E) m S W→
        (∀z∈T,z∈S)→∀g:AmbientL2 (n+1),
        (∫⁻x,(groupMaximal T W g x)^2∂volume)≤
          L*(T.card:ℝ≥0∞)^(((m:ℝ)-1)/(m:ℝ))*ENNReal.ofReal ‖g‖^2),
      (∫⁻x,(groupMaximal Finset.univ P.original f x)^2∂volume)≤
        C*(ENNReal.ofReal (samplingAnalyticBudget m (n+1) s P.b Q E))^M*
          (3*L*(((samplingGroupCountPoly m (n+1) s P.b).eval E:ℕ):ℝ≥0∞)^(1-((m:ℝ)-1)/(m:ℝ))+2)*
          (Fintype.card α:ℝ≥0∞)^((m:ℝ)/(m+1:ℕ))*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨M,C,hC,H⟩:=actual_prepared_higherDimensional_smooth n s m hm
  obtain ⟨b,B,hb,hB,HB⟩:=actual_smooth_reduction n s
  let c:=ENNReal.ofReal b
  have hc:c≠0:=(ENNReal.ofReal_pos.mpr hb).ne'
  have hc':c≠⊤:=ENNReal.ofReal_ne_top
  refine ⟨M,c⁻¹^2*C,by have :=ENNReal.inv_ne_top.mpr hc;finiteness,?_⟩
  intro E α _ P Q hQ hN f L hInd
  by_cases hf:f=0
  · subst f
    simpa using groupMaximalL2_integral_square (Finset.univ:Finset α) P.original (0:AmbientL2 (n+1))
  have hNe:ambientAbsLp f≠0:=by
    intro h
    have H:=ambientAbsLp_norm f
    rw [h,norm_zero] at H
    exact hf (norm_eq_zero.mp H.symm)
  have hComp:=H P Q hQ hN (ambientAbsLp f) hNe L
    (fun T S W hC hT=>hInd T hC hT (ambientAbsLp f))
  rw [ambientAbsLp_norm] at hComp
  have hAE:∀ᵐx:Ambient (n+1)∂volume,
      groupMaximal Finset.univ P.original f x≤
        c⁻¹*smoothGroupMaxRat Finset.univ P.original (ambientAbsLp f) x:=by
    filter_upwards [HB Finset.univ P.original f] with x hx
    have he:=mul_le_mul' (a:=c⁻¹) le_rfl hx.1
    rw [←mul_assoc,ENNReal.inv_mul_cancel hc hc',one_mul] at he
    exact he
  apply (lintegral_mono_ae (hAE.mono (fun _ h=>pow_le_pow_left' h 2))).trans
  simp only [mul_pow]
  rw [lintegral_const_mul _ ((smoothGroupMaxRat_measurable _ _ _).pow_const 2)]
  exact (mul_le_mul' le_rfl hComp).trans_eq (by ring)

end
end R604
