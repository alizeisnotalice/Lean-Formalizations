module

public import Gap.Endpoint.SmoothListEnvelope
public import Gap.Endpoint.ResponseGradientLaw
public import Gap.Angular.ClippingGraphNorm

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry InnerProductSpace YauGap.Limit
open scoped ContDiff ENNReal Topology InnerProductSpace

variable {n : ℕ} {ρ a : Amb n → ℝ} {A : Amb n → End n} {ι : Type*}

private theorem graph_smooth_pointwise_approximation (p : RoundDensityBounds ρ)
    (u : RoundDomain n) :
    ∃ f : ℕ → Amb n → ℝ, ∃ hf : ∀ j, ContDiff ℝ ∞ (f j),
      Tendsto (fun j => smoothRoundH2 (round n) (round_support n) (f j) (hf j)) atTop (𝓝 u) ∧
        ∀ᵐ x ∂weighted ρ, Tendsto (fun j => f j x) atTop (𝓝 (weightedH2Value p u x)) := by
  let lift (f : SmoothSphereTests n) := smoothRoundH2 (round n) (round_support n) f.val
    (SmoothSphereTests.smooth f)
  obtain ⟨w,hw,hwLim⟩ := mem_closure_iff_seq_limit.mp (smoothRoundH2_denseRange (round_support n) u)
  choose f hf using hw
  have hLift : Tendsto (lift ∘ f) atTop (𝓝 u) := hwLim.congr fun j => (hf j).symm
  let V := weightedH2Value p
  have hV := V.continuous.continuousAt.tendsto.comp hLift
  obtain ⟨σ,hσ,hPoint⟩ := (tendstoInMeasure_of_tendsto_Lp hV).exists_seq_tendsto_ae
  refine ⟨fun j => (f (σ j)).val,fun j => SmoothSphereTests.smooth (f (σ j)),
    hLift.comp hσ.tendsto_atTop,?_⟩
  have hEq (j : ℕ) : V (lift (f (σ j))) =ᵐ[weighted ρ] (f (σ j)).val :=
    weightedH2Value_smooth_ae p (SmoothSphereTests.smooth (f (σ j)))
  filter_upwards [hPoint,(ae_all_iff).mpr hEq] with x hx he
  exact hx.congr he

theorem responseGradientLaw_ac_weighted (p : RoundDensityBounds ρ) (s : ℝ) :
    responseGradientLaw ρ A s a ≪ weighted ρ := by
  have hω : round n ≪ weighted ρ := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  intro S hS
  have hωS := hω hS
  unfold responseGradientLaw
  rw [add_apply,smul_apply,smul_eq_mul,
    withDensity_absolutelyContinuous _ _ hS,withDensity_absolutelyContinuous _ _ hωS,mul_zero,add_zero]

/-- The gradient law of (5.6) tests a whole list of physical graph errors
at once. Its exception cost is governed by the Euclidean length of the
form norms, independently of the number of mask labels. -/
theorem graphEnvelope_clipping (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s C e : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C) (he : 0 ≤ e)
    (ha : ContDiff ℝ ∞ a) (I : Finset ι) (u : ι → RoundDomain n)
    (hClip : ∀ H : Amb n → ℝ, ContDiff ℝ ∞ H →
      clipRegionBudget n ρ A s a H ≤ C*smoothFormNorm n ρ A s H +
        e*(1+smoothFormNorm n ρ A s H)) :
    let H x := Real.sqrt (∑ i ∈ I, (weightedH2Value p (u i) x)^2)
    let G := Real.sqrt (∑ i ∈ I, (graphClipNorm p h s (u i))^2)
    responseGradientLaw ρ A s a {x | |a x| ≤ H x} ≤ ENNReal.ofReal (C*G+e*(1+G)) := by
  dsimp only
  let ν := responseGradientLaw ρ A s a
  let _ := responseGradientLaw_isFinite hn h hs ha
  let τ := weighted ρ
  let V := weightedH2Value p
  let H x := Real.sqrt (∑ i ∈ I, (V (u i) x)^2)
  let G := Real.sqrt (∑ i ∈ I, (graphClipNorm p h s (u i))^2)
  let S := {x | |a x| ≤ H x}
  have hH : Measurable H := (Finset.measurable_sum I (fun i _ =>
    (Lp.stronglyMeasurable (V (u i))).measurable.pow_const 2)).sqrt
  have hS : MeasurableSet S := measurableSet_le ha.continuous.abs.measurable hH
  have hac : ν ≪ τ := responseGradientLaw_ac_weighted p s
  choose f hf hGraph hPoint using fun i => graph_smooth_pointwise_approximation p (u i)
  let g i j := smoothRoundH2 (round n) (round_support n) (f i j) (hf i j)
  have hForm (i : ι) : Tendsto (fun j => smoothFormNorm n ρ A s (f i j)) atTop
      (𝓝 (graphClipNorm p h s (u i))) := by
    have hb := (graphClipNorm_continuous p h s).continuousAt.tendsto.comp (hGraph i)
    apply hb.congr
    intro j
    exact graphClipNorm_smooth hn p h s (hf i j)
  have hFinite : Tendsto (fun j => ∑ i ∈ I, (smoothFormNorm n ρ A s (f i j))^2) atTop
      (𝓝 (∑ i ∈ I, (graphClipNorm p h s (u i))^2)) :=
    tendsto_finsetSum I (fun i _ => (hForm i).pow 2)
  have hPointAll : ∀ᵐ x ∂ν, ∀ i ∈ I, Tendsto (fun j => f i j x) atTop (𝓝 (V (u i) x)) :=
    hac ((ae_ball_iff I.finite_toSet.countable).mpr (fun i _ => hPoint i))
  have hFix {ε : ℝ} (hε : 0 < ε) :
      ν.real S ≤ C*Real.sqrt ((∑ i ∈ I, (graphClipNorm p h s (u i))^2)+ε^2)+
        e*(1+Real.sqrt ((∑ i ∈ I, (graphClipNorm p h s (u i))^2)+ε^2)) := by
    let W j := smoothListEnvelope I ε (fun i => f i j)
    let S' j := {x | |a x| ≤ W j x}
    let N j := Real.sqrt ((∑ i ∈ I, (smoothFormNorm n ρ A s (f i j))^2)+ε^2)
    have hW (j : ℕ) : ContDiff ℝ ∞ (W j) := smoothListEnvelope_smooth I _ (fun i _ => hf i j) hε
    have hS' (j : ℕ) : MeasurableSet (S' j) := measurableSet_le ha.continuous.abs.measurable
      (hW j).continuous.measurable
    have hNorm (j : ℕ) : smoothFormNorm n ρ A s (W j) ≤ N j :=
      Real.le_sqrt_of_sq_le (smoothListEnvelope_form hn h I _ (fun i _ => hf i j) hs hε)
    have hRetain : ∀ᵐ x ∂ν, x ∈ S → ∀ᶠ j in atTop, x ∈ S' j := by
      filter_upwards [hPointAll] with x hx hXS
      have hLP := (tendsto_finsetSum I (fun i hi => (hx i hi).pow 2)).add_const (ε^2)
      have hLim : Tendsto (fun j => W j x) atTop (𝓝 (Real.sqrt ((∑ i ∈ I, (V (u i) x)^2)+ε^2))) :=
        hLP.sqrt
      have hStrict : |a x| < Real.sqrt ((∑ i ∈ I, (V (u i) x)^2)+ε^2) :=
        (show |a x| ≤ H x from hXS).trans_lt (Real.sqrt_lt_sqrt
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (lt_add_of_pos_right _ (sq_pos_of_pos hε)))
      exact (hLim.eventually_const_lt hStrict).mono fun _ hz => hz.le
    have hMiss : Tendsto (fun j => ν.real (S \ S' j)) atTop (𝓝 0) := by
      have ht := clipRegion_missed_energy_tendsto ν atTop hS S' hS' (integrable_const (1:ℝ))
        (Eventually.of_forall fun _ => zero_le_one) hRetain
      simpa only [setIntegral_const,smul_eq_mul,mul_one] using ht
    have hLe (j : ℕ) : ν.real S ≤ C*N j+e*(1+N j)+ν.real (S \ S' j) := by
      have hMiss' := clipRegion_energy_le_of_missed ν hS (hS' j) (integrable_const (1:ℝ))
        (Eventually.of_forall fun _ => zero_le_one)
      have hMeasure : ν.real (S' j) ≤ C*N j+e*(1+N j) := by
        have hh := (hClip (W j) (hW j)).trans (add_le_add (mul_le_mul_of_nonneg_left (hNorm j) hC)
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hNorm j)) he))
        have heq := responseGradientLaw_clipRegion hn h hs ha (hW j).continuous.measurable
        change ν (S' j) = ENNReal.ofReal (clipRegionBudget n ρ A s a (W j)) at heq
        rw [measureReal_def,heq,ENNReal.toReal_ofReal (by
          unfold clipRegionBudget
          exact add_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae
            (h.2.2.1.2.2.2.1.mono (fun _ hx => hx.2.2.1 _))))
            (mul_nonneg hs (integral_nonneg (fun _ => sq_nonneg _))))]
        exact hh
      have hMiss'' : ν.real S ≤ ν.real (S' j)+ν.real (S \ S' j) := by
        simpa only [setIntegral_const,smul_eq_mul,mul_one] using hMiss'
      exact hMiss''.trans (add_le_add hMeasure le_rfl)
    have hN : Tendsto N atTop (𝓝 (Real.sqrt ((∑ i ∈ I, (graphClipNorm p h s (u i))^2)+ε^2))) :=
      (hFinite.add_const (ε^2)).sqrt
    have hl := ((hN.const_mul C).add ((hN.const_add 1).const_mul e)).add hMiss
    exact ge_of_tendsto (by simpa only [add_zero] using hl) (Eventually.of_forall hLe)
  let δ (j : ℕ) := 1/((j:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hNS : Tendsto (fun j => Real.sqrt ((∑ i ∈ I, (graphClipNorm p h s (u i))^2)+(δ j)^2))
      atTop (𝓝 G) := by simpa only [G,zero_pow (by decide : 2 ≠ (0:ℕ)),add_zero] using
        (((hδ.pow 2).const_add (∑ i ∈ I, (graphClipNorm p h s (u i))^2))).sqrt
  have hFinal := ge_of_tendsto ((hNS.const_mul C).add ((hNS.const_add 1).const_mul e))
    (Eventually.of_forall (fun j => hFix (ε := δ j) (by unfold δ; positivity)))
  exact (ENNReal.ofReal_toReal (measure_ne_top ν S)).symm.le.trans (ENNReal.ofReal_le_ofReal hFinal)

end YauGap.Endpoint
