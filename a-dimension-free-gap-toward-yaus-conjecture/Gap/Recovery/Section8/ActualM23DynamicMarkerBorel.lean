module
public import Gap.Recovery.WeakRecoveryRepresentative
public import Gap.Recovery.ActualM22TargetExact
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s T δ B₀:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
private theorem M23_roundLp_joint_representative {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {D : ℝ → Lp H 2 (round n)} (hD : StronglyMeasurable D) :
    ∃ g : ℝ → Amb n → H, Measurable (Function.uncurry g) ∧ ∀ q,g q =ᵐ[round n] D q := by
  let : SecondCountableTopology (Lp H 2 (round n)) := roundLp_two_secondCountable n H
  let : MeasurableSpace (Lp H 2 (round n)) := borel _
  let : BorelSpace (Lp H 2 (round n)) := ⟨rfl⟩
  obtain ⟨g,hg,he⟩ := lp_two_jointRepresentative hD.measurable
  exact ⟨g,hg.measurable,he⟩

set_option maxHeartbeats 2800000 in
theorem actual_M23_dynamic_marker_borel (hs:0<s)(hδ:0<δ)(hB₀:0≤B₀)
    (Wg:ℝ→Lp ℝ 2 (weighted ρ))(hWg:StronglyMeasurable Wg)
    (G:ℝ→Amb n→ℝ)(dG:ℝ→Amb n→Amb n)
    (hW:∀t∈Ioc 0 T,Wg t=ᵐ[weighted ρ]G t)
    (hG:∀t∈Ioc 0 T,VolumeHOne (G t) (dG t))
    (hGB:∀t∈Ioc 0 T,∀ᵐx∂round n,|G t x|≤B₀):
    ∃ F:ℝ→Amb n→ℝ,∃ Z:ℝ→Amb n→Amb n,
      Measurable (Function.uncurry F)∧Measurable (Function.uncurry Z)∧
      (∀t x,|F t x|≤B₀)∧
      (∀t∈Ioc 0 T,let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm (Wg t)
        (roundH2Value u : Amb n→ℝ)=ᵐ[round n]F t∧(roundH2Gradient u : Amb n→Amb n)=ᵐ[round n]Z t)∧
      (∀t,Charge (fun x=>(F t x)^2)):=by
  let u t:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm (Wg t)
  have hu:StronglyMeasurable u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm.continuous.comp_stronglyMeasurable hWg
  have hF:StronglyMeasurable (fun t=>roundH2Value (u t)):=roundH2Value.continuous.comp_stronglyMeasurable hu
  have hZ:StronglyMeasurable (fun t=>roundH2Gradient (u t)):=roundH2Gradient.continuous.comp_stronglyMeasurable hu
  obtain ⟨F₀,hFm,hFe⟩:=M23_roundLp_joint_representative hF
  obtain ⟨Z,hZm,hZe⟩:=M23_roundLp_joint_representative hZ
  let F t x:=max (-B₀) (min B₀ (F₀ t x))
  have hFm':Measurable (Function.uncurry F):=measurable_const.max (measurable_const.min hFm)
  have hBound(t:ℝ)(x:Amb n):|F t x|≤B₀:=abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hB₀) (min_le_left _ _)⟩
  refine ⟨F,Z,hFm',hZm,hBound,?_,?_⟩
  · intro t ht
    have hB:∀ᵐx∂round n,|roundH2Value (u t) x|≤B₀:=
      ((fixed_resolved_original_energy hn p pair hs hδ hB₀ (Wg t) (hW t ht) (hG t ht) (hGB t ht)).2.1).mono fun _ hx=>hx.1
    refine ⟨?_,(hZe t).symm⟩
    filter_upwards [(hFe t).symm,hB] with x hx hBx
    have hA:=abs_le.mp hBx
    unfold F
    rw [←hx,min_eq_right hA.2,max_eq_right hA.1]
  · intro t
    refine ⟨(Measurable.of_uncurry_left hFm').pow_const 2,⟨B₀^2,?_⟩,fun _ _=>sq_nonneg _⟩
    intro x hx
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hBound t x) 2
end YauGap.Recovery
