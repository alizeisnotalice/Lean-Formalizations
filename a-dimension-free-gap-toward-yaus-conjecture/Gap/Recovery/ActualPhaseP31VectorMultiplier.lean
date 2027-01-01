module
public import Gap.Recovery.ActualPhaseP31WeakMultiplier
public import Gap.Recovery.AnnulusFixedHilbertHeat
public import Gap.Angular.UniformVolumeHOne

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 1800000 in
/-- Dimension-free true vector multiplier for the transported before-time
field, on the original weak marker. Exact Parseval gives the full
physical H¹ derivative cost, not a bound times the bivector dimension. -/
theorem physical_graph_resolvent_vector_multiplier
    (hn : 0<n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    [IsFiniteMeasure (weighted ρ)] {s δ M : ℝ} (hs : 0<s) (hδ : 0<δ)
    (hM : 0≤M) (G : Lp ℝ 2 (weighted ρ))
    (hG : ∀ᵐ x∂weighted ρ,|G x|≤M) {V : Amb n→E} (hV : ContDiff ℝ ∞ V) :
    let F := (weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm G
    (∫ x,(roundH2Value F x)^2*‖V x‖^2∂weighted ρ)+
      δ*s*(∫ x,‖roundH2Gradient F x‖^2*‖V x‖^2∂round n)≤
      (∫ x,(G x)^2*‖V x‖^2∂weighted ρ)+
      4*δ*s*M^2*(∫ x,fixedSpaceGradientEnergy V x∂round n) := by
  let b:=stdOrthonormalBasis ℝ E
  let μ:=round n
  let τ:=weighted ρ
  let F:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm G
  let f:=roundH2Value F
  let d:=roundH2Gradient F
  let v (i:Fin (Module.finrank ℝ E)) x:=⟪b i,V x⟫_ℝ
  have hv i : ContDiff ℝ ∞ (v i) := (innerSL ℝ (b i)).contDiff.comp hV
  have hB i := norm_ae_bounded_round (round_support n) (hv i).continuous.continuousOn
  have hWeak i : VolumeHOne (v i) (gradS (v i)) := by
    apply volumeHOne_of_uniform_jet_approx
    intro δ hδ
    exact ⟨v i,hv i,fun _ _=>by simp [hδ.le]⟩
  have hS (i:Fin (Module.finrank ℝ E)) :
      (∫ x,f x^2*(v i x)^2∂τ)+δ*s*(∫ x,‖d x‖^2*(v i x)^2∂μ)≤
        (∫ x,G x^2*(v i x)^2∂τ)+4*δ*s*M^2*(∫ x,‖gradS (v i) x‖^2∂μ) :=
    physical_graph_resolvent_scalar_multiplier hn p pair hs hδ hM (le_max_right (hB i).choose 0)
      G hG (hWeak i) ((hB i).choose_spec.mono fun x hx=>hx.trans (le_max_left _ _))
  have hFτ := (Lp.memLp f).of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hAC := Measure.absolutelyContinuous_of_le_smul p.weighted_le
  have hsq {u : Amb n→ℝ} (hu : MemLp u 2 τ) (i:Fin (Module.finrank ℝ E)) :
      Integrable (fun x=>u x^2*(v i x)^2) τ := by
    have hB' := hAC.ae_le (hB i).choose_spec
    apply ((memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu).mul_bdd ((hv i).continuous.pow 2).aestronglyMeasurable
      (c:=(hB i).choose^2)
    filter_upwards [hB'] with x hx
    change ‖(v i x)^2‖≤_
    rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hdI i : Integrable (fun x=>‖d x‖^2*(v i x)^2) μ :=
    ((Lp.memLp d).integrable_norm_pow (p:=2) (by norm_num)).mul_bdd
      ((hv i).continuous.pow 2).aestronglyMeasurable ((hB i).choose_spec.mono fun x hx=>by
        rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hvI i : Integrable (fun x=>‖gradS (v i) x‖^2) μ :=
    round_integrable_of_continuous ((contDiff_gradS (hv i)).continuous.norm.pow 2)
  have hSum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hS i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    ←integral_finsetSum _ (fun i _=>hsq hFτ i),←integral_finsetSum _ (fun i _=>hdI i),
    ←integral_finsetSum _ (fun i _=>hsq (Lp.memLp G) i),←integral_finsetSum _ (fun i _=>hvI i)] at hSum
  have hPoint (x : Amb n) : (∑ i,(v i x)^2)=‖V x‖^2 := by
    simpa only [v,Real.norm_eq_abs,sq_abs] using b.sum_sq_norm_inner_right (V x)
  have he (z : Amb n→ℝ) : (∫ x,∑ i,z x*(v i x)^2∂τ)=∫ x,z x*‖V x‖^2∂τ := by
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by change (∑ i,z x*(v i x)^2)=z x*‖V x‖^2;rw [←Finset.mul_sum,hPoint]
  have he' : (∫ x,∑ i,‖d x‖^2*(v i x)^2∂μ)=∫ x,‖d x‖^2*‖V x‖^2∂μ := by
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by change (∑ i,‖d x‖^2*(v i x)^2)=‖d x‖^2*‖V x‖^2;rw [←Finset.mul_sum,hPoint]
  have hE : (∫ x,∑ i,‖gradS (v i) x‖^2∂μ)=∫ x,fixedSpaceGradientEnergy V x∂μ :=
    integral_congr_ae (ae_of_all _ fun x=>fixedSpaceGradientEnergy_coordinates hV x)
  rw [he _,he',he _,hE] at hSum
  exact hSum

end YauGap.Recovery
