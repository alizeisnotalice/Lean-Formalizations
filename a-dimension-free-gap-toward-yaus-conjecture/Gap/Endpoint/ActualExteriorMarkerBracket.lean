module

public import Gap.Endpoint.ExteriorLogAssembly
public import Gap.Endpoint.ResolvedExteriorLocalBudget

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery Mixed InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The intrinsic spatial density of the fixed side of (P:22). -/
def exteriorFixedIntrinsicDensity (A : Amb n → End n) (δ : ℝ)
    (J : RoundDomain n) (dX : Amb n → Amb n) (x : Amb n) : ℝ :=
  4*weakStressEnergyDensity A dX x+
    (2+4*δ⁻¹^2)*weakStressEnergyDensity A (roundH2Gradient J) x

set_option maxHeartbeats 1450000 in
/-- Actual logarithmic P22 bracket for one finite list of fixed graph
responses and second markers. The two different measures and the
squared dyadic amplitude weights are retained. The estimate uses the
actual original marker overlap and nothing from the frequency limit. -/
theorem actual_exterior_marker_bracket {ι : Type*}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    (I : Finset ι) (m : ι → ℝ≥0∞) {s δ T B M L : ℝ}
    (hs : 0 < s) (hδ : 0 < δ) (hB : 0 ≤ B) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (J : ι → RoundDomain n) (XJ : ι → Amb n → ℝ) (dXJ : ι → Amb n → Amb n)
    (hJ : ∀ i ∈ I, ∀ᵐ x ∂round n, |roundH2Value (J i) x| ≤ B)
    (hX : ∀ i ∈ I, VolumeHOne (XJ i) (dXJ i))
    (hdX : ∀ i ∈ I, Measurable (dXJ i))
    (hXB : ∀ i ∈ I, ∀ᵐ x ∂round n, |XJ i x| ≤ M)
    (hCharge : ∀ i ∈ I, ∀ᵐ x ∂round n, s*roundH2D n (J i) x=ρ x*XJ i x)
    (w F : ι → ℝ × Amb n → ℝ) (W : ι → ℝ → Lp ℝ 2 (weighted ρ))
    (dw : ι → ℝ → Amb n → Amb n)
    (hw : ∀ i ∈ I, Measurable (w i)) (hF : ∀ i ∈ I, Measurable (F i))
    (hwB : ∀ i ∈ I, ∀ y, w i y ∈ Icc 0 1) (hFB : ∀ i ∈ I, ∀ y, F i y ∈ Icc 0 1)
    (hW : ∀ i ∈ I, AEStronglyMeasurable (W i) (logTime T))
    (hwRep : ∀ i ∈ I, ∀ᵐ t ∂logTime T, W i t =ᵐ[weighted ρ] fun x => w i (t,x))
    (hFRep : ∀ i ∈ I, ∀ᵐ t ∂logTime T,
      obstacleValueResolvent hn p pair hs hδ (W i t) =ᵐ[weighted ρ] fun x => F i (t,x))
    (hJet : ∀ i ∈ I, ∀ᵐ t ∂logTime T, VolumeHOne (fun x => w i (t,x)) (dw i t))
    (hOverlap : ∀ᵐ x ∂weighted ρ,
      (∑ i ∈ I,∫⁻ t,ENNReal.ofReal (w i (t,x)) ∂logTime T) ≤ ENNReal.ofReal L) :
    let U i t := (weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm (W i t)
    let E i t := s*(∫ x,‖dw i t x‖^2 ∂round n)+
      ∫ x,weakStressEnergyDensity A (dw i t) x ∂weighted ρ
    let C := B^2*(2*δ⁻¹+4+16*δ⁻¹^2)+4*M^2
    let O := (2:ℝ≥0∞)*ENNReal.ofReal L
    (∑ i ∈ I,m i*∫⁻ t,ENNReal.ofReal
      (s*(∫ x,‖wedgeComponents (roundH2Gradient (U i t) x) (roundH2Gradient (J i) x)‖^2 ∂round n))
        ∂logTime T) ≤
      ENNReal.ofReal C*(∑ i ∈ I,m i*∫⁻ t,ENNReal.ofReal (E i t) ∂logTime T)+
      O*(∑ i ∈ I,m i*∫⁻ x,ENNReal.ofReal (exteriorVolumeDensity pair s (J i) x) ∂round n)+
      O*(∑ i ∈ I,m i*∫⁻ x,ENNReal.ofReal (exteriorFixedIntrinsicDensity A δ (J i) (dXJ i) x) ∂weighted ρ) := by
  let μ := round n
  let τ := weighted ρ
  let ν := logTime T
  let U i t := (weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm (W i t)
  let E i t := s*(∫ x,‖dw i t x‖^2 ∂μ)+∫ x,weakStressEnergyDensity A (dw i t) x ∂τ
  let C := B^2*(2*δ⁻¹+4+16*δ⁻¹^2)+4*M^2
  let O := (2:ℝ≥0∞)*ENNReal.ofReal L
  let k i (y : ℝ × Amb n) := w i y+F i y
  let K i y := ENNReal.ofReal (k i y)
  let Dω i x := exteriorVolumeDensity pair s (J i) x
  let Dτ i x := exteriorFixedIntrinsicDensity A δ (J i) (dXJ i) x
  let : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  have hK (i : ι) (hi : i ∈ I) : Measurable (K i) := ((hw i hi).add (hF i hi)).ennreal_ofReal
  have hOτ : ∀ᵐ x ∂τ,(∑ i ∈ I,∫⁻ t,K i (t,x) ∂ν) ≤ O :=
    actual_logTime_resolvent_overlap hn p pair hs hδ hL I w F W hw hF hwB hFB hW hwRep hFRep hOverlap
  have hOω : ∀ᵐ x ∂μ,(∑ i ∈ I,∫⁻ t,K i (t,x) ∂ν) ≤ O :=
    (Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le hOτ
  have hK₀ (i : ι) (hi : i ∈ I) (y : ℝ × Amb n) : 0 ≤ k i y :=
    add_nonneg (hwB i hi y).1 (hFB i hi y).1
  have hKb (i : ι) (hi : i ∈ I) (t : ℝ) : ∀ x, ‖k i (t,x)‖ ≤ 2 := by
    intro x
    rw [Real.norm_of_nonneg (hK₀ i hi (t,x))]
    change w i (t,x)+F i (t,x) ≤ (2:ℝ)
    linarith only [(hwB i hi (t,x)).2,(hFB i hi (t,x)).2]
  have hkm (i : ι) (hi : i ∈ I) (t : ℝ) : Measurable (fun x => k i (t,x)) :=
    ((hw i hi).add (hF i hi)).comp (measurable_const.prodMk measurable_id)
  have hU (i : ι) (hi : i ∈ I) : ∀ᵐ t ∂ν, roundH2Value (U i t) =ᵐ[μ] fun x => F i (t,x) := by
    filter_upwards [hFRep i hi] with t ht
    have hV : weightedH2Value p (U i t) =ᵐ[τ] fun x => F i (t,x) := by
      have hEq : obstacleValueResolvent hn p pair hs hδ (W i t) = weightedH2Value p (U i t) :=
        obstacleValueResolvent_eq_physical hn p pair hs hδ (W i t)
      rw [← hEq]
      exact ht
    exact (Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le
      ((p.volumeToWeighted_ae (roundH2Value (U i t))).symm.trans hV)
  have hDOω (i : ι) (_ : i ∈ I) : Measurable (Dω i) := by
    unfold Dω exteriorVolumeDensity
    exact ((((Lp.stronglyMeasurable _).measurable.norm.pow_const (2:ℕ)).add
      ((Lp.stronglyMeasurable _).measurable.norm.pow_const (2:ℕ))).const_mul _).add
        (((Lp.stronglyMeasurable _).measurable.norm.pow_const (2:ℕ)).const_mul _)
  have hDOτ (i : ι) (hi : i ∈ I) : Measurable (Dτ i) := by
    unfold Dτ exteriorFixedIntrinsicDensity weakStressEnergyDensity
    have hApp : Measurable (fun z : End n × Amb n => z.1 z.2) :=
      (continuous_fst.clm_apply continuous_snd).measurable
    have hEnergy (d : Amb n → Amb n) (hd : Measurable d) :
        Measurable (fun x => ⟪A x (d x),d x⟫_ℝ) :=
      (hApp.comp (pair.2.1.continuous.measurable.prodMk hd)).inner hd
    exact ((hEnergy _ (hdX i hi)).const_mul _).add
      ((hEnergy _ (Lp.stronglyMeasurable _).measurable).const_mul _)
  have hD0 (i : ι) : ∀ᵐ x ∂τ, 0 ≤ Dτ i x :=
    pair.2.2.1.2.2.2.1.mono fun x hx => add_nonneg
      (mul_nonneg (by norm_num) (hx.2.2.1 _)) (mul_nonneg (by positivity) (hx.2.2.1 _))
  have hDτi (i : ι) (hi : i ∈ I) : Integrable (Dτ i) τ :=
    ((weak_stress_energy_integrable pair ((hX i hi).2.1.of_measure_le_smul
      ENNReal.ofReal_ne_top p.weighted_le)).const_mul 4).add
    ((weak_stress_energy_integrable pair ((Lp.memLp (roundH2Gradient (J i))).of_measure_le_smul
      ENNReal.ofReal_ne_top p.weighted_le)).const_mul (2+4*δ⁻¹^2))
  let Cost i t := ENNReal.ofReal (s*(∫ x,‖wedgeComponents
    (roundH2Gradient (U i t) x) (roundH2Gradient (J i) x)‖^2 ∂μ))
  have hPt (i : ι) (hi : i ∈ I) : ∀ᵐ t ∂ν, Cost i t ≤
      ENNReal.ofReal C*ENNReal.ofReal (E i t)+(∫⁻ x,K i (t,x)*ENNReal.ofReal (Dω i x) ∂μ)+
      ∫⁻ x,K i (t,x)*ENNReal.ofReal (Dτ i x) ∂τ := by
    filter_upwards [hwRep i hi,hU i hi,hJet i hi] with t hWt hFt hJt
    have hBase := resolved_exterior_local_budget hn p pair hs hδ (W i t) hWt hJt
      (Eventually.of_forall (fun x => hwB i hi (t,x))) (J i) hB hM (hJ i hi)
      (hX i hi) (hXB i hi) (hCharge i hi)
    let U₀ := roundH2Value (U i t)
    have hEqω : (∫ x,(U₀ x+w i (t,x))*Dω i x ∂μ) = ∫ x,k i (t,x)*Dω i x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hFt] with x hx
      unfold k
      rw [hx,add_comm]
    have hEqτ : (∫ x,(U₀ x+w i (t,x))*Dτ i x ∂τ) = ∫ x,k i (t,x)*Dτ i x ∂τ := by
      apply integral_congr_ae
      filter_upwards [(Measure.absolutelyContinuous_of_le_smul p.weighted_le).ae_le hFt] with x hx
      unfold k
      rw [hx,add_comm]
    change s*(∫ x,‖wedgeComponents (roundH2Gradient (U i t) x) (roundH2Gradient (J i) x)‖^2 ∂μ) ≤
      C*E i t+(∫ x,(U₀ x+w i (t,x))*Dω i x ∂μ)+∫ x,(U₀ x+w i (t,x))*Dτ i x ∂τ at hBase
    rw [hEqω,hEqτ] at hBase
    have hC : 0 ≤ C := by unfold C; positivity
    have hE₀ : 0 ≤ E i t :=
      add_nonneg (mul_nonneg hs.le (integral_nonneg fun _ => sq_nonneg _))
        (integral_nonneg_of_ae (pair.2.2.1.2.2.2.1.mono fun _ hx => hx.2.2.1 _))
    have hv₀ : ∀ᵐ x ∂μ, 0 ≤ Dω i x :=
      Eventually.of_forall fun x => exteriorVolumeDensity_nonneg pair hs.le (J i) x
    have hωi := (exteriorVolumeDensity_integrable pair s (J i)).bdd_mul
      (hkm i hi t).aestronglyMeasurable (Eventually.of_forall (hKb i hi t))
    have hτi := (hDτi i hi).bdd_mul (hkm i hi t).aestronglyMeasurable
      (Eventually.of_forall (hKb i hi t))
    have hωp : ∀ᵐ x ∂μ, 0 ≤ k i (t,x)*Dω i x :=
      hv₀.mono fun x hx => mul_nonneg (hK₀ i hi _) hx
    have hτp : ∀ᵐ x ∂τ, 0 ≤ k i (t,x)*Dτ i x :=
      (hD0 i).mono fun x hx => mul_nonneg (hK₀ i hi _) hx
    have h := ENNReal.ofReal_le_ofReal hBase
    rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg hC hE₀) (integral_nonneg_of_ae hωp))
      (integral_nonneg_of_ae hτp),
      ENNReal.ofReal_add (mul_nonneg hC hE₀) (integral_nonneg_of_ae hωp),
      ENNReal.ofReal_mul hC,ofReal_integral_eq_lintegral_ofReal hωi hωp,
      ofReal_integral_eq_lintegral_ofReal hτi hτp] at h
    simp only [ENNReal.ofReal_mul (hK₀ i hi _)] at h
    exact h
  exact exterior_logTime_assembly μ τ I m ENNReal.ofReal_ne_top K
    (fun i x => ENNReal.ofReal (Dω i x)) (fun i x => ENNReal.ofReal (Dτ i x)) hK
    (fun i hi => (hDOω i hi).ennreal_ofReal) (fun i hi => (hDOτ i hi).ennreal_ofReal)
    hOω hOτ Cost (fun i t => ENNReal.ofReal (E i t)) hPt

end YauGap.Endpoint
