module

public import Gap.Endpoint.ActualExteriorMarkerBracket
public import Gap.Endpoint.FixedResolvedExteriorControl

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery Mixed InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The (P:22) bracket for time-dependent second markers and fixed
signed or tail resolvents. Both right-hand brackets are paid by the
original first-jet input energies. The two resolvent sizes stay fixed
through the input limit. -/
theorem exterior_resolved_list {ι : Type*}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    (I : Finset ι) (m : ι → ℝ≥0∞) {s δ ε T B L : ℝ}
    (hs : 0 < s) (hδ : 0 < δ) (hε : 0 < ε) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (G : ι → Lp ℝ 2 (weighted ρ)) (g : ι → Amb n → ℝ) (dg : ι → Amb n → Amb n)
    (hG : ∀ i ∈ I, G i =ᵐ[weighted ρ] g i)
    (hg : ∀ i ∈ I, VolumeHOne (g i) (dg i))
    (hdg : ∀ i ∈ I, Measurable (dg i))
    (hgB : ∀ i ∈ I, ∀ᵐ x ∂round n, |g i x| ≤ B)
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
    let J i := (weightedGraphShift hn p pair.1.continuous (mul_pos hε hs)).symm (G i)
    let E i t := s*(∫ x,‖dw i t x‖^2 ∂round n)+
      ∫ x,weakStressEnergyDensity A (dw i t) x ∂weighted ρ
    let E₀ i := s*(∫ x,‖dg i x‖^2 ∂round n)+
      ∫ x,weakStressEnergyDensity A (dg i) x ∂weighted ρ
    let C₁ := B^2*(2*δ⁻¹+4+16*δ⁻¹^2)+4*(2*B/ε)^2
    let C₂ := 2*L*(4+2*ε⁻¹+16*ε⁻¹^2+4*δ⁻¹^2)
    (∑ i ∈ I,m i*∫⁻ t,ENNReal.ofReal
      (s*(∫ x,‖wedgeComponents (roundH2Gradient (U i t) x) (roundH2Gradient (J i) x)‖^2 ∂round n))
        ∂logTime T) ≤
      ENNReal.ofReal C₁*(∑ i ∈ I,m i*∫⁻ t,ENNReal.ofReal (E i t) ∂logTime T)+
      ENNReal.ofReal C₂*(∑ i ∈ I,m i*ENNReal.ofReal (E₀ i)) := by
  let μ := round n
  let τ := weighted ρ
  let J i := (weightedGraphShift hn p pair.1.continuous (mul_pos hε hs)).symm (G i)
  let XJ i x := ε⁻¹*(g i x-roundH2Value (J i) x)
  let dXJ i x := ε⁻¹ • (dg i x-roundH2Gradient (J i) x)
  let E₀ i := s*(∫ x,‖dg i x‖^2 ∂μ)+∫ x,weakStressEnergyDensity A (dg i) x ∂τ
  let D i := exteriorFixedIntrinsicDensity A δ (J i) (dXJ i)
  let V i := exteriorVolumeDensity pair s (J i)
  let K₁ := 2+2*ε⁻¹
  let K₂ := 2+16*ε⁻¹^2+4*δ⁻¹^2
  let K := K₁+K₂
  let O := (2:ℝ≥0∞)*ENNReal.ofReal L
  have hM : 0 ≤ 2*B/ε := by positivity
  have hK₁ : 0 ≤ K₁ := by unfold K₁; positivity
  have hK₂ : 0 ≤ K₂ := by unfold K₂; positivity
  have hBud (i : ι) (hi : i ∈ I) :=
    fixed_resolved_exterior_control hn p pair hs hε hB (G i) (hG i hi) (hg i hi) (hgB i hi)
  have hdJ (i : ι) (hi : i ∈ I) : Measurable (dXJ i) := by
    change Measurable (fun x => (ε⁻¹ : ℝ) • (dg i x-roundH2Gradient (J i) x))
    exact ((hdg i hi).sub (Lp.stronglyMeasurable (roundH2Gradient (J i))).measurable).const_smul (ε⁻¹ : ℝ)
  have h := actual_exterior_marker_bracket hn p pair I m hs hδ hB hM hL J XJ dXJ
    (fun i hi => (hBud i hi).2.1.mono fun _ hx => hx.1) (fun i hi => (hBud i hi).1) hdJ
    (fun i hi => (hBud i hi).2.1.mono fun _ hx => hx.2) (fun i hi => (hBud i hi).2.2.1)
    w F W dw hw hF hwB hFB hW hwRep hFRep hJet hOverlap
  have hV (i : ι) (hi : i ∈ I) : (∫⁻ x,ENNReal.ofReal (V i x) ∂μ) ≤
      ENNReal.ofReal K₁*ENNReal.ofReal (E₀ i) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (exteriorVolumeDensity_integrable pair s (J i))
      (Eventually.of_forall fun x => exteriorVolumeDensity_nonneg pair hs.le (J i) x),
      ← ENNReal.ofReal_mul hK₁]
    exact ENNReal.ofReal_le_ofReal (hBud i hi).2.2.2.1
  have hD (i : ι) (hi : i ∈ I) : (∫⁻ x,ENNReal.ofReal (D i x) ∂τ) ≤
      ENNReal.ofReal K₂*ENNReal.ofReal (E₀ i) := by
    let Z := roundH2Gradient (J i)
    have hE {d : Amb n → Amb n} (hd : MemLp d 2 μ) :
        Integrable (weakStressEnergyDensity A d) τ :=
      weak_stress_energy_integrable pair (hd.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le)
    have hI₁ := hE ((hBud i hi).1.2.1)
    have hI₂ := hE (Lp.memLp Z)
    have hID : Integrable (D i) τ := (hI₁.const_mul _).add (hI₂.const_mul _)
    have hD₀ : ∀ᵐ x ∂τ, 0 ≤ D i x := pair.2.2.1.2.2.2.1.mono fun x hx => add_nonneg
      (mul_nonneg (by norm_num) (hx.2.2.1 _)) (mul_nonneg (by positivity) (hx.2.2.1 _))
    rw [← ofReal_integral_eq_lintegral_ofReal hID hD₀,← ENNReal.ofReal_mul hK₂]
    apply ENNReal.ofReal_le_ofReal
    change (∫ x,4*weakStressEnergyDensity A (dXJ i) x+
        (2+4*δ⁻¹^2)*weakStressEnergyDensity A Z x ∂τ) ≤ K₂*E₀ i
    rw [integral_add (hI₁.const_mul _) (hI₂.const_mul _),integral_const_mul,integral_const_mul]
    have h₁ := (hBud i hi).2.2.2.2.1
    have h₂ := (hBud i hi).2.2.2.2.2
    have hEt : 0 ≤ ∫ x,weakStressEnergyDensity A (dg i) x ∂τ :=
      integral_nonneg_of_ae (pair.2.2.1.2.2.2.1.mono fun _ hx => hx.2.2.1 _)
    have hEv : 0 ≤ s*(∫ x,‖dg i x‖^2 ∂μ) :=
      mul_nonneg hs.le (integral_nonneg fun _ => sq_nonneg _)
    calc
      _ ≤ 4*(4*ε⁻¹^2*(∫ x,weakStressEnergyDensity A (dg i) x ∂τ))+
        (2+4*δ⁻¹^2)*(∫ x,weakStressEnergyDensity A (dg i) x ∂τ) :=
          add_le_add (mul_le_mul_of_nonneg_left h₂ (by norm_num))
            (mul_le_mul_of_nonneg_left h₁ (by positivity))
      _ = K₂*(∫ x,weakStressEnergyDensity A (dg i) x ∂τ) := by unfold K₂; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hEv) hK₂
  have hV' := Finset.sum_le_sum fun i hi => mul_le_mul' (a := m i) (b := m i) le_rfl (hV i hi)
  have hD' := Finset.sum_le_sum fun i hi => mul_le_mul' (a := m i) (b := m i) le_rfl (hD i hi)
  have hMul (q : ℝ≥0∞) : (∑ i ∈ I,m i*(q*ENNReal.ofReal (E₀ i))) =
      q*(∑ i ∈ I,m i*ENNReal.ofReal (E₀ i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ac_rfl
  rw [hMul] at hV' hD'
  have hFin (Z : ℝ≥0∞) :
      Z+O*(ENNReal.ofReal K₁*(∑ i ∈ I,m i*ENNReal.ofReal (E₀ i)))+
        O*(ENNReal.ofReal K₂*(∑ i ∈ I,m i*ENNReal.ofReal (E₀ i))) =
      Z+ENNReal.ofReal (2*L*(4+2*ε⁻¹+16*ε⁻¹^2+4*δ⁻¹^2))*(∑ i ∈ I,m i*ENNReal.ofReal (E₀ i)) := by
    rw [add_assoc,← mul_add,← add_mul,← ENNReal.ofReal_add hK₁ hK₂,← mul_assoc]
    unfold O
    rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*L)]
    congr 3
    unfold K₁ K₂
    ring
  exact (h.trans (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl hV'))
    (mul_le_mul' le_rfl hD'))).trans_eq (hFin _)

end YauGap.Endpoint
