module

public import Gap.Endpoint.LpFamilyRepresentative
public import Gap.Selection.RankThreeUnscale
public import Gap.Endpoint.WeakPhysicalSecondMarker

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry
open scoped NNReal ENNReal Topology ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The original positive time-dependent weak second marker has genuine
jointly Borel round jets. All representatives match one transformed
weighted L² input, at every individual time. The original P:18
overlap is preserved, including null values outside the time interval. -/
theorem exists_logTime_second_marker_jets {ι : Type*} (hn : 0 < n)
    (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s δ T C : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hC : 0 ≤ C)
    (I : Finset ι) (w : ι → ℝ × Amb n → ℝ)
    (hw : ∀ i ∈ I, Measurable (w i)) (hwB : ∀ i ∈ I, ∀ z, w i z ∈ Icc 0 1)
    (hOverlap : ∀ᵐ x ∂weighted ρ,
      (∑ i ∈ I,∫⁻ t,ENNReal.ofReal (w i (t,x)) ∂logTime T) ≤ ENNReal.ofReal C) :
    ∃ F : ι → ℝ × Amb n → ℝ, ∃ G : ι → ℝ × Amb n → Amb n,
      ∃ H : ι → ℝ × Amb n → End n, ∃ L : ι → ℝ × Amb n → ℝ,
      ∃ W : ι → ℝ → Lp ℝ 2 (weighted ρ),
        (∀ i ∈ I, Measurable (F i) ∧ Measurable (G i) ∧ Measurable (H i) ∧ Measurable (L i) ∧
          (∀ z, F i z ∈ Icc 0 1) ∧ StronglyMeasurable (W i) ∧
          (∀ t, ⇑(W i t) =ᵐ[weighted ρ] fun x => w i (t,x)) ∧
          ∀ t, let V := (weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm (W i t)
            (roundH2Value V =ᵐ[round n] fun x => F i (t,x)) ∧
            (roundH2Gradient V =ᵐ[round n] fun x => G i (t,x)) ∧
            (roundH2Hess V =ᵐ[round n] fun x => H i (t,x)) ∧
            (roundH2D n V =ᵐ[round n] fun x => L i (t,x))) ∧
        (∀ᵐ x ∂weighted ρ,
          (∑ i ∈ I,∫⁻ t,ENNReal.ofReal (w i (t,x)+F i (t,x)) ∂logTime T) ≤ 2*ENNReal.ofReal C) := by
  classical
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  obtain ⟨F,W,hFW,hFO⟩ := exists_logTime_second_marker hn p pair hs hδ hC I w hw hwB hOverlap
  let V i t := (weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm (W i t)
  let _ : SecondCountableTopology (Lp ℝ 2 (round n)) := roundLp_two_secondCountable n ℝ
  let _ : SecondCountableTopology (Lp ℝ 2 (weighted ρ)) := p.volumeToWeighted.symm.toHomeomorph.secondCountableTopology
  have hW (i : ι) (hi : i ∈ I) : StronglyMeasurable (W i) :=
    stronglyMeasurable_L2_slices (weighted ρ) (w i) (hw i hi) (W i) (hFW i hi).2.2.1
  have hV (i : ι) (hi : i ∈ I) : StronglyMeasurable (V i) :=
    (weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm.continuous.comp_stronglyMeasurable (hW i hi)
  let _ : SecondCountableTopology (Lp (Amb n) 2 (round n)) := roundLp_two_secondCountable n (Amb n)
  let _ : SecondCountableTopology (Lp (End n) 2 (round n)) := roundLp_two_secondCountable n (End n)
  let _ : SecondCountableTopology (Lp ℝ 2 (round n)) := roundLp_two_secondCountable n ℝ
  have hG (i : ι) (hi : i ∈ I) :=
    measurable_L2_family_representative (round n) (fun t => roundH2Gradient (V i t))
      (roundH2Gradient.continuous.comp_stronglyMeasurable (hV i hi))
  have hH (i : ι) (hi : i ∈ I) :=
    measurable_L2_family_representative (round n) (fun t => roundH2Hess (V i t))
      (roundH2Hess.continuous.comp_stronglyMeasurable (hV i hi))
  have hL (i : ι) (hi : i ∈ I) :=
    measurable_L2_family_representative (round n) (fun t => roundH2D n (V i t))
      ((roundH2D n).continuous.comp_stronglyMeasurable (hV i hi))
  choose G₀ hGm hGe using hG
  choose H₀ hHm hHe using hH
  choose L₀ hLm hLe using hL
  let G i := if hi : i ∈ I then G₀ i hi else fun _ => 0
  let H i := if hi : i ∈ I then H₀ i hi else fun _ => 0
  let L i := if hi : i ∈ I then L₀ i hi else fun _ => 0
  refine ⟨F,G,H,L,W,?_,hFO⟩
  intro i hi
  obtain ⟨hFm,hFb,hWi,hFe⟩ := hFW i hi
  have hFg (t : ℝ) : roundH2Value (V i t) =ᵐ[round n] fun x => F i (t,x) := by
    have hF' := hFe t
    rw [obstacleValueResolvent_eq_physical hn p pair hs hδ] at hF'
    have hF'' : weightedH2Value p (V i t) =ᵐ[weighted ρ] fun x => F i (t,x) := hF'
    exact (Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le
      ((p.volumeToWeighted_ae (roundH2Value (V i t))).symm.trans hF'')
  refine ⟨hFm,?_,?_,?_,hFb,hW i hi,hWi,fun t => ⟨hFg t,?_,?_,?_⟩⟩
  · simpa only [G,dite_eq_left hi] using hGm i hi
  · simpa only [H,dite_eq_left hi] using hHm i hi
  · simpa only [L,dite_eq_left hi] using hLm i hi
  · simpa only [G,dite_eq_left hi] using hGe i hi t
  · simpa only [H,dite_eq_left hi] using hHe i hi t
  · simpa only [L,dite_eq_left hi] using hLe i hi t

end YauGap.Endpoint
