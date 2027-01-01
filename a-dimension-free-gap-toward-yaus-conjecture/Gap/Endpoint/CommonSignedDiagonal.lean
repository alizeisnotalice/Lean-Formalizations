module

public import Gap.Endpoint.ActualBandDiagonal
public import Gap.Endpoint.CommonSelectedRetention
public import Gap.Endpoint.CommonPhysicalM18

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry
open scoped NNReal ENNReal Topology ContDiff

private theorem selected_base_marker_mono_cutoff {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s ε θ K K' : ℝ}
    {hs : 0 < s} {hε : 0 < ε} {a : Amb n → ℝ} {ha : ContDiff ℝ ∞ a}
    {j : ℕ} {hj : 0 < j} {R : Finset ℕ} {M : Lp ℝ 2 (weighted ρ)} (hK : K ≤ K')
    (h : HasBaseMarker hn p pair hs hε θ K R ha M hj) :
    HasBaseMarker hn p pair hs hε θ K' R ha M hj := by
  let _ := pair.2.2.1.1
  obtain ⟨up,un,hY,hEq,hMass⟩ := h
  let F i := positiveObstacleMarker hn p pair hs hε θ (up i)
  let Y (k : ℝ) (i : ℕ) := {x | a x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i) ∧
    1/2 ≤ F i x ∧ 1/2 ≤ weightedH2Value p (up i) x ∧ M x ≤ k*amplitudeLevel i}
  refine ⟨up,un,?_,hEq,?_⟩
  · intro i _
    change MeasurableSet (Y K' i)
    exact (ha.continuous.measurable measurableSet_Ico).inter <|
      (measurableSet_le measurable_const (Lp.stronglyMeasurable (F i)).measurable).inter <|
      (measurableSet_le measurable_const (Lp.stronglyMeasurable (weightedH2Value p (up i))).measurable).inter
        (measurableSet_le (Lp.stronglyMeasurable M).measurable measurable_const)
  · refine hMass.trans (Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl (measure_mono ?_))
    have hsub : Y K i ⊆ Y K' i := fun x hx =>
      ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.trans (mul_le_mul_of_nonneg_right hK (amplitudeLevel_pos i).le)⟩
    exact hsub

/-- The fixed-order base marker assertion for a single input. The fields
are the three same centered whole-law responses of that input. -/
def HasCommonBaseRow (I : ℕ → Input) {B : ℝ} (r : CommonTestResponses I B)
    (p : ∀ k, RoundDensityBounds (I k).ρ) (L : NNReal) {j : ℕ} (hj : 0 < j) (K₀ : ℝ) (k : ℕ) : Prop :=
  let P := coefficientOrderParameters L j
  let h := (I k).pair
  let hn : 0 < (I k).dim := by have := (I k).dim_ge; omega
  let sa := (r.smooth k).2.1
  let a := smoothRoundH2 (round (I k).dim) (round_support (I k).dim) (r.a k) sa
  let b := smoothRoundH2 (round (I k).dim) (round_support (I k).dim) (r.b k) (r.smooth k).2.2.1
  let c := smoothRoundH2 (round (I k).dim) (round_support (I k).dim) (r.c₂ k) (r.smooth k).2.2.2
  let M := weightedH2Value (p k) (actualAmplitudeMajorant hn (p k) h (r.scale_pos k) a b c)
  ∀ R : Finset ℕ,
    ((1/16 : ℝ≥0∞) ≤ ∑ i ∈ R, ENNReal.ofReal (amplitudeLevel i)^2*
      (weighted (I k).ρ) {x | r.a k x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i)}) →
    HasBaseMarker hn (p k) h (r.scale_pos k) P.ε_pos P.θ K₀ R sa M hj

/-- Entire finite-order readiness on each of the two possible globally
signed response triples. This allows selection of the sign from retained
band mass after choosing a late input. -/
def HasCommonSignedReady (I : ℕ → Input) {B : ℝ} (r : CommonTestResponses I B)
    (p : ∀ k, RoundDensityBounds (I k).ρ) (L : NNReal) {j₀ : ℕ} (hj₀ : 0 < j₀)
    (K₀ : ℝ) (Nmin : ℕ → ℕ) (J k : ℕ) : Prop :=
  ∀ sign : ℝ, ∀ hsign : sign^2=1,
    let r' := signedCommonResponses r (fun _ => sign) (fun _ => hsign)
    (graphClipNorm (p k) (I k).pair (r'.s k)
      (smoothGraphMap (I k).dim ⟨r'.a k,(r'.smooth k).2.1⟩))^2 ≤ 4 ∧
    HasCommonBaseRow I r' p L hj₀ K₀ k ∧
    ∀ j ∈ Finset.Icc 1 J, HasCoefficientOrder I r' p Nmin L j k

/-- One majorant cutoff and a fixed base order work for both signs and
all finite truncations. No cutoffs involve the phase or the later
frequencies. -/
theorem selected_common_orders_ready (I : ℕ → Input) {B : ℝ} (r : CommonTestResponses I B)
    (p : ∀ k, RoundDensityBounds (I k).ρ) {L : NNReal} (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {j₀ : ℕ} (hj : 12287 ≤ j₀) (hJ : baseMaskErrorConstant L / j₀ < 1/98304) :
    let hj₀ : 0 < j₀ := by omega
    ∃ K₀ > 0, ∀ (Nmin : ℕ → ℕ) (J : ℕ), ∀ᶠ k in atTop,
      HasCommonSignedReady I r p L hj₀ K₀ Nmin J k := by
  intro hj₀
  let rPos := signedCommonResponses r (fun _ => 1) (fun _ => by norm_num)
  let rNeg := signedCommonResponses r (fun _ => -1) (fun _ => by norm_num)
  obtain ⟨KPos,hKPos,hBasePos⟩ := selected_base_marker_for_common_order I rPos p hL hj hJ
  obtain ⟨KNeg,hKNeg,hBaseNeg⟩ := selected_base_marker_for_common_order I rNeg p hL hj hJ
  let K := max KPos KNeg
  refine ⟨K,hKPos.trans_le (le_max_left _ _),?_⟩
  intro Nmin J
  have hbPos : ∀ᶠ k in atTop, HasCommonBaseRow I rPos p L hj₀ K k :=
    hBasePos.mono fun k hk R hR => selected_base_marker_mono_cutoff (le_max_left _ _) (hk R hR)
  have hbNeg : ∀ᶠ k in atTop, HasCommonBaseRow I rNeg p L hj₀ K k :=
    hBaseNeg.mono fun k hk R hR => selected_base_marker_mono_cutoff (le_max_right _ _) (hk R hR)
  filter_upwards [hbPos,hbNeg,selected_mask_input_form_eventually I rPos p,selected_mask_input_form_eventually I rNeg p,
    selected_coefficient_orders_eventually I rPos p Nmin hL J,selected_coefficient_orders_eventually I rNeg p Nmin hL J]
    with k hp hm hFp hFm hOp hOm
  intro sign hsign
  rcases sq_eq_one_iff.mp hsign with h|h
  · subst sign
    exact ⟨hFp,hp,hOp⟩
  · subst sign
    exact ⟨hFm,hm,hOm⟩

/-- The positive band diagonal for the same common order witnesses on
the global sign eventually selected by retained amplitude mass. -/
theorem selected_common_retained_diagonal (I : ℕ → Input) {B : ℝ} (r : CommonTestResponses I B)
    (p : ∀ k, RoundDensityBounds (I k).ρ) {L : NNReal} (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {j₀ : ℕ} (hj : 12287 ≤ j₀) (hJ : baseMaskErrorConstant L / j₀ < 1/98304)
    (T : ℕ → ℝ) (hT : ∀ J, 0 < T J) (Nmin : ℕ → ℕ) :
    let hj₀ : 0 < j₀ := by omega
    ∃ K₀ > 0, ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ sign : ℕ → ℝ, ∃ hsign : ∀ J, (sign J)^2=1,
      ∃ α : ℕ → ℝ, ∃ R : ℕ → Finset ℕ,
      let r' := signedCommonResponses (restrictCommonResponses r hσ) sign hsign
      (∀ J, 0 < α J ∧ α J ≤ 1 ∧ α J/T J ≤ 1/(J+1:ℝ) ∧
        (graphClipNorm (p (σ J)) (I (σ J)).pair (r'.s J)
          (smoothGraphMap (I (σ J)).dim ⟨r'.a J,(r'.smooth J).2.1⟩))^2 ≤ 4 ∧
        HasCommonBaseRow (I ∘ σ) r' (fun k => p (σ k)) L hj₀ K₀ J ∧
        ∀ j ∈ Finset.Icc 1 J, HasCoefficientOrder (I ∘ σ) r' (fun k => p (σ k)) (Nmin ∘ σ) L j J) ∧
      (∀ J, 7 ≤ J →
        (∀ i ∈ R J, r'.s J*(amplitudeLevel i)^2 ≤ α J) ∧
        (1/16 : ℝ≥0∞) ≤ ∑ i ∈ R J, ENNReal.ofReal (amplitudeLevel i)^2*
          (weighted (I (σ J)).ρ) {x | r'.a J x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i)}) := by
  intro hj₀
  obtain ⟨K₀,hK₀,hReady⟩ := selected_common_orders_ready I r p hL hj hJ
  obtain ⟨σ,hσ,sign,hsign,α,R,hSel,hBand⟩ := actual_retained_band_diagonal I r T hT
    (HasCommonSignedReady I r p L hj₀ K₀ Nmin) (hReady Nmin)
  refine ⟨K₀,hK₀,σ,hσ,sign,hsign,α,R,?_,hBand⟩
  intro J
  obtain ⟨hα,hα₁,hαT,hO⟩ := hSel J
  obtain ⟨hForm,hBase,hTrunc⟩ := hO (sign J) (hsign J)
  exact ⟨hα,hα₁,hαT,hForm,hBase,hTrunc⟩

end YauGap.Endpoint
