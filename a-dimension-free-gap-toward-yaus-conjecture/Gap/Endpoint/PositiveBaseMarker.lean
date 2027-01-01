module

public import Gap.Endpoint.PhysicalObstacleList

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Moving Selection InnerProductSpace
open scoped ENNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- A single smoothing parameter accepts the fixed-order pointwise bound
and the full weighted list budget. -/
theorem exists_base_marker_parameter {KX U : ℝ} (hKX : 0 ≤ KX) (hU : 0 ≤ U) :
    ∃ ε > 0, ε ≤ 1 ∧ 2*(1/128:ℝ)+(ε/2)*KX ≤ 1/16 ∧ 6528*Real.sqrt ε*U ≤ 1/64 := by
  let η := min (1/(32*(1+KX))) (1/(1048576*(U+1)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη₁ : η ≤ 1 := (min_le_left _ _).trans (div_le_one_of_le₀ (by linarith only [hKX]) (by positivity))
  have hεη : η^2 ≤ η := by nlinarith only [mul_nonneg hη.le (sub_nonneg.mpr hη₁)]
  refine ⟨η^2,pow_pos hη _,hεη.trans hη₁,?_,?_⟩
  · have hi := hεη.trans (min_le_left (1/(32*(1+KX))) (1/(1048576*(U+1))))
    have hh := (le_div_iff₀ (by positivity : 0 < 32*(1+KX))).mp hi
    nlinarith only [hh,sq_nonneg η]
  · rw [Real.sqrt_sq hη.le]
    have hi := (le_div_iff₀ (by positivity : 0 < 1048576*(U+1))).mp
      (min_le_right (1/(32*(1+KX))) (1/(1048576*(U+1))))
    nlinarith only [hi,hη]

/-- The positive base marker from genuine graph masks and the true signed
Bellman obstacles. The input loss budget is the mask mass, half-defect and
majorant tail in (P:10). -/
theorem exists_positive_base_marker (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    [IsProbabilityMeasure (weighted ρ)] {s K₀ KX : ℝ} (hs : 0 < s) (hK₀ : 0 < K₀)
    {ε θ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hθ : 0 ≤ θ) (hδ : 2*θ+(ε/2)*KX ≤ 1/16)
    (I : Finset ℕ) (a M : Amb n → ℝ) (ha : Measurable a) (hM : Measurable M)
    (z q qX : ℕ → RoundDomain n) (K : ℕ → ℝ)
    (hK : ∀ i ∈ I, 0 ≤ K i)
    (hSmall : 6528*Real.sqrt ε*(∑ i ∈ I, (amplitudeLevel i)^2*K i) ≤ 1/64)
    (hqX : ∀ i ∈ I, weightedH2Value p (qX i) = weightedH2X p h.1.continuous s (q i))
    (hq : ∀ i ∈ I, ⟪weightedH2L p A h.2.1.continuous (q i),weightedH2Value p (q i)⟫_ℝ ≤ K i)
    (hq' : ∀ i ∈ I, ⟪weightedH2L p A h.2.1.continuous (qX i),weightedH2Value p (qX i)⟫_ℝ ≤ K i)
    (hX : ∀ i ∈ I, ‖weightedH2X p h.1.continuous s (q i)‖^2 ≤ K i)
    (hXPt : ∀ i ∈ I, ∀ᵐ x ∂weighted ρ, |weightedH2X p h.1.continuous s (q i) x| ≤ KX)
    (hBand : (1/16 : ℝ≥0∞) ≤ ∑ i ∈ I, ENNReal.ofReal (amplitudeLevel i)^2 *
      (weighted ρ) {x | a x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i)})
    (hMask : ∀ i ∈ I, ⇑(weightedH2Value p (z i)) =ᵐ[(weighted ρ).restrict
      {x | a x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i)}] a)
    (hLoss : (192 : ℝ≥0∞)*(∑ i ∈ I, ENNReal.ofReal (‖weightedH2Value p (amplitudeLevel i • q i-z i)‖^2))
      + 384*ENNReal.ofReal (∑ i ∈ I, (amplitudeLevel i)^2 *
        graphDefectPair p h.2.1.continuous (q i) (q i)) +
      ENNReal.ofReal (K₀⁻¹)^2*(∫⁻ x, ENNReal.ofReal ((M x)^2) ∂weighted ρ) ≤ 1/64) :
    ∃ up un : ℕ → RoundDomain n,
      let Z := obstacleZ p h s ε
      let V := weightedH2Value p
      let F := fun i => positiveObstacleMarker hn p h hs hε θ (up i)
      let Y i := {x | a x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i) ∧
        1/2 ≤ F i x ∧ 1/2 ≤ V (up i) x ∧ M x ≤ K₀*amplitudeLevel i}
      (∀ i ∈ I, MeasurableSet (Y i)) ∧
      (∀ i ∈ I, (∀ᵐ x ∂weighted ρ, max
        (obstacleY p h ε (up i) x-V (intrinsicHeatAverageGraph hn p h (ε^2) (q i)) x)
        (Z (up i) x-Z (q i) x) = 0) ∧ (∀ᵐ x ∂weighted ρ, max
        (obstacleY p h ε (un i) x-V (intrinsicHeatAverageGraph hn p h (ε^2) (-q i)) x)
        (Z (un i) x-Z (-q i) x) = 0)) ∧
      (1/32 : ℝ≥0∞) ≤ ∑ i ∈ I, ENNReal.ofReal (amplitudeLevel i)^2*(weighted ρ) (Y i) := by
  let V := weightedH2Value p
  let τ := weighted ρ
  let B := graphDefectPair p h.2.1.continuous
  let U := ∑ i ∈ I, (amplitudeLevel i)^2*K i
  let J := ∑ i ∈ I, (amplitudeLevel i)^2*B (q i) (q i)
  let err := fun i => ENNReal.ofReal (‖V (amplitudeLevel i • q i-z i)‖^2)
  let tail := ENNReal.ofReal (K₀⁻¹)^2*(∫⁻ x, ENNReal.ofReal ((M x)^2) ∂τ)
  have hU : 0 ≤ U := Finset.sum_nonneg fun i hi => mul_nonneg (sq_nonneg _) (hK i hi)
  have hJ : 0 ≤ J := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (graphDefectPair_nonneg hn p h _)
  obtain ⟨up,un,hP⟩ := exists_paired_round_obstacles hn p h hs hε hε₁ I q qX K hK hqX hq hq' hX
  let F := fun i => positiveObstacleMarker hn p h hs hε θ (up i)
  let R i := {x | a x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i)}
  let Y i := {x | x ∈ R i ∧ 1/2 ≤ F i x ∧ 1/2 ≤ V (up i) x ∧ M x ≤ K₀*amplitudeLevel i}
  let E i x := |V (q i) x-a x/amplitudeLevel i|+V (q i-up i) x+V (-q i-un i) x
  let w := fun i => ENNReal.ofReal (amplitudeLevel i)^2
  obtain ⟨hYm,hRet⟩ := physical_obstacle_retained_marker hn p h hs hε hθ hK₀ hδ
    I a M ha hM q up un (fun i hi => (hP i hi).2.2.1) (fun i hi => (hP i hi).2.2.2.1) hXPt
  have hErr (i : ℕ) (hi : i ∈ I) : w i*(∫⁻ x in R i, ENNReal.ofReal ((E i x)^2) ∂τ) ≤
      3*(err i+ENNReal.ofReal ((amplitudeLevel i)^2*(2*B (q i) (q i)+34*Real.sqrt ε*K i))) := by
    have hi' := physical_marker_error_on_band p a i (z i) (q i) (up i) (un i) (hMask i hi)
    apply hi'.trans
    apply mul_le_mul' le_rfl (add_le_add le_rfl ?_)
    rw [← ENNReal.ofReal_pow (amplitudeLevel_pos i).le]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hP i hi).2.2.2.2 (sq_nonneg _))
  have hErrSum : (∑ i ∈ I, w i*(∫⁻ x in R i, ENNReal.ofReal ((E i x)^2) ∂τ)) ≤
      3*((∑ i ∈ I, err i)+ENNReal.ofReal (2*J+34*Real.sqrt ε*U)) := by
    have hSum (i : ℕ) (hi : i ∈ I) : 0 ≤ (amplitudeLevel i)^2*(2*B (q i) (q i)+34*Real.sqrt ε*K i) := by
      have hBi := graphDefectPair_nonneg hn p h (q i)
      have hk := hK i hi
      dsimp only [B]
      positivity
    have hEq : (∑ i ∈ I, (amplitudeLevel i)^2*(2*B (q i) (q i)+34*Real.sqrt ε*K i)) =
        2*J+34*Real.sqrt ε*U := by
      unfold J U
      simp_rw [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    calc
      _ ≤ ∑ i ∈ I, 3*(err i+ENNReal.ofReal ((amplitudeLevel i)^2*(2*B (q i) (q i)+34*Real.sqrt ε*K i))) :=
        Finset.sum_le_sum hErr
      _ = _ := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,← ENNReal.ofReal_sum_of_nonneg hSum,hEq]
  have hTiny : 64*(∑ i ∈ I, w i*(∫⁻ x in R i, ENNReal.ofReal ((E i x)^2) ∂τ))+tail ≤ 1/32 := by
    have hTop := add_le_add (mul_le_mul' (a := (64 : ℝ≥0∞)) (b := 64) le_rfl hErrSum) (le_rfl (a := tail))
    have hNumerical : 64*(3*((∑ i ∈ I, err i)+ENNReal.ofReal (2*J+34*Real.sqrt ε*U)))+tail =
        192*(∑ i ∈ I, err i)+384*ENNReal.ofReal J+tail+ENNReal.ofReal (6528*Real.sqrt ε*U) := by
      have h34 : ENNReal.ofReal (34*Real.sqrt ε*U) = 34*ENNReal.ofReal (Real.sqrt ε*U) := by
        rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 34)]
        norm_num
      have h6528 : ENNReal.ofReal (6528*Real.sqrt ε*U) = 6528*ENNReal.ofReal (Real.sqrt ε*U) := by
        rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6528)]
        norm_num
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ 2*J) (by positivity : 0 ≤ 34*Real.sqrt ε*U),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), h34, h6528]
      norm_num
      ring
    rw [hNumerical] at hTop
    have h64 : ENNReal.ofReal (1/64:ℝ) = (1/64:ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 64)]
      norm_num
    have h32 : ENNReal.ofReal (1/32:ℝ) = (1/32:ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 32)]
      norm_num
    apply hTop.trans (add_le_add hLoss ((ENNReal.ofReal_le_ofReal hSmall).trans_eq h64) |>.trans_eq ?_)
    rw [← h64, ← ENNReal.ofReal_add (by norm_num) (by norm_num),← h32]
    norm_num
  refine ⟨up,un,hYm,fun i hi => ⟨(hP i hi).1,(hP i hi).2.1⟩,?_⟩
  have hL : (1/16 : ℝ≥0∞) ≤ (∑ i ∈ I, w i*τ (Y i))+(1/32 : ℝ≥0∞) := by
    exact hBand.trans (hRet.trans (by
      rw [add_assoc]
      exact add_le_add le_rfl hTiny))
  apply ENNReal.le_of_add_le_add_right (by norm_num : (1/32 : ℝ≥0∞) ≠ ⊤)
  have h32 : ENNReal.ofReal (1/32:ℝ) = (1/32:ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 32)]
    norm_num
  have h16 : ENNReal.ofReal (1/16:ℝ) = (1/16:ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 16)]
    norm_num
  exact (show (1/32 : ℝ≥0∞)+1/32=1/16 by
    rw [← h32, ← h16, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num).le.trans hL

end YauGap.Endpoint
