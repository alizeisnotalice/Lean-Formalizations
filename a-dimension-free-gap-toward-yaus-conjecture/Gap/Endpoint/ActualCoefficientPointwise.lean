module

public import Gap.Endpoint.FarAmplitudeMarker
public import Gap.Endpoint.FiniteMaskTail
public import Gap.Endpoint.PhysicalTailMarker
public import Gap.Endpoint.ResponseGradientLaw

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry
open scoped ContDiff Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual resolve-and-tail coefficient error estimate before the
gradient-law exceptional sets are integrated. All errors are local to
their true finite masks and the actual shifted Bellman truncations. -/
theorem actual_coefficient_error_good (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) [IsFiniteMeasure (weighted ρ)] {s ε θ KX : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hθ : 0 ≤ θ)
    {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) {j : ℕ} (hj : 0 < j)
    (N : ℕ) (hTop : ∀ᵐ x ∂weighted ρ, |a x| < amplitudeLevel N)
    (up un : ℕ → RoundDomain n)
    (hZ :
      let q i := actualAmplitudeResponse hn p h.1.continuous hs (baseMaskGraph ha hj i)
        (retainedMaskLabel i)
      ∀ i < N, (∀ᵐ x ∂weighted ρ, 0 ≤ obstacleZ p h s ε (q i-up i) x) ∧
        (∀ᵐ x ∂weighted ρ, 0 ≤ obstacleZ p h s ε (-q i-un i) x) ∧
        (∀ᵐ x ∂weighted ρ, |weightedH2X p h.1.continuous s (q i) x| ≤ KX))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {lo hi η E₀ : ℝ} {L : NNReal} {D₀ : ℝ → W} {ζ : ℝ → ℝ}
    (hL : LipschitzWith L D₀) (hLo : 0 < lo) (hHi : 0 ≤ hi)
    (hSupport : ∀ x, D₀ x ≠ 0 → lo ≤ x ∧ x ≤ hi)
    (hη : 0 ≤ η) (hη₁ : 5*η ≤ 1/4)
    (hE₀ : 0 ≤ E₀) (hE₁ : E₀ ≤ 1/4)
    (hSmall : 2*θ+(ε/2)*KX ≤ E₀)
    (hFirst : (1+5*η)*(2:ℝ)^(-(j:ℝ))+E₀ < lo)
    (hSecond : (5*η)*(2*(hi+1)) ≤ 1/4) (hHigh : hi ≤ (2:ℝ)^(j:ℝ))
    (hζ₁ : ∀ y ≤ 1/4, ζ y = 1) (hζ₀ : ∀ y ≥ 1/2, ζ y = 0) :
    let V := weightedH2Value p
    let m := (j+1)/2
    let r := mul_pos (half_pos hε) hs
    let z := baseMaskGraph ha hj
    let q i := actualAmplitudeResponse hn p h.1.continuous hs (z i) (retainedMaskLabel i)
    let G i := resolvedClippedInput p (2*θ) (up i)-resolvedClippedInput p (2*θ) (un i)
    let F i := weightedPhysicalResolvent hn p h.1.continuous r (G i)
    let H i := V (physicalTailMarker hn p h r (2*θ) (Finset.Ico m N) up un i)
    ∀ᵐ x ∂weighted ρ,
      (∀ i < N, |V (amplitudeLevel i • q i-z i) x| ≤ η*|a x| ∧
        |V (amplitudeLevel i • (q i-up i)) x| ≤ η*|a x| ∧
        |V (amplitudeLevel i • (-q i-un i)) x| ≤ η*|a x| ∧ H i x ≤ η*|a x|/amplitudeLevel i) →
      ∀ i < N, ‖D₀ (a x/amplitudeLevel i)-ζ (H i x) • D₀ (F i x)‖ ≤
        (L:ℝ)*(2*(5*η)*(hi+1)+E₀) := by
  dsimp only at hZ ⊢
  let V := weightedH2Value p
  let m := (j+1)/2
  let r := mul_pos (half_pos hε) hs
  let z := baseMaskGraph ha hj
  let q i := actualAmplitudeResponse hn p h.1.continuous hs (z i) (retainedMaskLabel i)
  let G i := resolvedClippedInput p (2*θ) (up i)-resolvedClippedInput p (2*θ) (un i)
  let F i := weightedPhysicalResolvent hn p h.1.continuous r (G i)
  let H i := V (physicalTailMarker hn p h r (2*θ) (Finset.Ico m N) up un i)
  let φ (i : ℕ) := amplitudeMask dyadicAmplitudeCutoff j ((i:ℤ)-1)
  have hError : ∀ᵐ x ∂weighted ρ, ∀ i < N, |F i x-V (q i) x| ≤
      2*(V (q i-up i) x+V (-q i-un i) x)+2*θ+(ε/2)*KX := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i < N
    · obtain ⟨hp,hm,hX⟩ := hZ i hi
      have hp' := (actual_signed_obstacle_resolvent_error hn p h hs hε hθ
        (q i) (up i) (un i) hp hm hX).2
      change ∀ᵐ x ∂weighted ρ, |obstacleValueResolvent hn p h hs (half_pos hε) (G i) x-V (q i) x| ≤ _ at hp'
      rw [obstacleValueResolvent_eq_physical] at hp'
      exact hp'.mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ hx => (hi hx).elim
  have hTail : ∀ᵐ x ∂weighted ρ, ∀ i d : ℕ, d ∈ Finset.Ico m N → |F (i+d) x| ≤ H i x := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro d
    by_cases hd : d ∈ Finset.Ico m N
    · exact (actual_tail_marker_dominates hn p h r (Finset.Ico m N) up un i hd).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ he => (hd he).elim
  have hMask : ∀ᵐ x ∂weighted ρ, ∀ i, V (z i) x = φ i (a x) := by
    rw [ae_all_iff]
    intro i
    exact weightedH2Value_smooth_ae p ((amplitudeMask_smooth dyadicAmplitudeCutoff_smooth
      (fun _ => dyadicAmplitudeCutoff_zero) hj (retainedMaskLabel i)).comp ha)
  have hOps : ∀ᵐ x ∂weighted ρ, ∀ i,
      V (amplitudeLevel i • q i-z i) x = amplitudeLevel i*V (q i) x-V (z i) x ∧
      V (amplitudeLevel i • (q i-up i)) x = amplitudeLevel i*V (q i-up i) x ∧
      V (amplitudeLevel i • (-q i-un i)) x = amplitudeLevel i*V (-q i-un i) x := by
    rw [ae_all_iff]
    intro i
    have he₁ := Lp.coeFn_sub (amplitudeLevel i • V (q i)) (V (z i))
    have he₂ := Lp.coeFn_smul (amplitudeLevel i) (V (q i))
    have he₃ := Lp.coeFn_smul (amplitudeLevel i) (V (q i-up i))
    have he₄ := Lp.coeFn_smul (amplitudeLevel i) (V (-q i-un i))
    filter_upwards [he₁,he₂,he₃,he₄] with x h₁ h₂ h₃ h₄
    refine ⟨?_,?_,?_⟩
    · simp only [map_sub,map_smul,h₁,h₂,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    · rw [map_smul,h₃,Pi.smul_apply,smul_eq_mul]
    · rw [map_smul,h₄,Pi.smul_apply,smul_eq_mul]
  filter_upwards [hTop,hError,hTail,hMask,hOps] with x hTopx hErrorx hTailx hMaskx hOpsx
  intro hGood
  have hNear (i : ℕ) (hi : i < N) : |F i x-φ i (a x)/amplitudeLevel i| ≤
      5*η*|a x/amplitudeLevel i|+E₀ := by
    have hM := amplitudeLevel_pos i
    obtain ⟨hg₁,hg₂,hg₃,-⟩ := hGood i hi
    obtain ⟨hop₁,hop₂,hop₃⟩ := hOpsx i
    rw [hop₁,hMaskx] at hg₁
    rw [hop₂,abs_mul,abs_of_pos hM] at hg₂
    rw [hop₃,abs_mul,abs_of_pos hM] at hg₃
    have hP : |V (q i) x-φ i (a x)/amplitudeLevel i| ≤ η*|a x|/amplitudeLevel i := by
      rw [show V (q i) x-φ i (a x)/amplitudeLevel i =
        (amplitudeLevel i*V (q i) x-φ i (a x))/amplitudeLevel i by field_simp]
      rw [abs_div,abs_of_pos hM]
      exact div_le_div_of_nonneg_right hg₁ hM.le
    have hp : V (q i-up i) x ≤ η*|a x|/amplitudeLevel i :=
      (le_abs_self _).trans ((le_div_iff₀ hM).mpr (by rwa [mul_comm]))
    have hm : V (-q i-un i) x ≤ η*|a x|/amplitudeLevel i :=
      (le_abs_self _).trans ((le_div_iff₀ hM).mpr (by rwa [mul_comm]))
    have hT : |F i x-φ i (a x)/amplitudeLevel i| ≤
        |F i x-V (q i) x|+|V (q i) x-φ i (a x)/amplitudeLevel i| := by
      simpa only [sub_add_sub_cancel] using abs_add_le
        (F i x-V (q i) x) (V (q i) x-φ i (a x)/amplitudeLevel i)
    have hr := hErrorx i hi
    rw [abs_div,abs_of_pos hM]
    have hRes : |F i x-V (q i) x| ≤ 2*(η*|a x|/amplitudeLevel i+η*|a x|/amplitudeLevel i)+E₀ :=
      by linarith only [hp,hm,hr,hSmall]
    calc
      _ ≤ 2*(η*|a x|/amplitudeLevel i+η*|a x|/amplitudeLevel i)+E₀+η*|a x|/amplitudeLevel i :=
        hT.trans (add_le_add hRes hP)
      _ = _ := by ring
  intro i hiN
  change ‖D₀ (a x/amplitudeLevel i)-ζ (H i x) • D₀ (F i x)‖ ≤ _
  have hNormalized := actual_normalized_amplitudeMask (i := i) hj (a x)
  apply amplitude_coefficient_pointwise hL hLo hHi hSupport (by positivity) hHigh
    (by positivity) (hη₁.trans (by norm_num)) hE₀ (hE₁.trans (by norm_num)) hFirst hSecond
    hNormalized.1 hNormalized.2 (hNear i hiN) ?_ ?_ hζ₁ hζ₀
  · have h0 := (hGood i hiN).2.2.2
    rw [abs_div,abs_of_pos (amplitudeLevel_pos i)]
    rw [mul_div_assoc] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right (by linarith only [hη])
      (div_nonneg (abs_nonneg _) (amplitudeLevel_pos i).le))
  · intro hi
    rw [abs_div,abs_of_pos (amplitudeLevel_pos i)] at hi
    obtain ⟨l,hlN,hl,hlBand⟩ := find_far_amplitude_label hj hi hTopx
    let d := l-i
    have hEq : i+d=l := by unfold d; omega
    have hd : d ∈ Finset.Ico m N := Finset.mem_Ico.mpr ⟨by unfold d m; omega,by unfold d; omega⟩
    have hHt := hTailx i d hd
    rw [hEq] at hHt
    exact (central_response_abs_lower hj (by positivity : 0 ≤ 5*η) hη₁ hE₁ hlBand
      (hNear l hlN)).trans hHt

end YauGap.Endpoint
