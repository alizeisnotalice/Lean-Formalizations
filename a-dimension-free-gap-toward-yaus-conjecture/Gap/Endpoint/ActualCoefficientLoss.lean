module

public import Gap.Endpoint.ActualCoefficientPointwise
public import Gap.Endpoint.GradientClippingLoss
public import Gap.Endpoint.WeightedCoefficientErrorAE

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry
open scoped ContDiff ENNReal Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def amplitudeErrorGraphs (M : ℝ) (z q up un H : RoundDomain n) : Fin 4 → RoundDomain n :=
  ![M • q-z, M • (q-up), M • (-q-un), M • H]

/-- The actual dyadic coefficients outside a single exceptional set for
the joint intrinsic and round gradient law. The entire physical error
list is charged once in the quadratic form norm. -/
theorem actual_coefficient_gradient_exception (hn : 0 < n) (p : RoundDensityBounds ρ)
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
    (hη : 0 < η) (hη₁ : 5*η ≤ 1/4)
    (hE₀ : 0 ≤ E₀) (hE₁ : E₀ ≤ 1/4)
    (hSmall : 2*θ+(ε/2)*KX ≤ E₀)
    (hFirst : (1+5*η)*(2:ℝ)^(-(j:ℝ))+E₀ < lo)
    (hSecond : (5*η)*(2*(hi+1)) ≤ 1/4) (hHigh : hi ≤ (2:ℝ)^(j:ℝ))
    (hζ₁ : ∀ y ≤ 1/4, ζ y = 1) (hζ₀ : ∀ y ≥ 1/2, ζ y = 0)
    {C e : ℝ} (hC : 0 ≤ C) (he : 0 ≤ e)
    (hClip : ∀ H : Amb n → ℝ, ContDiff ℝ ∞ H →
      clipRegionBudget n ρ A s a H ≤ C*smoothFormNorm n ρ A s H +
        e*(1+smoothFormNorm n ρ A s H)) :
    let m := (j+1)/2
    let r := mul_pos (half_pos hε) hs
    let z := baseMaskGraph ha hj
    let q i := actualAmplitudeResponse hn p h.1.continuous hs (z i) (retainedMaskLabel i)
    let G i := resolvedClippedInput p (2*θ) (up i)-resolvedClippedInput p (2*θ) (un i)
    let F i := weightedPhysicalResolvent hn p h.1.continuous r (G i)
    let H i := physicalTailMarker hn p h r (2*θ) (Finset.Ico m N) up un i
    let ν := responseGradientLaw ρ A s a
    let U (i : Fin N × Fin 4) := amplitudeErrorGraphs (amplitudeLevel i.1) (z i.1) (q i.1)
      (up i.1) (un i.1) (H i.1) i.2
    let B := Real.sqrt (∑ i : Fin N × Fin 4, (graphClipNorm p h s (U i))^2)/η
    ∃ S : Set (Amb n), MeasurableSet S ∧ ν S ≤ ENNReal.ofReal (C*B+e*(1+B)) ∧
      ∀ᵐ x ∂ν, x ∉ S → ∀ i < N,
        ‖D₀ (a x/amplitudeLevel i)-ζ (weightedH2Value p (H i) x) • D₀ (F i x)‖ ≤
          (L:ℝ)*(2*(5*η)*(hi+1)+E₀) := by
  dsimp only
  let m := (j+1)/2
  let r := mul_pos (half_pos hε) hs
  let z := baseMaskGraph ha hj
  let q i := actualAmplitudeResponse hn p h.1.continuous hs (z i) (retainedMaskLabel i)
  let G i := resolvedClippedInput p (2*θ) (up i)-resolvedClippedInput p (2*θ) (un i)
  let F i := weightedPhysicalResolvent hn p h.1.continuous r (G i)
  let H i := physicalTailMarker hn p h r (2*θ) (Finset.Ico m N) up un i
  let V := weightedH2Value p
  let ν := responseGradientLaw ρ A s a
  let U (i : Fin N × Fin 4) := amplitudeErrorGraphs (amplitudeLevel i.1) (z i.1) (q i.1)
    (up i.1) (un i.1) (H i.1) i.2
  obtain ⟨S,hS,hGood,hMass⟩ := graphList_gradient_exception hn p h hs.le hC he hη ha
    (Finset.univ : Finset (Fin N × Fin 4)) U hClip
  refine ⟨S,hS,hMass,?_⟩
  have hComp := actual_coefficient_error_good hn p h hs hε hθ ha hj N hTop up un hZ
    hL hLo hHi hSupport hη.le hη₁ hE₀ hE₁ hSmall hFirst hSecond hHigh hζ₁ hζ₀
  have hTailV : ∀ᵐ x ∂weighted ρ, ∀ i : ℕ, V (amplitudeLevel i • H i) x =
      amplitudeLevel i*V (H i) x := by
    rw [ae_all_iff]
    intro i
    exact (Lp.coeFn_smul (amplitudeLevel i) (V (H i))).mono (fun x hx => by
      simpa only [map_smul,Pi.smul_apply,smul_eq_mul] using hx)
  apply (responseGradientLaw_ac_weighted p s)
  filter_upwards [hComp,hGood,hTailV] with x hE hEx hT
  intro hx
  apply hE
  intro i hiN
  let k : Fin N := ⟨i,hiN⟩
  have h' (z : Fin 4) := hEx hx (k,z) (Finset.mem_univ _)
  have h₀ : |V (amplitudeLevel i • q i-z i) x| ≤ η*|a x| := h' 0
  have h₁ : |V (amplitudeLevel i • (q i-up i)) x| ≤ η*|a x| := h' 1
  have h₂ : |V (amplitudeLevel i • (-q i-un i)) x| ≤ η*|a x| := h' 2
  have h₃ : |V (amplitudeLevel i • H i) x| ≤ η*|a x| := h' 3
  rw [hT,abs_mul,abs_of_pos (amplitudeLevel_pos i)] at h₃
  refine ⟨h₀,h₁,h₂,(le_abs_self _).trans ((le_div_iff₀ (amplitudeLevel_pos i)).mpr ?_)⟩
  rwa [mul_comm]

end YauGap.Endpoint
