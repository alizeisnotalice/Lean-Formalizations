module

public import Gap.Endpoint.ActualMajorantCutoff

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Transport
open scoped ContDiff ENNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The reflected quartic calculation only needs the homogeneous
physical majorant inequalities. This includes the actual global
majorant divided by each dyadic amplitude, even when the constant
part of that graph is no longer one. -/
theorem positive_graph_reflected_quartic (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s K : ℝ} (hs : 0 < s) (hK : 0 < K)
    (M : RoundDomain n)
    (hM₀ : ∀ᵐ y ∂weighted ρ, 0 ≤ weightedH2Value p M y)
    (hMX : ∀ᵐ y ∂weighted ρ, -(weightedH2Value p M y) ≤ weightedH2X p h.1.continuous s M y) :
    let Φ := reflectedQuarticProfile K
    let z := weakProfile M Φ
    let dz := weakProfileGradient M Φ
    let L := weakProfileLaplacian M Φ
    BoundedWeakRound z dz L ((6*K)^4) ∧
      ∀ᵐ x ∂round n, z x ∈ Icc 0 ((6*K)^4) ∧ s*(-L x) ≤ 4*(6*K)^4*ρ x := by
  let V := weightedH2Value p M
  let U := roundH2Value M
  let Φ := reflectedQuarticProfile K
  let z := weakProfile M Φ
  let L := weakProfileLaplacian M Φ
  let X := weightedH2X p h.1.continuous s M
  let μ := round n
  have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hV : V =ᵐ[μ] U := hAC.ae_le (p.volumeToWeighted_ae U)
  have hV₀ : ∀ᵐ x ∂μ, 0 ≤ V x := hAC.ae_le hM₀
  have hX : ∀ᵐ x ∂μ, -V x ≤ X x := hAC.ae_le hMX
  have hB : ∀ᵐ x ∂μ, z x ∈ Icc 0 ((6*K)^4) ∧ s*(-L x) ≤ 4*(6*K)^4*ρ x := by
    filter_upwards [hV,hV₀,hX,weightedH2X_volume_charge p h s M,round_support n]
      with x hx h₀ hXx hLaw hS
    have hU₀ : 0 ≤ U x := hx ▸ h₀
    let w := max (6*K-U x) 0
    have hw : 0 ≤ w := le_max_right _ _
    have hwK : w ≤ 6*K := max_le (by linarith only [hU₀]) (by positivity)
    have hwM : w^3*U x ≤ (6*K)^4 := by
      rcases le_or_gt (U x) (6*K) with ht|ht
      · exact (mul_le_mul (pow_le_pow_left₀ hw hwK 3) ht hU₀ (pow_nonneg (by positivity) 3)).trans_eq (by ring)
      · have hzero : w=0 := max_eq_right (sub_nonpos.mpr ht.le)
        rw [hzero,zero_pow (by norm_num : 3 ≠ 0),zero_mul]
        exact pow_nonneg (by positivity) 4
    have hzj := reflectedQuarticProfile_jets hK hU₀
    change z x ∈ Icc 0 ((6*K)^4) ∧ s*(-L x) ≤ _
    have hzV : z x = w^4 := hzj.1
    refine ⟨hzV ▸ ⟨pow_nonneg hw _,pow_le_pow_left₀ hw hwK _⟩,?_⟩
    have hL : -L x = (-4*w^3)*roundH2D n M x-12*w^2*‖roundH2Gradient M x‖^2 := by
      change -(-(deriv Φ (U x)*roundH2D n M x-deriv (deriv Φ) (U x)*‖roundH2Gradient M x‖^2)) = _
      rw [neg_neg,show deriv Φ (U x) = -4*w^3 from hzj.2.1,
        show deriv (deriv Φ) (U x) = 12*w^2 from hzj.2.2]
    have hρ := (h.2.2.2 x hS).1
    have hD : -(ρ x*U x) ≤ s*roundH2D n M x := by
      rw [← hLaw]
      have := mul_le_mul_of_nonneg_left hXx hρ.le
      rw [hx] at this
      linarith only [this]
    rw [hL]
    have hD₁ := mul_le_mul_of_nonneg_left hD (show 0 ≤ 4*w^3 by positivity)
    have hD₂ := mul_le_mul_of_nonneg_left hwM (show 0 ≤ 4*ρ x by positivity)
    have hD₃ : 0 ≤ s*(12*w^2*‖roundH2Gradient M x‖^2) := by positivity
    nlinarith only [hD₁,hD₂,hD₃]
  exact ⟨BoundedWeakRound.profile (hn := hn) M (reflectedQuarticProfile_smooth K)
    (reflectedQuarticProfile_compact K)
      (hB.mono fun x hx => by rw [abs_of_nonneg hx.1.1]; exact hx.1.2),hB⟩

variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- Positive common heat controls the reflected majorant cutoff even
with a weak preceding cutoff. The one-sided Laplacian input comes
from the original actual amplitude majorant order, not from a
hypothesis on the majorant. -/
theorem common_positive_graph_cutoff_heat_budget
    (Q : CommonPhysicalSources hn p h s ι)
    {c C T t K cutoffBudget level : ℝ}
    (B : Transport.Range Q c C T) (ht : t ∈ Ioc 0 T)
    (hK : 0 < K) (hCutoff : 0 ≤ cutoffBudget) (hLevel : 0 < level)
    (M : RoundDomain n)
    (hM₀ : ∀ᵐ y ∂weighted ρ, 0 ≤ weightedH2Value p M y)
    (hMX : ∀ᵐ y ∂weighted ρ, -(weightedH2Value p M y) ≤ weightedH2X p h.1.continuous s M y)
    {ζ : Amb n → ℝ} {dζ : Amb n → Amb n} {Lζ : Amb n → ℝ}
    (hζ : BoundedWeakRound ζ dζ Lζ 1) (hζ₀ : ∀ᵐ y ∂round n, 0 ≤ ζ y)
    (hSupport : ∀ᵐ y ∂round n, ζ y ≠ 0 → y ∈ centralBand c C s Q.scale t ∧ level ≤ Q.weight y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hCut : positiveHeatPrimitive n t (fun y => 2*|Lζ y|+14*‖dζ y‖^2) x ≤ ENNReal.ofReal cutoffBudget) :
    let Φ := reflectedQuarticProfile K
    let z := weakProfile M Φ
    let dz := weakProfileGradient M Φ
    let L := weakProfileLaplacian M Φ
    positiveHeatPrimitive n t (fun y => (ζ y)^2*‖dz y‖^2+
      2*(ζ y)^2*z y*|L y|) x ≤
      ENNReal.ofReal (((6*K)^4)^2+(16*(6*K)^8/level)*massConstant C+((6*K)^4)^2*cutoffBudget) := by
  obtain ⟨hW,hBound⟩ := positive_graph_reflected_quartic hn p h B.hs hK M hM₀ hMX
  have hpos : 0 ≤ (6*K)^4 := by positivity
  have hLap : ∀ᵐ y ∂round n, ζ y ≠ 0 →
      s*(-weakProfileLaplacian M (reflectedQuarticProfile K) y) ≤
        4*(6*K)^4*ρ y := hBound.mono fun _ hy _ => hy.2
  have hh := common_weak_profile_heat_budget Q B ht hpos (mul_nonneg (by norm_num) hpos)
    hCutoff hLevel hζ hW hζ₀ (hBound.mono fun _ hy => hy.1.1) hSupport hLap hx hCut
  have he : 4*(6*K)^4*(4*(6*K)^4)/level = 16*(6*K)^8/level := by ring
  simpa only [he] using hh


end YauGap.Endpoint
