module

public import Gap.Endpoint.CommonResolventHeatCutoff
public import Gap.Angular.ActualClippingMajorant

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Transport
open scoped ContDiff ENNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def reflectedQuarticProfile (K : ℝ) (z : ℝ) : ℝ :=
  cappedQuartic 0 (8*K) (6*K-z)

theorem reflectedQuarticProfile_smooth (K : ℝ) : ContDiff ℝ 2 (reflectedQuarticProfile K) :=
  (cappedQuartic_contDiff 0 (8*K)).comp (contDiff_const.sub contDiff_id)

theorem reflectedQuarticProfile_compact (K : ℝ) : HasCompactSupport (reflectedQuarticProfile K) := by
  let f : ℝ ≃ₜ ℝ := (Homeomorph.neg ℝ).trans (Homeomorph.addLeft (6*K))
  have heq : reflectedQuarticProfile K = (cappedQuartic 0 (8*K)) ∘ f := by
    ext x
    change cappedQuartic 0 (8*K) (6*K-x) = cappedQuartic 0 (8*K) (6*K+-x)
    rw [sub_eq_add_neg]
  rw [heq]
  exact (cappedQuartic_support 0 (8*K)).comp_homeomorph f

theorem reflectedQuarticProfile_jets {K u : ℝ} (hK : 0 < K) (hu : 0 ≤ u) :
    let w := max (6*K-u) 0
    reflectedQuarticProfile K u = w^4 ∧
      deriv (reflectedQuarticProfile K) u = -4*w^3 ∧
      deriv (deriv (reflectedQuarticProfile K)) u = 12*w^2 := by
  let f := cappedQuartic 0 (8*K)
  let g := fun z : ℝ => 6*K-z
  let V := reflectedQuarticProfile K
  have hf : ContDiff ℝ 2 f := cappedQuartic_contDiff 0 (8*K)
  have hf' : ContDiff ℝ 1 (deriv f) := (show ContDiff ℝ (1+1) f from hf).deriv'
  have hg (z : ℝ) : HasDerivAt g (-1) z := by
    have heq : g = (fun _ : ℝ => 6*K)-id := by funext; rfl
    rw [heq]
    simpa only [zero_sub] using (hasDerivAt_const z (6*K)).sub (hasDerivAt_id z)
  have hD (z : ℝ) : deriv V z = -(deriv f (g z)) := by
    have hh := ((hf.differentiable (by norm_num) (g z)).hasDerivAt.comp z (hg z)).deriv
    change deriv (f ∘ g) z = _
    simpa only [mul_neg,mul_one] using hh
  have hDD : deriv (deriv V) u = deriv (deriv f) (g u) := by
    rw [funext hD]
    have h₂ := (((hf'.differentiable (by norm_num) (g u)).hasDerivAt.comp u (hg u)).neg).deriv
    change deriv (-(deriv f ∘ g)) u = _
    simpa only [mul_neg,mul_one,neg_neg] using h₂
  have hSmall : g u < 8*K := by unfold g; linarith only [hK,hu]
  have H := cappedQuartic_jet_eq (b := 0) hSmall
  change f (g u) = max (6*K-u) 0 ^ 4 ∧ deriv V u = _ ∧ deriv (deriv V) u = _
  rw [hD,hDD]
  obtain ⟨h₀,h₁,h₂⟩ := H
  change f (g u) = (max (g u-0) 0)^4 at h₀
  change deriv f (g u) = 4*(max (g u-0) 0)^3 at h₁
  change deriv (deriv f) (g u) = 12*(max (g u-0) 0)^2 at h₂
  simp only [sub_zero] at h₀ h₁ h₂
  exact ⟨h₀,by rw [h₁,neg_mul],h₂⟩

/-- A bounded weak lower-side cutoff of the actual majorant. On the
physical round law, the quartic retains a one-sided, dimension-free
Laplacian budget although the actual majorant need not be smooth. -/
theorem actual_majorant_reflected_quartic (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s K : ℝ} (hs : 0 < s) (hK : 0 < K)
    (a b c : RoundDomain n)
    (ha : weightedH2X p h.1.continuous s a = weightedH2Value p b)
    (hb : weightedH2X p h.1.continuous s b = weightedH2Value p c) :
    let M := actualAmplitudeMajorant hn p h hs a b c
    let Φ := reflectedQuarticProfile K
    let z := weakProfile M Φ
    let dz := weakProfileGradient M Φ
    let L := weakProfileLaplacian M Φ
    BoundedWeakRound z dz L ((6*K)^4) ∧
      ∀ᵐ x ∂round n, z x ∈ Icc 0 ((6*K)^4) ∧ s*(-L x) ≤ 4*(6*K)^4*ρ x := by
  let M := actualAmplitudeMajorant hn p h hs a b c
  let V := weightedH2Value p M
  let U := roundH2Value M
  let Φ := reflectedQuarticProfile K
  let z := weakProfile M Φ
  let L := weakProfileLaplacian M Φ
  let X := weightedH2X p h.1.continuous s M
  let μ := round n
  have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hV : V =ᵐ[μ] U := hAC.ae_le (p.volumeToWeighted_ae U)
  have hMajor := actualAmplitudeMajorant_order hn p h hs a b c ha hb
  have hV₀ : ∀ᵐ x ∂μ, 0 ≤ V x := hAC.ae_le
    (hMajor.1.mono fun x hx => (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hx)
  have hX : ∀ᵐ x ∂μ, -V x ≤ X x := hAC.ae_le hMajor.2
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
theorem common_majorant_cutoff_heat_budget
    (Q : CommonPhysicalSources hn p h s ι)
    {c C T t K cutoffBudget level : ℝ}
    (B : Transport.Range Q c C T) (ht : t ∈ Ioc 0 T)
    (hK : 0 < K) (hCutoff : 0 ≤ cutoffBudget) (hLevel : 0 < level)
    (u v w : RoundDomain n)
    (hu : weightedH2X p h.1.continuous s u = weightedH2Value p v)
    (hv : weightedH2X p h.1.continuous s v = weightedH2Value p w)
    {ζ : Amb n → ℝ} {dζ : Amb n → Amb n} {Lζ : Amb n → ℝ}
    (hζ : BoundedWeakRound ζ dζ Lζ 1) (hζ₀ : ∀ᵐ y ∂round n, 0 ≤ ζ y)
    (hSupport : ∀ᵐ y ∂round n, ζ y ≠ 0 → y ∈ centralBand c C s Q.scale t ∧ level ≤ Q.weight y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hCut : positiveHeatPrimitive n t (fun y => 2*|Lζ y|+14*‖dζ y‖^2) x ≤ ENNReal.ofReal cutoffBudget) :
    let M := actualAmplitudeMajorant hn p h B.hs u v w
    let Φ := reflectedQuarticProfile K
    let z := weakProfile M Φ
    let dz := weakProfileGradient M Φ
    let L := weakProfileLaplacian M Φ
    positiveHeatPrimitive n t (fun y => (ζ y)^2*‖dz y‖^2+
      2*(ζ y)^2*z y*|L y|) x ≤
      ENNReal.ofReal (((6*K)^4)^2+(16*(6*K)^8/level)*massConstant C+((6*K)^4)^2*cutoffBudget) := by
  obtain ⟨hW,hBound⟩ := actual_majorant_reflected_quartic hn p h B.hs hK u v w hu hv
  have hpos : 0 ≤ (6*K)^4 := by positivity
  have hLap : ∀ᵐ y ∂round n, ζ y ≠ 0 →
      s*(-weakProfileLaplacian (actualAmplitudeMajorant hn p h B.hs u v w) (reflectedQuarticProfile K) y) ≤
        4*(6*K)^4*ρ y := hBound.mono fun _ hy _ => hy.2
  have hh := common_weak_profile_heat_budget Q B ht hpos (mul_nonneg (by norm_num) hpos)
    hCutoff hLevel hζ hW hζ₀ (hBound.mono fun _ hy => hy.1.1) hSupport hLap hx hCut
  have he : 4*(6*K)^4*(4*(6*K)^4)/level = 16*(6*K)^8/level := by ring
  simpa only [he] using hh

end YauGap.Endpoint
