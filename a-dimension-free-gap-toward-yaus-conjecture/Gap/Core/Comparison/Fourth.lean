module
public import Gap.Core.Comparison.BorelOrbit

/-! # Two-step fourth moment for discontinuous band indicators -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

theorem borel_fourth (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) {f : Amb n → ℝ} (hf : Measurable f) (hb : Bounded M f)
    (hf₀ : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → 0 ≤ f x)
    {Q : ℝ} (hQ : 0 ≤ Q)
    (hHeat : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      heatApply (kernel n) (t/2) f y ≤ Q)
    {x a : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (ha : ‖a‖ = 1) :
    let L := roundRotationHeatLaw n hn
    (∫ j, f (L.rotation j x) * ‖L.rotation j a-a‖^4 ∂L.law t) ≤ 8192*t^2*Q := by
  let L := roundRotationHeatLaw n hn
  let Γ := TensorRotationGroup n
  let ν := L.law (t/2)
  let _ : IsProbabilityMeasure ν := L.probability _ (half_pos ht)
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  let _ : IsFiniteMeasure (ν.prod ν) := by infer_instance
  let _ : IsFiniteMeasureOnCompacts (ν.prod ν) := ⟨fun _ _ => measure_lt_top _ _⟩
  let e := fun j : Γ => ‖L.rotation j a-a‖^4
  let J := fun j : Γ => f (L.rotation j x) * e j
  let R := fun p : Γ × Γ => f (L.rotation (p.2*p.1) x)
  let F := fun p : Γ × Γ => R p * e p.1
  let G := fun p : Γ × Γ => R p * e p.2
  have hAction (y : Amb n) : Continuous (fun g : Γ => L.rotation g y) :=
    (continuous_subtypeVal (p := fun T : End n => T ∈ unitary (End n))).clm_apply continuous_const
  have he : Continuous e := ((hAction a).sub continuous_const).norm.pow 4
  have hJ : Measurable J := (hf.comp (hAction x).measurable).mul he.measurable
  have hR : Measurable R :=
    (hf.comp (hAction x).measurable).comp (measurable_snd.mul measurable_fst)
  have hR0 (p : Γ × Γ) : |R p| ≤ M := hb _ (((L.rotation (p.2*p.1)).norm_map x).trans hx)
  have hi (m : Γ × Γ → Γ) (hm : Continuous m) :
      Integrable (fun p => R p * e (m p)) (ν.prod ν) :=
    bounded_factor hR ((he.comp hm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hR0
  have hF : Integrable F (ν.prod ν) := hi _ continuous_fst
  have hG : Integrable G (ν.prod ν) := hi _ continuous_snd
  have hFG : Integrable (fun p : Γ × Γ => J (p.2*p.1)) (ν.prod ν) :=
    hi _ (continuous_snd.mul continuous_fst)
  have hνPos (j : Γ) : ‖L.rotation j x‖ = Real.sqrt (n : ℝ) := (L.rotation j).norm_map x |>.trans hx
  have hOrbit (u : Amb n) (hu : ‖u‖ = Real.sqrt (n : ℝ)) {p : Amb n → ℝ} (hp : Measurable p) :
      (∫ j : Γ, p (L.rotation j u) ∂ν) = heatApply (kernel n) (t/2) p u :=
    borel_orbit hn (half_pos ht) hp hu
  have hB₁ (j : Γ) : (∫ k : Γ, R (j,k) ∂ν) ≤ Q := by
    simp only [R,L.rotation_mul]
    exact (hOrbit (L.rotation j x) (hνPos j) hf).le.trans (hHeat _ (hνPos j))
  have hB₂ (j : Γ) : (∫ k : Γ, R (k,j) ∂ν) ≤ Q := by
    simp only [R,L.rotation_mul]
    have hh := hOrbit x hx (hf.comp (L.rotation j).continuous.measurable)
    change (∫ k, f (L.rotation j (L.rotation k x)) ∂ν) =
      heatApply (kernel n) (t/2) (fun y => f ((j : End n) y)) x at hh
    rw [borel_equivariant hn (half_pos ht) j hf] at hh
    exact hh.le.trans (hHeat _ (hνPos j))
  have heI : Integrable e ν := fourth_displacement_integrable L ha ν
  have hFour : (∫ j, e j ∂ν) ≤ 32*(t/2)^2 := actual_rotation_fourth_displacement hn (half_pos ht) ha
  have hFI : (∫ p, F p ∂ν.prod ν) ≤ Q*(32*(t/2)^2) := by
    rw [integral_prod _ hF]
    have h₁ := integral_mono (hF.integral_prod_left) (heI.const_mul Q) fun j => by
      change (∫ k, R (j,k)*e j ∂ν) ≤ Q*e j
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hB₁ j) (pow_nonneg (norm_nonneg _) _)
    exact h₁.trans (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hFour hQ)
  have hGI : (∫ p, G p ∂ν.prod ν) ≤ Q*(32*(t/2)^2) := by
    rw [integral_prod_symm _ hG]
    have h₁ := integral_mono (hG.integral_prod_right) (heI.const_mul Q) fun j => by
      change (∫ k, R (k,j)*e j ∂ν) ≤ Q*e j
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hB₂ j) (pow_nonneg (norm_nonneg _) _)
    exact h₁.trans (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hFour hQ)
  change (∫ j : Γ, J j ∂L.law t) ≤ _
  rw [L.halfTime t ht]
  have hm : Measurable (fun p : Γ × Γ => p.2*p.1) := measurable_snd.mul measurable_fst
  rw [integral_map hm.aemeasurable hJ.aestronglyMeasurable]
  have hI := integral_mono hFG ((hF.const_mul 512).add (hG.const_mul (3/2))) fun p => by
    have hMove : ‖L.rotation (p.2*p.1) a-a‖ ≤
        ‖L.rotation p.1 a-a‖ + ‖L.rotation p.2 a-a‖ := by
      have heq : L.rotation (p.2*p.1) a-a =
          L.rotation p.2 (L.rotation p.1 a-a) + (L.rotation p.2 a-a) := by
        rw [L.rotation_mul,map_sub]
        abel
      rw [heq]
      simpa only [LinearIsometryEquiv.norm_map] using norm_add_le
        (L.rotation p.2 (L.rotation p.1 a-a)) (L.rotation p.2 a-a)
    have hFour := (pow_le_pow_left₀ (norm_nonneg _) hMove 4).trans
      (fourth_pow_add_bound _ _ (norm_nonneg _) (norm_nonneg _))
    change R p * e (p.2*p.1) ≤ 512*(R p*e p.1)+(3/2)*(R p*e p.2)
    have hh := mul_le_mul_of_nonneg_left hFour (hf₀ _ (hνPos (p.2*p.1)))
    change R p*e (p.2*p.1) ≤ R p*(512*e p.1+(3/2)*e p.2) at hh
    linarith only [hh]
  change (∫ p, J (p.2*p.1) ∂ν.prod ν) ≤ ∫ p, 512*F p+(3/2)*G p ∂ν.prod ν at hI
  change (∫ p, J (p.2*p.1) ∂ν.prod ν) ≤ _
  rw [integral_add (hF.const_mul 512) (hG.const_mul (3/2)),
    integral_const_mul, integral_const_mul] at hI
  have hQ' : 0 ≤ t^2*Q := by positivity
  linarith only [hI,hFI,hGI,hQ']

end YauGap.Comparison
