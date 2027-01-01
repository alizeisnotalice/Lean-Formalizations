module
public import Gap.Recovery.ActualExceptionalHeat
public import Gap.Endpoint.DefectCutoffTrace

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

/-- Genuine P23 small mass trace. The bounded positive heat primitive
of rho F²/s gives the original factor s times the scalar (1,t) heat
cost, not an uncontrolled use of a density supremum. -/
theorem actual_phase_scalar_mass_trace {n : ℕ} (hn : 0<n)
    {ρ g : Amb n→ℝ} {A : Amb n→End n} (pair : SmoothPair ρ A)
    (hg : ContDiff ℝ ∞ g) {a s t B : ℝ} (ha : 0<a) (hs : 0<s) (ht : 0<t) (hB : 0≤B)
    (F : RoundDomain n) (hF : ∀ᵐ x ∂round n,roundH2Value F x∈Icc 0 1)
    {χ : ℝ→ℝ} (hχ : Continuous χ) (hχB : ∀ y,χ y∈Icc 0 1) (hχ₀ : ∀ y≤a,χ y=0)
    (hHeat : ∀ᵐ x ∂round n,positiveHeatPrimitive n t (fun y=>ρ y*(roundH2Value F y)^2/s) x≤ENNReal.ofReal B) :
    (∫ x,(weakProfile F χ x)^2*(g x)^2 ∂weighted ρ)≤
      ((a^2)⁻¹*B/(1-Real.exp (-1)))*(s*roundScalarHeatCost t g) := by
  let vol := round n
  let w := roundH2Value F
  let U x := ρ x*(w x)^2/s
  have hρ₀ : ∀ᵐ x ∂vol,0≤ρ x := (round_support n).mono fun x hx=>(pair.2.2.2 x hx).1.le
  have hρi : Integrable ρ vol := (memLp_roundSupport (round_support n) pair.1.continuous).integrable (by norm_num)
  have hU : Integrable U vol := by
    apply (hρi.mul_bdd ((Lp.aestronglyMeasurable w).pow 2) (c := 1) ?_).div_const s
    filter_upwards [hF] with x hx
    change ‖(w x)^2‖≤1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ hx.1 hx.2
  have hU₀ : ∀ᵐ x ∂vol,0≤U x := hρ₀.mono fun x hx=>div_nonneg (mul_nonneg hx (sq_nonneg _)) hs.le
  have hTrace := round_positive_trace_integrable hn hU hU₀ hg ht hB hHeat
  have hgI : Integrable (fun x=>(g x)^2) vol :=
    (isotropic_round_stress hn).integrable (hg.continuous.pow 2)
  have hdI : Integrable (fun x=>‖gradS g x‖^2) vol :=
    (isotropic_round_stress hn).integrable ((contDiff_gradS hg).continuous.norm.pow 2)
  rw [integral_add (hgI.const_mul t⁻¹) hdI,integral_const_mul] at hTrace
  change _≤(B/(1-Real.exp (-1)))*roundScalarHeatCost t g at hTrace
  have hM : Integrable (fun x=>ρ x*(χ (w x))^2) vol := by
    apply hρi.mul_bdd ((hχ.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)).pow 2) (c:=1)
    exact ae_of_all _ fun x=>by
      change ‖(χ (w x))^2‖≤1
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (hχB _).1 (hχB _).2
  obtain ⟨M,hMb⟩ := norm_ae_bounded_round (round_support n) (hg.continuous.pow 2).continuousOn
  have hi := hM.mul_bdd (hg.continuous.pow 2).aestronglyMeasurable hMb
  have hi' := hU.mul_bdd (hg.continuous.pow 2).aestronglyMeasurable hMb
  have hc : 0≤s*(a^2)⁻¹ := mul_nonneg hs.le (inv_nonneg.mpr (sq_nonneg _))
  calc
    _ = ∫ x,(ρ x*(χ (w x))^2)*(g x)^2 ∂vol := by
      rw [weighted_integral_eq_mul pair]
      apply integral_congr_ae
      exact ae_of_all _ fun x=>by change ρ x*((χ (w x))^2*(g x)^2)=_;ring
    _ ≤ s*(a^2)⁻¹*(∫ x,U x*(g x)^2 ∂vol) := by
      rw [← integral_const_mul]
      refine integral_mono_ae hi (hi'.const_mul _) ?_
      filter_upwards [hρ₀] with x hx
      have hC : (χ (w x))^2≤(a^2)⁻¹*(w x)^2 := by
        by_cases hZ : χ (w x)=0
        · rw [hZ,zero_pow (by norm_num : 2≠0)]; positivity
        · have hw : a≤w x := le_of_lt (lt_of_not_ge fun hw=>hZ (hχ₀ _ hw))
          have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hw 2) (inv_nonneg.mpr (sq_nonneg a))
          rw [inv_mul_cancel₀ (pow_ne_zero _ ha.ne')] at h₁
          exact (pow_le_one₀ (hχB _).1 (hχB _).2).trans h₁
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hx) (sq_nonneg _)).trans_eq
        (by unfold U;field_simp [hs.ne'])
    _ ≤ _ := (mul_le_mul_of_nonneg_left hTrace hc).trans_eq (by ring)

end YauGap.Recovery
