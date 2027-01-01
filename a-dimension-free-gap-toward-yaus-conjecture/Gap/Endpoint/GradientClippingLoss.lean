module

public import Gap.Endpoint.GraphEnvelopeClipping
public import Gap.Selection.PotentialCappedLimit

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection InnerProductSpace
open scoped ContDiff ENNReal Topology InnerProductSpace

variable {n : ℕ} {ρ a : Amb n → ℝ} {A : Amb n → End n} {ι : Type*}

/-- The (5.6) exceptional set for the entire finite list. Outside it each
actual error value is small relative to the common response. -/
theorem graphList_gradient_exception (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s C e η : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C) (he : 0 ≤ e) (hη : 0 < η)
    (ha : ContDiff ℝ ∞ a) (I : Finset ι) (u : ι → RoundDomain n)
    (hClip : ∀ H : Amb n → ℝ, ContDiff ℝ ∞ H →
      clipRegionBudget n ρ A s a H ≤ C*smoothFormNorm n ρ A s H +
        e*(1+smoothFormNorm n ρ A s H)) :
    ∃ S : Set (Amb n), MeasurableSet S ∧
      (∀ᵐ x ∂weighted ρ, x ∉ S → ∀ i ∈ I, |weightedH2Value p (u i) x| ≤ η*|a x|) ∧
      let G := Real.sqrt (∑ i ∈ I, (graphClipNorm p h s (u i))^2)/η
      responseGradientLaw ρ A s a S ≤ ENNReal.ofReal (C*G+e*(1+G)) := by
  let V := weightedH2Value p
  let v i := η⁻¹ • u i
  let H x := Real.sqrt (∑ i ∈ I, (V (v i) x)^2)
  let S := {x | |a x| ≤ H x}
  have hv : Measurable H := (Finset.measurable_sum I (fun i _ =>
    (Lp.stronglyMeasurable (V (v i))).measurable.pow_const 2)).sqrt
  have hS : MeasurableSet S := measurableSet_le ha.continuous.abs.measurable hv
  refine ⟨S,hS,?_,?_⟩
  · have hEq : ∀ᵐ x ∂weighted ρ, ∀ i ∈ I, V (v i) x = η⁻¹*V (u i) x :=
      (ae_ball_iff I.finite_toSet.countable).mpr (fun i _ => by
        have ht := Lp.coeFn_smul (η⁻¹) (V (u i))
        exact ht.mono (fun x hx => by simpa only [v,map_smul,Pi.smul_apply,smul_eq_mul] using hx))
    filter_upwards [hEq] with x hx hNot i hi
    have hBound : |V (v i) x| ≤ H x := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => (V (v j) x)^2)
        (fun _ _ => sq_nonneg _) hi)
    have hxa : H x < |a x| := lt_of_not_ge hNot
    have hh := hBound.trans hxa.le
    rw [hx i hi,abs_mul,abs_of_nonneg (inv_nonneg.mpr hη.le),← div_eq_inv_mul] at hh
    exact (div_le_iff₀ hη).mp hh |>.trans_eq (mul_comm _ _)
  · have hBound := graphEnvelope_clipping hn p h hs hC he ha I v hClip
    dsimp only at hBound ⊢
    convert hBound using 2
    let K i := graphClipNorm p h s (u i)
    have hK (i : ι) : (graphClipNorm p h s (v i))^2 = (η⁻¹)^2*(K i)^2 := by
      dsimp only [v]
      rw [graphClipNorm_smul,abs_of_nonneg (inv_nonneg.mpr hη.le),mul_pow]
    have hNorm : Real.sqrt (∑ i ∈ I, (graphClipNorm p h s (v i))^2) =
        Real.sqrt (∑ i ∈ I, (K i)^2)/η := by
      simp_rw [hK]
      rw [← Finset.mul_sum,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr hη.le),div_eq_inv_mul]
    rw [hNorm]

/-- The original selection gives (5.6) for all smooth envelope tests of
each late input, with a nonnegative defect coefficient tending to zero. -/
theorem selected_smooth_gradient_clipping (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) :
    ∃ C ≥ 0, ∃ e : ℕ → ℝ, (∀ i, 0 ≤ e i) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∀ H : Amb (I i).dim → ℝ, ContDiff ℝ ∞ H →
        clipRegionBudget (I i).dim (I i).ρ (I i).A (r.s i) (r.a i) H ≤
          C*smoothFormNorm (I i).dim (I i).ρ (I i).A (r.s i) H +
            e i*(1+smoothFormNorm (I i).dim (I i).ρ (I i).A (r.s i) H) := by
  obtain ⟨C,hC,e,he,hE⟩ := selected_clipping_energy I r
  let ε i := max 0 (e i)
  have he' : Tendsto ε atTop (𝓝 0) := by
    simpa only [max_self] using ((tendsto_const_nhds (x := (0:ℝ))).max he)
  refine ⟨5*C,by positivity,ε,fun _ => le_max_left _ _,he',?_⟩
  filter_upwards [hE] with i hi
  intro H hH
  have hh := hi H (gradS H) (volumeHOne_of_smooth hH)
  have heq : sobolevFormNorm (I i).dim (I i).ρ (I i).A (r.s i) H (gradS H) =
      smoothFormNorm (I i).dim (I i).ρ (I i).A (r.s i) H := by
    unfold sobolevFormNorm smoothFormNorm roundGradSq
    rw [show (∫ x, ⟪(I i).A x (gradS H x),gradS H x⟫_ℝ ∂weighted (I i).ρ) =
        energy (weighted (I i).ρ) (I i).A H from integral_congr_ae
        ((I i).pair.2.2.1.2.2.2.1.mono fun _ hx => gradS_pair_eq_ambient hx)]
  rw [heq] at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (add_nonneg zero_le_one (Real.sqrt_nonneg _))))

end YauGap.Endpoint
