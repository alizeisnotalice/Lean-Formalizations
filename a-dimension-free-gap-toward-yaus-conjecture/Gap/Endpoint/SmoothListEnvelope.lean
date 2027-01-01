module

public import Gap.Endpoint.ClippingListEnergy
public import Gap.Moving.RoundChain

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Geometry Moving Selection InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {ι : Type*}

/-- Smooth positive regularization of the length of the entire list of
clipping errors. -/
def smoothListEnvelope (I : Finset ι) (ε : ℝ) (f : ι → Amb n → ℝ) (x : Amb n) : ℝ :=
  Real.sqrt ((∑ i ∈ I, (f i x)^2)+ε^2)

theorem smoothListEnvelope_smooth (I : Finset ι) (f : ι → Amb n → ℝ)
    (hf : ∀ i ∈ I, ContDiff ℝ ∞ (f i)) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (smoothListEnvelope I ε f) := by
  have hSum : ContDiff ℝ ∞ (fun x : Amb n => ∑ i ∈ I, (f i x)^2) :=
    ContDiff.sum (fun i hi => (hf i hi).pow 2)
  exact (hSum.add contDiff_const).sqrt (fun x =>
    (add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun i _ => sq_nonneg (f i x))) (sq_pos_of_pos hε)).ne')

theorem smoothListEnvelope_pos (I : Finset ι) (f : ι → Amb n → ℝ) {ε : ℝ} (hε : 0 < ε) (x : Amb n) :
    0 < smoothListEnvelope I ε f x :=
  Real.sqrt_pos_of_pos (add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun i _ => sq_nonneg (f i x))) (sq_pos_of_pos hε))

theorem smoothListEnvelope_ambient_gradient (I : Finset ι) (f : ι → Amb n → ℝ)
    (hf : ∀ i ∈ I, ContDiff ℝ ∞ (f i)) {ε : ℝ} (hε : 0 < ε) (x : Amb n) :
    gradient (smoothListEnvelope I ε f) x = ∑ i ∈ I,
      (f i x/smoothListEnvelope I ε f x) • gradient (f i) x := by
  let q x := (∑ i ∈ I, (f i x)^2)+ε^2
  let H := smoothListEnvelope I ε f
  have hquad : HasFDerivAt q (∑ i ∈ I, (2*f i x) • fderiv ℝ (f i) x) x := by
    have hh := (HasFDerivAt.fun_sum (u := I) (fun i hi =>
      ((hf i hi).differentiable (by simp) x).hasFDerivAt.pow 2)).add_const (ε^2)
    simpa only [q,Nat.cast_ofNat,show 2-1=1 by decide,pow_one,two_nsmul,two_mul] using hh
  have hD := (hquad.sqrt (by
    change (∑ i ∈ I, (f i x)^2)+ε^2 ≠ 0
    exact (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_pos_of_pos hε)).ne')).fderiv
  change fderiv ℝ H x = (1/(2*H x)) • (∑ i ∈ I, (2*f i x) • fderiv ℝ (f i) x) at hD
  change (toDual ℝ (Amb n)).symm (fderiv ℝ H x) = _
  rw [hD,Finset.smul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_smul,map_smul]
  have he : (1/(2*H x))*(2*f i x) = f i x/H x := by field_simp
  rw [he]
  rfl

theorem smoothListEnvelope_round_gradient (I : Finset ι) (f : ι → Amb n → ℝ)
    (hf : ∀ i ∈ I, ContDiff ℝ ∞ (f i)) {ε : ℝ} (hε : 0 < ε) (x : Amb n) :
    gradS (smoothListEnvelope I ε f) x = ∑ i ∈ I,
      (f i x/smoothListEnvelope I ε f x) • gradS (f i) x := by
  simp only [gradS,smoothListEnvelope_ambient_gradient I f hf hε,map_sum,map_smul]

theorem smoothListEnvelope_weights_sq_le (I : Finset ι) (f : ι → Amb n → ℝ)
    {ε : ℝ} (hε : 0 < ε) (x : Amb n) :
    (∑ i ∈ I, (f i x/smoothListEnvelope I ε f x)^2) ≤ 1 := by
  simp_rw [div_pow]
  rw [← Finset.sum_div]
  rw [div_le_one₀ (sq_pos_of_pos (smoothListEnvelope_pos I f hε x)),smoothListEnvelope,
    Real.sq_sqrt (add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _))]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The regularized error length gains only ε² in its form norm.
This lets (5.6) test all error coordinates at once. -/
theorem smoothListEnvelope_form (hn : 0 < n) (h : SmoothPair ρ A)
    (I : Finset ι) (f : ι → Amb n → ℝ) (hf : ∀ i ∈ I, ContDiff ℝ ∞ (f i))
    {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) :
    (smoothFormNorm n ρ A s (smoothListEnvelope I ε f))^2 ≤
      (∑ i ∈ I, (smoothFormNorm n ρ A s (f i))^2)+ε^2 := by
  let τ := weighted ρ
  let _ := h.2.2.1.1
  let H := smoothListEnvelope I ε f
  let c x i := f i x/H x
  have hH := smoothListEnvelope_smooth I f hf hε
  have hi₁ {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) : Integrable (fun x => g x^2) τ :=
    h.2.2.1.integrable (hg.continuous.pow 2)
  have hi₂ {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) :
      Integrable (fun x => ⟪A x (gradient g x),gradient g x⟫_ℝ) τ :=
    h.2.2.1.integrable ((h.2.1.continuous.clm_apply (contDiff_gradient hg).continuous).inner
      (contDiff_gradient hg).continuous)
  have hi₃ {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) :
      Integrable (fun x => ‖gradS g x‖^2) (round n) :=
    (isotropic_round_stress hn).integrable ((contDiff_gradS hg).continuous.norm.pow 2)
  have hMass : massSq τ H = (∑ i ∈ I, massSq τ (f i))+ε^2 := by
    calc
      _ = ∫ x, (∑ i ∈ I, (f i x)^2)+ε^2 ∂τ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => Real.sq_sqrt
          (add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _))
      _ = _ := by
        have hF := integrable_finsetSum I (fun i hi => hi₁ (hf i hi))
        rw [show (∫ x, (∑ i ∈ I, (f i x)^2)+ε^2 ∂τ) =
          (∫ x, ∑ i ∈ I, (f i x)^2 ∂τ)+(∫ _ : Amb n, ε^2 ∂τ) by
          simpa only [Finset.sum_apply,Pi.add_apply] using integral_add hF (integrable_const (ε^2))]
        rw [integral_finsetSum I (fun i hi => hi₁ (hf i hi)),integral_const,probReal_univ,one_smul]
        rfl
  have hEn : energy τ A H ≤ ∑ i ∈ I, energy τ A (f i) := by
    unfold energy
    rw [← integral_finsetSum I (fun i hi => hi₂ (hf i hi))]
    apply integral_mono_ae (hi₂ hH) (integrable_finsetSum I (fun i hi => hi₂ (hf i hi)))
    filter_upwards [h.2.2.1.2.2.2.1] with x hx
    change ⟪A x (gradient H x),gradient H x⟫_ℝ ≤ ∑ i ∈ I, ⟪A x (gradient (f i) x),gradient (f i) x⟫_ℝ
    rw [smoothListEnvelope_ambient_gradient I f hf hε]
    exact (stress_weighted_sum_square hx I (c x) (fun i => gradient (f i) x)).trans
      (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => hx.2.2.1 _)
        (smoothListEnvelope_weights_sq_le I f hε x))
  have hGrad : roundGradSq n H ≤ ∑ i ∈ I, roundGradSq n (f i) := by
    unfold roundGradSq
    rw [← integral_finsetSum I (fun i hi => hi₃ (hf i hi))]
    apply integral_mono (hi₃ hH) (integrable_finsetSum I (fun i hi => hi₃ (hf i hi)))
    intro x
    change ‖gradS H x‖^2 ≤ ∑ i ∈ I, ‖gradS (f i) x‖^2
    rw [smoothListEnvelope_round_gradient I f hf hε]
    exact (round_weighted_sum_square I (c x) (fun i => gradS (f i) x)).trans
      (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (smoothListEnvelope_weights_sq_le I f hε x))
  have hSq (g : Amb n → ℝ) :
      (smoothFormNorm n ρ A s g)^2 = massSq τ g+energy τ A g+s*roundGradSq n g :=
    Real.sq_sqrt (add_nonneg (add_nonneg (massSq_nonneg _ _) (h.2.2.1.energy_nonneg _))
      (mul_nonneg hs (integral_nonneg fun _ => sq_nonneg _)))
  change (smoothFormNorm n ρ A s H)^2 ≤ _
  simp_rw [hSq,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [hMass,hEn,mul_le_mul_of_nonneg_left hGrad hs]

end YauGap.Endpoint
