module

public import Gap.Angular.MaskDefectSum
public import Gap.Angular.MaskResponseBudget
public import Gap.Angular.SelectedMajorant

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public section

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem smooth_dyadic_volume_mass_gap (hn : 0 < n) (h : SmoothPair ρ A)
    {s : ℝ} (hs : 0 < s) {χ : ℝ → ℝ} {L : NNReal} (hχ : ContDiff ℝ ∞ χ)
    (hL : LipschitzWith L χ) (hsupp : ∀ u, 2 < |u| → χ u = 0) (hc : ∀ u, |χ u| ≤ 1)
    {j : ℕ} (hj : 0 < j) (S : Finset ℤ) {a b : Amb n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hX : ∀ x, ‖x‖ = Real.sqrt n → Xop s ρ a x = b x) :
    let τ := weighted ρ
    let z l := amplitudeMask χ j l ∘ a
    let D := 5*(L : ℝ)^2/(j*(Real.log 2)^2)
    (∑ l ∈ S, (s*roundGradSq n (z l) - massSq τ (z l))) ≤
      (4*(j : ℝ)+1)*Real.sqrt (massSq τ a)*Real.sqrt (massSq τ (b-a)) +
        D*(s*roundGradSq n a) := by
  let τ := weighted ρ
  let z l := amplitudeMask χ j l ∘ a
  let f := amplitudeMaskAggregate χ j S ∘ a
  let D := 5*(L : ℝ)^2/(j*(Real.log 2)^2)
  let K := 4*(j : ℝ)+1
  have hK : 0 ≤ K := by unfold K; positivity
  have hf : ContDiff ℝ ∞ f := (amplitudeMaskAggregate_smooth hχ hsupp hj S).comp ha
  have hE := mul_le_mul_of_nonneg_left (smooth_dyadic_volume_energy_le hn hχ hL hsupp hj S ha) hs.le
  change s*(∑ l ∈ S, roundGradSq n (z l)) ≤
    s*((∫ x, ⟪gradS a x,gradS f x⟫_ℝ ∂round n) + D*roundGradSq n a) at hE
  have hM : (∑ l ∈ S, massSq τ (z l)) = ∫ x, a x*f x ∂τ :=
    smooth_dyadic_mask_mass_sum h hχ hsupp hj S ha
  have hF := maskAggregate_mass_sq_bound h hχ hsupp hc hj S ha
  have hF' := Real.sqrt_le_sqrt hF
  change Real.sqrt (massSq τ f) ≤ Real.sqrt (K^2*massSq τ a) at hF'
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hK] at hF'
  have hPair := stress_integral_mul_abs_le h.2.2.1 (hb.sub ha).continuous hf.continuous
  have hB : Integrable (fun x ↦ b x*f x) τ := h.2.2.1.integrable (hb.continuous.mul hf.continuous)
  have hA : Integrable (fun x ↦ a x*f x) τ := h.2.2.1.integrable (ha.continuous.mul hf.continuous)
  have hDiff : (∫ x, b x*f x ∂τ) - ∫ x, a x*f x ∂τ =
      ∫ x, (b-a) x*f x ∂τ := by
    rw [← integral_sub hB hA]
    simp only [Pi.sub_apply,sub_mul]
  have hTest := clip_ambientLaplacian_test hn h ha hf hX
  rw [mul_add,hTest] at hE
  have hC := (le_abs_self _).trans
    (hPair.trans (mul_le_mul_of_nonneg_left hF' (Real.sqrt_nonneg _)))
  change (∑ l ∈ S, (s*roundGradSq n (z l) - massSq τ (z l))) ≤
    K*Real.sqrt (massSq τ a)*Real.sqrt (massSq τ (b-a)) + D*(s*roundGradSq n a)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hM]
  calc
    _ ≤ ((∫ x, b x*f x ∂τ) + s*(D*roundGradSq n a)) - ∫ x, a x*f x ∂τ :=
      sub_le_sub_right hE _
    _ = (∫ x, (b-a) x*f x ∂τ) + D*(s*roundGradSq n a) := by rw [← hDiff]; ring
    _ ≤ K*Real.sqrt (massSq τ a)*Real.sqrt (massSq τ (b-a)) + D*(s*roundGradSq n a) := by
      apply add_le_add_left
      exact hC.trans_eq (by change Real.sqrt (massSq τ (b-a))*_ = _; ring)

theorem dyadic_resolvent_twisted_pairing (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) {χ : ℝ → ℝ} {L : NNReal}
    (hχ : ContDiff ℝ ∞ χ) (hL : LipschitzWith L χ) (hsupp : ∀ u, 2 < |u| → χ u = 0)
    (hc : ∀ u, |χ u| ≤ 1) {j : ℕ} (hj : 0 < j) (S : Finset ℤ)
    (a b aS : Lp ℝ 2 (weighted ρ)) (z : ℤ → Lp ℝ 2 (weighted ρ))
    (hZ : ∀ l, z l =ᵐ[weighted ρ] fun x ↦ amplitudeMask χ j l (a x))
    (hA : aS =ᵐ[weighted ρ] fun x ↦ amplitudeMaskAggregate χ j S (a x))
    (hP : weightedPhysicalResolvent hn p h.1.continuous hs (a+b) = a) :
    let P := weightedPhysicalResolvent hn p h.1.continuous hs
    let D := 5*(L : ℝ)^2/(j*(Real.log 2)^2)
    (∑ l ∈ S, ⟪z l,(2 : ℝ) • P (z l) - z l⟫_ℝ) ≤
      (4*(j : ℝ)+1)*‖a‖*‖a-b‖ + 32*D*‖a‖^2 := by
  let P := weightedPhysicalResolvent hn p h.1.continuous hs
  let D := 5*(L : ℝ)^2/(j*(Real.log 2)^2)
  let K := 4*(j : ℝ)+1
  have hP' : (2 : ℝ) • P a - a = P (a-b) := by
    change P (a+b) = a at hP
    rw [map_add] at hP
    rw [map_sub]
    calc
      _ = (2 : ℝ) • P a - (P a + P b) := congrArg (fun u ↦ (2 : ℝ) • P a - u) hP.symm
      _ = _ := by module
  have hNorm := amplitudeMaskAggregate_norm_le a aS hsupp hc hj S hA
  have hCS := (real_inner_le_norm aS (P (a-b))).trans
    ((mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (weightedPhysicalResolvent_mass_contract hn p h hs _)
        (mul_nonneg (show 0 ≤ K by unfold K; positivity) (norm_nonneg _))))
  have hMass := amplitudeMasks_mass_pairing a aS z S hA hZ
  have hMarkov := (actual_dyadic_markov_pairing hn p h hs hχ hL hsupp hj S a z aS hZ hA).1
  have hApprox :
      (∑ l ∈ S, ⟪z l,P (z l)⟫_ℝ) - ⟪aS,P a⟫_ℝ ≤ 16*D*‖a‖^2 :=
    ((le_abs_self _).trans hMarkov).trans_eq (by unfold D; ring)
  change (∑ l ∈ S, ⟪z l,(2 : ℝ) • P (z l) - z l⟫_ℝ) ≤ _
  simp only [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    Finset.sum_sub_distrib,← Finset.mul_sum,hMass]
  have hTwist : 2*⟪aS,P a⟫_ℝ - ⟪aS,a⟫_ℝ = ⟪aS,P (a-b)⟫_ℝ := by
    rw [← hP',inner_sub_right,real_inner_smul_right]
  linarith only [hApprox,hTwist,hCS]

theorem smooth_dyadic_resolvent_gap_sum (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) {χ : ℝ → ℝ} {L : NNReal}
    (hχ : ContDiff ℝ ∞ χ) (hL : LipschitzWith L χ) (hsupp : ∀ u, 2 < |u| → χ u = 0)
    (hc : ∀ u, |χ u| ≤ 1) {j : ℕ} (hj : 0 < j) (S : Finset ℤ)
    {a b : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hX : ∀ x, ‖x‖ = Real.sqrt n → Xop s ρ a x = b x) :
    let τ := weighted ρ
    let z := fun l ↦ amplitudeMaskGraph hχ hsupp hj l ha
    let P := graphPhysicalP hn p h.1.continuous hs
    let w := fun l ↦ (2 : ℝ) • P (z l)-z l
    let V := weightedH2Value p
    let G : RoundDomain n →L[ℝ] Lp (Amb n) 2 (round n) := roundH2Gradient
    let D := 5*(L : ℝ)^2/(j*(Real.log 2)^2)
    (∑ l ∈ S, (‖V (w l)‖^2+s*‖G (w l)‖^2)) ≤
      3*((4*(j : ℝ)+1)*Real.sqrt (massSq τ a)*Real.sqrt (massSq τ (b-a))) +
        D*(s*roundGradSq n a + 64*massSq τ a) := by
  let τ := weighted ρ
  let f := amplitudeMaskAggregate χ j S ∘ a
  let φ l := amplitudeMask χ j l ∘ a
  let z := fun l ↦ amplitudeMaskGraph hχ hsupp hj l ha
  let P := graphPhysicalP hn p h.1.continuous hs
  let P₀ := weightedPhysicalResolvent hn p h.1.continuous hs
  let w := fun l ↦ (2 : ℝ) • P (z l)-z l
  let V := weightedH2Value p
  let X := weightedH2X p h.1.continuous s
  let G : RoundDomain n →L[ℝ] Lp (Amb n) 2 (round n) := roundH2Gradient
  let D := 5*(L : ℝ)^2/(j*(Real.log 2)^2)
  let K := 4*(j : ℝ)+1
  have hφ (l : ℤ) : ContDiff ℝ ∞ (φ l) := (amplitudeMask_smooth hχ hsupp hj l).comp ha
  have hf : ContDiff ℝ ∞ f := (amplitudeMaskAggregate_smooth hχ hsupp hj S).comp ha
  let ag := smoothGraphMap n ⟨a,ha⟩
  let bg := smoothGraphMap n ⟨b,hb⟩
  let fg := smoothGraphMap n ⟨f,hf⟩
  have hVa : V ag =ᵐ[τ] a := weightedH2Value_smooth_ae p ha
  have hVb : V bg =ᵐ[τ] b := weightedH2Value_smooth_ae p hb
  have hVf : V fg =ᵐ[τ] f := weightedH2Value_smooth_ae p hf
  have hVz (l : ℤ) : V (z l) =ᵐ[τ] φ l := weightedH2Value_smooth_ae p (hφ l)
  have hLf : V fg =ᵐ[τ] fun x ↦ amplitudeMaskAggregate χ j S (V ag x) := by
    filter_upwards [hVf,hVa] with x h₁ h₂
    rw [h₁,h₂]
    rfl
  have hLz (l : ℤ) : V (z l) =ᵐ[τ] fun x ↦ amplitudeMask χ j l (V ag x) := by
    filter_upwards [hVz l,hVa] with x h₁ h₂
    rw [h₁,h₂]
    rfl
  let R := weightedGraphShift hn p h.1.continuous hs
  have hR : R ag = V ag + V bg := by
    rw [weightedGraphShift_apply hn p h.1.continuous hs ag]
    exact congrArg (V ag + ·) (roundGraph_X_next_of_smooth p h s ha hb hX)
  have hP : P₀ (V ag+V bg) = V ag := by
    rw [← hR]
    change V (R.symm (R ag)) = V ag
    rw [R.symm_apply_apply]
  have hp := dyadic_resolvent_twisted_pairing hn p h hs hχ hL hsupp hc hj S
    (V ag) (V bg) (V fg) (fun l ↦ V (z l)) hLz hLf hP
  have hVaSq : ‖V ag‖^2 = massSq τ a := smooth_graph_mass p ⟨a,ha⟩
  have hDiffSq : ‖V ag-V bg‖^2 = massSq τ (b-a) := by
    have hDiff : V ag-V bg =ᵐ[τ] a-b := by
      filter_upwards [Lp.coeFn_sub (V ag) (V bg),hVa,hVb] with x h₁ h₂ h₃
      simp only [h₁,Pi.sub_apply,h₂,h₃]
    have hg := lp_norm_sq_eq_of_ae _ _ hDiff
    simp only [Real.norm_eq_abs,sq_abs,Pi.sub_apply,massSq] at hg ⊢
    convert hg using 1
    congr 1
    ext x
    ring
  have hNormA : ‖V ag‖ = Real.sqrt (massSq τ a) := by
    rw [← hVaSq,Real.sqrt_sq (norm_nonneg _)]
  have hNormD : ‖V ag-V bg‖ = Real.sqrt (massSq τ (b-a)) := by
    rw [← hDiffSq,Real.sqrt_sq (norm_nonneg _)]
  have hTwist : (∑ l ∈ S, ⟪V (z l),V (w l)⟫_ℝ) ≤
      K*Real.sqrt (massSq τ a)*Real.sqrt (massSq τ (b-a)) + 32*D*massSq τ a := by
    change (∑ l ∈ S, ⟪V (z l),(2 : ℝ) • P₀ (V (z l))-V (z l)⟫_ℝ) ≤ _ at hp
    rw [hVaSq,hNormA,hNormD] at hp
    simp only [w,map_sub,map_smul]
    exact hp
  have hSmooth : ∀ (l : ℤ), ⟪V (z l),X (z l)⟫_ℝ - ‖V (z l)‖^2 =
      s*roundGradSq n (φ l)-massSq τ (φ l) := by
    intro l
    have hGrad : G (z l) =ᵐ[round n] gradS (φ l) :=
      (memLp_roundSupport (round_support n) (contDiff_gradS (hφ l)).continuous).coeFn_toLp
    have hGradSq : ‖G (z l)‖^2 = roundGradSq n (φ l) := lp_norm_sq_eq_of_ae _ _ hGrad
    have hMass : ‖V (z l)‖^2 = massSq τ (φ l) := smooth_graph_mass p ⟨φ l,hφ l⟩
    rw [weighted_graph_green hn h p s,real_inner_self_eq_norm_sq,hGradSq,hMass]
  have hTest := smooth_dyadic_volume_mass_gap hn h hs hχ hL hsupp hc hj S ha hb hX
  change (∑ l ∈ S, (‖V (w l)‖^2+s*‖G (w l)‖^2)) ≤ _
  calc
    _ = ∑ l ∈ S, ((s*roundGradSq n (φ l)-massSq τ (φ l)) + 2*⟪V (z l),V (w l)⟫_ℝ) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [← hSmooth]
      exact weighted_maskResponse_resolventGap hn p h hs (z l)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      linarith only [hTest,hTwist]

end YauGap.Selection
