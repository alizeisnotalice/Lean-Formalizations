module

public import Gap.Angular.LocalRatioCutoff
public import Gap.Angular.WeakSobolevProduct
public import Gap.Angular.LocalCaccioppoli
public import Gap.Moving.RoundChain

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

/-- Dividing a weak active marker by the ambient amplitude retains
its two physical derivatives and has a dimension-free multiplier
cost. The reciprocal only needs to agree on the fixed active window. -/
theorem weak_phase_normalized_multiplier {b M B C₀ C₁ : ℝ}
    (hb : 0 < b) (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    ∃ B' C' : ℝ, 0 ≤ B' ∧ 0 ≤ C' ∧
      ∀ {n : ℕ} (hn : 0 < n) {f m : Amb n → ℝ} {dm : Amb n → Amb n}
        (hf : ContDiff ℝ ∞ f) (hm : VolumeHOne m dm) (hmB : ∀ᵐ x ∂round n, |m x| ≤ B)
        (hS : ∀ᵐ x ∂round n, m x ≠ 0 ∨ dm x ≠ 0 → b < f x ∧ |f x| ≤ M)
        {t : ℝ} (ht : 0 < t)
        (hM₀ : ∀ {Y : Amb n → ℝ}, ContDiff ℝ ∞ Y →
          (∫ x,‖dm x‖^2*Y x^2 ∂round n) ≤ C₀*(∫ x,t⁻¹*Y x^2+‖gradS Y x‖^2 ∂round n))
        (hM₁ : ∀ {Y : Amb n → ℝ}, ContDiff ℝ ∞ Y →
          (∫ x,(m x)^2*‖gradS f x‖^2*Y x^2 ∂round n) ≤
            C₁*(∫ x,t⁻¹*Y x^2+‖gradS Y x‖^2 ∂round n)),
      ∃ dξ : Amb n → Amb n,
        VolumeHOne (fun x => m x/f x) dξ ∧
        (∀ᵐ x ∂round n, |m x/f x| ≤ B') ∧
        (∀ᵐ x ∂round n, m x = f x*(m x/f x)) ∧
        (∀ᵐ x ∂round n, dm x-(m x/f x) • gradS f x = f x • dξ x) ∧
        (∀ᵐ x ∂round n, m x = 0 ∧ dm x=0 → dξ x=0) ∧
        ∀ {Y : Amb n → ℝ}, ContDiff ℝ ∞ Y →
          (∫ x,‖dξ x‖^2*Y x^2 ∂round n) ≤ C'*(∫ x,t⁻¹*Y x^2+‖gradS Y x‖^2 ∂round n) := by
  obtain ⟨ψ,hψ,-,hψf,hψd,K₀,K₁,hK₀,hK₁,hKψ,hKψ'⟩ :=
    exists_local_ratio_cutoff_jet (M := M) hb
  let P := 2*(K₀^2*C₀+K₁^2*C₁)
  refine ⟨B*K₀,P,mul_nonneg hB hK₀,by unfold P; positivity,?_⟩
  intro n hn f m dm hf hm hmB hS t ht hM₀ hM₁
  let μ := round n
  let ξ x := m x/f x
  let dξ x := ψ (f x) • dm x+(m x*deriv ψ (f x)) • gradS f x
  have hEq : (fun x => m x*(ψ ∘ f) x) =ᵐ[μ] ξ := by
    filter_upwards [hS] with x hx
    by_cases hm₀ : m x=0
    · simp [ξ,hm₀]
    · have h := hx (Or.inl hm₀)
      change m x*ψ (f x) = m x/f x
      simp only [hψf _ h.1.le h.2,div_eq_mul_inv,one_mul]
  have hGrad (x : Amb n) : gradS (ψ ∘ f) x=deriv ψ (f x) • gradS f x :=
    congrFun (round_gradient_chain (hf.differentiable (by simp)) (hψ.differentiable (by simp))) x
  have hJet : VolumeHOne ξ dξ :=
    volumeHOne_congr_ae (volumeHOne_mul_smooth hm (hψ.comp hf)) hEq
      (Eventually.of_forall fun x => by
        change ψ (f x) • dm x+m x • gradS (ψ ∘ f) x = _
        rw [hGrad,smul_smul])
  refine ⟨dξ,hJet,?_,?_,?_,?_ ,?_⟩
  · filter_upwards [hEq,hmB] with x hx hy
    change |ξ x| ≤ B*K₀
    rw [← hx,abs_mul]
    exact mul_le_mul hy (hKψ (f x)) (abs_nonneg _) hB
  · filter_upwards [hS] with x hx
    by_cases hm₀ : m x = 0
    · simp [hm₀]
    · have h := hb.trans (hx (Or.inl hm₀)).1
      field_simp [h.ne']
  · filter_upwards [hS] with x hx
    by_cases hActive : m x ≠ 0 ∨ dm x ≠ 0
    · have h := hx hActive
      have hf₀ := hb.trans h.1
      have he : f x*ψ (f x)=1 := by rw [hψf _ h.1.le h.2]; field_simp [hf₀.ne']
      have heg : f x*(m x*deriv ψ (f x)) = -(m x/f x) := by
        rw [hψd _ h.1 h.2]
        field_simp [hf₀.ne']
      change dm x-(m x/f x) • gradS f x =
        f x • (ψ (f x) • dm x+(m x*deriv ψ (f x)) • gradS f x)
      rw [smul_add,smul_smul,smul_smul,he,heg,one_smul,neg_smul,sub_eq_add_neg]
    · have h₁ : m x=0 := not_ne_iff.mp fun h => hActive (Or.inl h)
      have h₂ : dm x=0 := not_ne_iff.mp fun h => hActive (Or.inr h)
      simp [dξ,h₁,h₂]
  · exact Eventually.of_forall fun x hx => by simp [dξ,hx.1,hx.2]
  · intro Y hY
    have hYc : Continuous (fun x => Y x^2) := hY.continuous.pow 2
    obtain ⟨R,hR⟩ := norm_ae_bounded_round (round_support n) hYc.continuousOn
    have hA : Integrable (fun x => ‖dm x‖^2*Y x^2) μ :=
      (hm.2.1.integrable_norm_pow (p := 2) (by norm_num)).mul_bdd hYc.aestronglyMeasurable hR
    have hF := memLp_round_bdd_smul hm.1.aestronglyMeasurable
      (memLp_roundSupport (round_support n) (contDiff_gradS hf).continuous) hmB
    have hD : Integrable (fun x => (m x)^2*‖gradS f x‖^2) μ :=
      (hF.integrable_norm_pow (p := 2) (by norm_num)).congr (Eventually.of_forall fun x => by
        simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs])
    have hQ := hD.mul_bdd hYc.aestronglyMeasurable hR
    have hT := (hJet.2.1.integrable_norm_pow (p := 2) (by norm_num)).mul_bdd hYc.aestronglyMeasurable hR
    have hBounds (x : Amb n) :
        ‖dξ x‖^2*Y x^2 ≤ 2*K₀^2*(‖dm x‖^2*Y x^2)+
          2*K₁^2*((m x)^2*‖gradS f x‖^2*Y x^2) := by
      let z := ψ (f x) • dm x
      let w := (m x*deriv ψ (f x)) • gradS f x
      have hz : ‖z‖^2 ≤ K₀^2*‖dm x‖^2 := by
        unfold z
        rw [norm_smul,mul_pow,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hKψ (f x)) 2) (sq_nonneg _)
      have hw : ‖w‖^2 ≤ K₁^2*((m x)^2*‖gradS f x‖^2) := by
        simp only [w,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
        rw [show (m x)^2*(deriv ψ (f x))^2*‖gradS f x‖^2 =
          (deriv ψ (f x))^2*((m x)^2*‖gradS f x‖^2) by ring,← sq_abs (deriv ψ (f x))]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hKψ' (f x)) 2) (by positivity)
      have hzt := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2
      have hzw : ‖z+w‖^2 ≤ 2*(K₀^2*‖dm x‖^2+K₁^2*((m x)^2*‖gradS f x‖^2)) := by
        nlinarith only [hzt,hz,hw,sq_nonneg (‖z‖-‖w‖)]
      exact (mul_le_mul_of_nonneg_right hzw (sq_nonneg (Y x))).trans_eq (by ring)
    have hI := integral_mono hT ((hA.const_mul (2*K₀^2)).add (hQ.const_mul (2*K₁^2))) hBounds
    change (∫ x,‖dξ x‖^2*Y x^2 ∂μ) ≤ ∫ x,2*K₀^2*(‖dm x‖^2*Y x^2)+
      2*K₁^2*((m x)^2*‖gradS f x‖^2*Y x^2) ∂μ at hI
    rw [integral_add (hA.const_mul _) (hQ.const_mul _),integral_const_mul,integral_const_mul] at hI
    exact hI.trans ((add_le_add (mul_le_mul_of_nonneg_left (hM₀ hY) (by positivity))
      (mul_le_mul_of_nonneg_left (hM₁ hY) (by positivity))).trans_eq (by unfold P; ring))

end YauGap.Endpoint
