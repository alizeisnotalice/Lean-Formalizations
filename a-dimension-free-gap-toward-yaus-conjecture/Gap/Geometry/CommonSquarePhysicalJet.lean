module

public import Gap.Geometry.CommonCutoffM18Inputs
public import Gap.Geometry.CommonCutoffRootIntegrable

/-! # The original square cutoff shares the true common scale and its Borel jet -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

theorem commonScaleFactor_sq (S : CommonPhysicalSources hn p pair s ι)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {t : ℝ} (x : Amb n) :
    commonScaleFactor S (f^2) t x = (commonScaleFactor S f t x)^2 ∧
    commonScaleFactorGrad S (f^2) t x = (2*commonScaleFactor S f t x) • commonScaleFactorGrad S f t x := by
  refine ⟨rfl,?_⟩
  by_cases ht : t ∈ Ioc 0 S.U
  · unfold commonScaleFactorGrad commonScaleFactor
    rw [ite_eq_left ht,ite_eq_left ht]
    have h := (((hf.differentiable (by simp)) (S.scale t x/s)).hasDerivAt.pow 2).deriv
    change deriv (f^2) (S.scale t x/s) = _ at h
    rw [h,smul_smul]
    simp only [Nat.cast_ofNat,show (2 : ℕ)-1=1 by norm_num,pow_one,smul_smul,mul_assoc]
  · unfold commonScaleFactorGrad
    rw [ite_eq_right ht,ite_eq_right ht,smul_zero]

set_option maxHeartbeats 1050000 in
theorem actual_common_square_physical_jet (B : Transport.Range S c C T)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hFcomp : HasCompactSupport f)
    (hF : ∀ r, |f r| ≤ 1) (hSupp : ∀ r ∉ Icc c C, f r = 0) :
    let α := commonScaleFactor S f
    let D := commonScaleFactorGrad S f
    ∃ (g : ℝ → Amb n → ℝ) (d : ℝ → Amb n → Amb n),
      Measurable (Function.uncurry g) ∧ Measurable (Function.uncurry d) ∧
      (∀ t ∈ Ioc 0 T, VolumeHOne (g t) (d t)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x, x ∉ centralBand c C s S.scale t → g t x = 0 ∧ d t x = 0) ∧
      (∀ t ∈ Ioc 0 T, g t =ᵐ[weighted ρ] (fun x => S.weight x*(α t x)^2)) ∧
      (∀ t ∈ Ioc 0 T, d t =ᵐ[weighted ρ] (fun x => (α t x)^2 • Transport.commonGradient S x+
          S.weight x • ((2*α t x) • D t x))) ∧
      (∀ t ∈ Ioc 0 T, ∀ᵐ x ∂weighted ρ, S.weight x = 0 → g t x = 0 ∧ d t x = 0) := by
  intro α D
  have hF₂ (r : ℝ) : |(f^2) r| ≤ 1 := by
    change |(f r)^2| ≤ 1
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hF _) 2
  have hS : ∀ r ∉ Icc c C, (f^2) r = 0 := fun r hr => by change f r^2 = 0; simp [hSupp r hr]
  have hC : HasCompactSupport (f^2) := by
    rw [pow_two]
    exact hFcomp.mul_right
  have hsm : ContDiff ℝ ∞ (f^2) := hf.pow 2
  obtain ⟨g,d,hg,hd,hG,hSupp',hEq⟩ := actual_common_scale_physical_jet B hsm hC hF₂ hS
  have hvg (t : ℝ) (ht : t ∈ Ioc 0 T) : g t =ᵐ[weighted ρ] fun x => S.weight x*(α t x)^2 :=
    (hEq t ht).1.mono fun x hx => by
      change g t x = S.weight x*(α t x)^2
      rw [hx]
      change S.weight x*commonScaleFactor S (f^2) t x = _
      rw [(commonScaleFactor_sq S hf (t := t) x).1]
  have hvd (t : ℝ) (ht : t ∈ Ioc 0 T) : d t =ᵐ[weighted ρ] fun x =>
      (α t x)^2 • Transport.commonGradient S x+S.weight x • ((2*α t x) • D t x) :=
    (hEq t ht).2.mono fun x hx => by
      change d t x = (α t x)^2 • Transport.commonGradient S x+S.weight x • ((2*α t x) • D t x)
      rw [hx]
      change commonScaleFactor S (f^2) t x • Transport.commonGradient S x+
        S.weight x • commonScaleFactorGrad S (f^2) t x = _
      rw [(commonScaleFactor_sq S hf (t := t) x).1,(commonScaleFactor_sq S hf (t := t) x).2]
  refine ⟨g,d,hg,hd,hG,hSupp',hvg,hvd,?_⟩
  intro t ht
  filter_upwards [hvg t ht,hvd t ht,pair.2.2.1.2.1] with x hx hy hxR h0
  rw [hx,hy]
  exact (common_square_cutoff_m18_inputs_point S B.hs hxR (hF _) (D t x)).1 h0

theorem commonDerivative_sq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    deriv (f^2) r = 2*f r*deriv f r := by
  have h := (((hf.differentiable (by simp)) r).hasDerivAt.pow 2).deriv
  simpa only [Nat.cast_ofNat,show (2 : ℕ)-1=1 by norm_num,pow_one] using h

theorem common_square_scale_root_bound (B : Transport.Range S c C T)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f)
    (hF : ∀ r, |f r| ≤ 1) (hSupp : ∀ r ∉ Icc c C, f r = 0) {L : ℝ}
    (hL : 0 ≤ L) (hDeriv : ∀ r, |deriv f r| ≤ L) :
    let M t := ∫ x in centralBand c C s S.scale t,
      commonCutoffRootCost S (commonScaleFactorGrad S (f^2) t) x ∂weighted ρ
    let K := ENNReal.ofReal (4*L^2)*(∫⁻ t,∫⁻ x in centralBand c C s S.scale t,
      ENNReal.ofReal (commonScaleGradientEnergy S t x) ∂weighted ρ ∂logTime T)
    K < ⊤ → Integrable M (logTime T) ∧ ENNReal.ofReal (∫ t,M t ∂logTime T) ≤ K := by
  intro M K hK
  have hS (r : ℝ) (hr : r ∉ Icc c C) : (f^2) r = 0 := by change f r^2 = 0; simp [hSupp r hr]
  have hd (r : ℝ) : |deriv (f^2) r| ≤ 2*L := by
    rw [commonDerivative_sq hf,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have h := mul_le_mul (hF r) (hDeriv r) (abs_nonneg _) zero_le_one
    linarith only [h]
  have hB := actual_common_scale_root_cost B hS hd
  rw [show (2*L)^2 = 4*L^2 by ring] at hB
  have hf₂ : ContDiff ℝ ∞ (f^2) := hf.pow 2
  have hfC₂ : HasCompactSupport (f^2) := by rw [pow_two]; exact hfC.mul_right
  have hH (t : ℝ) (ht : t ∈ Ioc 0 T) :
      VolumeHOne (commonScaleFactor S (f^2) t) (commonScaleFactorGrad S (f^2) t) := by
    have htU : t ∈ Ioc 0 S.U := ⟨ht.1,by linarith only [ht.1,(B.time ht).1]⟩
    exact actual_common_scale_factor_HOne S B.hs htU hf₂ hfC₂
  have hBM : (∫⁻ t,∫⁻ x in centralBand c C s S.scale t,
      ENNReal.ofReal (commonCutoffRootCost S (commonScaleFactorGrad S (f^2) t) x) ∂weighted ρ ∂logTime T) ≤ K :=
    (lintegral_mono fun _ => setLIntegral_le_lintegral _ _).trans hB
  have hm := common_cutoff_root_energy_integrable B (commonScaleFactor S (f^2))
    (commonScaleFactorGrad S (f^2)) (commonScaleFactor_borel S B.hs hf₂).2 hH (hBM.trans_lt hK)
  refine ⟨hm,?_⟩
  have hN : 0 ≤ᵐ[logTime T] M := ae_of_all _ fun t => integral_nonneg_of_ae (ae_restrict_of_ae
    (pair.2.2.1.2.1.mono fun x hx => mul_nonneg ((S.weight_bounded B.hs.le).1 x)
      ((pair.2.2.2 x hx).2.1.2.2.1 _)))
  rw [ofReal_integral_eq_lintegral_ofReal hm hN]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hBM
  filter_upwards [Comparison.ae_time T] with t ht
  let U := centralBand c C s S.scale t
  have hW₀ := (S.weight_bounded B.hs.le).1
  have hWm := (S.weight_bounded B.hs.le).2.1
  let P := ∑ i ∈ S.indices,S.c i*(S.component i).M^4
  have hP : 0 ≤ P := Finset.sum_nonneg fun i hi => mul_nonneg (S.positive i hi).le
    (pow_nonneg (S.component i).M_nonneg _)
  have hWB : ∀ᵐ x ∂weighted ρ, 0 ≤ S.weight x ∧ S.weight x ≤ P :=
    (S.weight_bounded B.hs.le).2.2.mono fun x hx => ⟨hW₀ x,hx⟩
  have hi : Integrable (commonCutoffRootCost S (commonScaleFactorGrad S (f^2) t)) ((weighted ρ).restrict U) :=
    (actual_central_cutoff_wedge_cost hn p pair (hH t ht) hP hWm hWB
      (show Continuous (fun _ : Amb n => (0 : RankThree n)) from continuous_const) U).1
  exact ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_ae
    (pair.2.2.1.2.1.mono fun x hx => mul_nonneg (hW₀ x) ((pair.2.2.2 x hx).2.1.2.2.1 _)))

end YauGap.Geometry
