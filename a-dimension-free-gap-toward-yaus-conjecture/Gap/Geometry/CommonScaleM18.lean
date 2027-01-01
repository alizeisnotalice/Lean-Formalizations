module

public import Gap.Geometry.CommonScaleInitial
public import Gap.Geometry.CommonScaleCurlUniformM10
public import Gap.Geometry.CommonScalarM18Time

/-! # (M17) and (M18) for the actual common square cutoff -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

set_option maxHeartbeats 1600000 in
theorem actual_common_square_m18_of_budgets {ι : Type*} (I : Finset ι) (ε b M : ι → ℝ)
    (hε : ∀ i ∈ I, 0 < ε i) (hε₁ : ∀ i ∈ I, ε i ≤ 1)
    (hb : ∀ i ∈ I, 0 < b i) (hM : ∀ i ∈ I, 0 ≤ M i)
    {c ci Ci C : ℝ} (hc : 0 < c) (hci : c < ci) (hii : ci ≤ Ci) (hCi : Ci < C)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) (hF : ∀ r, |f r| ≤ 1)
    (hSupp : ∀ r ∉ Icc ci Ci, f r = 0) {L : ℝ} (hL : 0 ≤ L) (hLd : ∀ r, |deriv f r| ≤ L) :
    ∃ D : ι → ℝ, (∀ i ∈ I, 0 ≤ D i) ∧ ∃ C₁ > 0,
    ∀ {n : ℕ} (hn₂ : 2 ≤ n) (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      {s T : ℝ} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A}
      (S : CommonPhysicalSources hn p pair s ι) (B : Transport.Range S c C T),
    T ≤ 1 → S.indices = I → (∀ i ∈ S.indices, S.c i ≤ 1) →
    (∀ i ∈ S.indices, (S.component i).ε = ε i ∧ (S.component i).b = b i ∧ (S.component i).M = M i) →
    (∀ i ∈ S.indices, weightedH2Value p (S.component i).q ≠ 0) →
    (∀ i ∈ S.indices, ∀ᵐ x ∂weighted ρ, |weightedH2X p pair.1.continuous s (S.component i).q x| ≤
      (S.component i).M) →
    ∀ (y : ι → RoundDomain n),
    (∀ i ∈ S.indices, weightedH2Value p (S.component i).q = weightedH2X p pair.1.continuous s (y i)) →
    4*T ≤ S.U →
    let Γ := commonScaleGradientBudget B
    let E := ∑ i ∈ S.indices,S.c i*(∫ x,componentFisherBase (S.component i) x ∂weighted ρ)
    ∀ (h : ℝ), h ∈ Ioc 0 1 → ∀ K ≥ 0,
      2*ENNReal.ofReal (commonBandLength c C)*ENNReal.ofReal E+8*ENNReal.ofReal (L^2)*Γ ≤ ENNReal.ofReal K →
      2*commonBandLength c C*(1+C)*(∑ i ∈ S.indices,Real.sqrt (S.c i)*Real.sqrt (D i)*
        Real.sqrt (commonComponentGlobalCurlBudget S T y i))^2+
        8*Components.traceConstant C*s*h^(49/100 : ℝ)*(ENNReal.ofReal (4*L^2)*Γ).toReal ≤ s*K →
      ∃ (g : ℝ → Amb n → ℝ) (Z : ℝ → Lp (TensorCoordinates n) 2 (round n))
        (Zsum : Lp (TensorCoordinates n) 2 (round n)),
        (∀ t ∈ Ioc 0 T, g t =ᵐ[weighted ρ] fun x => S.weight x*(f (S.scale t x/s))^2) ∧
        Integrable (fun t => ‖Z t‖^2) (logTime T) ∧
        (∫ t,‖Z t‖^2 ∂logTime T)+‖Zsum‖^2 ≤ C₁*s*K ∧
        (∀ t ∈ Ioc 0 T, tensorVolumeTrace n (Z t) = 0 ∧ ∀ W : SmoothSymTangentTensorFields n,
          ⟪Z t,smoothSymTangentToLp W⟫_ℝ =
            ∫ x,(ρ x*g t x)*localTensorScalarTest hn (h*t) A W x ∂round n) ∧
        ∀ W : SmoothSymTangentTensorFields n,
          Integrable (fun t => ⟪Z t,smoothSymTangentToLp W⟫_ℝ) (logTime T) ∧
          ⟪Zsum,smoothSymTangentToLp W⟫_ℝ = ∫ t,⟪Z t,smoothSymTangentToLp W⟫_ℝ ∂logTime T := by
  have hcC : 0 ≤ C := (hc.trans (hci.trans (hii.trans_lt hCi))).le
  have hF₂ (r : ℝ) : |(f^2) r| ≤ 1 := by
    change |(f r)^2| ≤ 1
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hF _) 2
  have hC₂ : HasCompactSupport (f^2) := by rw [pow_two]; exact hfC.mul_right
  have hS₂ : ∀ r ∉ Icc ci Ci, (f^2) r = 0 := fun r hr => by change f r^2 = 0; simp [hSupp r hr]
  have hS : ∀ r ∉ Icc c C, f r = 0 := fun r hr => hSupp r fun h => hr ⟨hci.le.trans h.1,h.2.trans hCi.le⟩
  have hLd₂ (r : ℝ) : |deriv (f^2) r| ≤ 2*L := by
    rw [commonDerivative_sq hf,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have h := mul_le_mul (hF r) (hLd r) (abs_nonneg _) zero_le_one
    linarith only [h]
  have hsm : ContDiff ℝ ∞ (f^2) := hf.pow 2
  obtain ⟨D,hD,hCurl⟩ := actual_common_scale_curl_with_fixed_coefficients I ε b M hε hε₁ hb hM
    hc hci hii hCi hsm hC₂ hF₂ hS₂ (by positivity : 0 ≤ 2*L) hLd₂
  obtain ⟨C₁,hC₁,hTensor⟩ := common_physical_tensor_m18_of_curl_cost c C hcC
  refine ⟨D,hD,C₁,hC₁,?_⟩
  intro n hn₂ hn ρ A s T p pair S B hT₁ hidx hCoeff hEq hq₀ hXq y hY hLim Γ E h hh K hK hFK hCK
  have hGrad := common_scale_gradient_budget_finite B
  let M t := ∫ x in centralBand c C s S.scale t,
    commonCutoffRootCost S (commonScaleFactorGrad S (f^2) t) x ∂weighted ρ
  have hFin : ENNReal.ofReal (4*L^2)*Γ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hGrad
  obtain ⟨hMI,hM⟩ := common_square_scale_root_bound B hf hfC hF hS hL hLd hFin
  have hM' : (∫ t,M t ∂logTime T) ≤ (ENNReal.ofReal (4*L^2)*Γ).toReal := by
    have hMN : 0 ≤ ∫ t,M t ∂logTime T := by
      apply integral_nonneg
      intro t
      apply integral_nonneg_of_ae
      exact ae_restrict_of_ae (pair.2.2.1.2.1.mono fun x hx =>
        mul_nonneg ((S.weight_bounded B.hs.le).1 x) ((pair.2.2.2 x hx).2.1.2.2.1 _))
    have hp : (ENNReal.ofReal (∫ t,M t ∂logTime T)).toReal ≤ (ENNReal.ofReal (4*L^2)*Γ).toReal :=
      ENNReal.toReal_mono hFin.ne hM
    simpa only [ENNReal.toReal_ofReal hMN] using hp
  obtain ⟨g,d,hgm,hdm,hG,hGS,he,he',hZero⟩ := actual_common_square_physical_jet B hf hfC hF hS
  have hE₂ (t : ℝ) (ht : t ∈ Ioc 0 T) : g t =ᵐ[weighted ρ] fun x => S.weight x*commonScaleFactor S (f^2) t x :=
    (he t ht).mono fun x hx => by
      change g t x = S.weight x*commonScaleFactor S (f^2) t x
      rw [(commonScaleFactor_sq S hf (t := t) x).1]
      exact hx
  have hE₂' (t : ℝ) (ht : t ∈ Ioc 0 T) : d t =ᵐ[weighted ρ] fun x =>
      commonScaleFactor S (f^2) t x • Transport.commonGradient S x+
        S.weight x • commonScaleFactorGrad S (f^2) t x :=
    (he' t ht).mono fun x hx => by
      change d t x = commonScaleFactor S (f^2) t x • Transport.commonGradient S x+
        S.weight x • commonScaleFactorGrad S (f^2) t x
      rw [(commonScaleFactor_sq S hf (t := t) x).1,(commonScaleFactor_sq S hf (t := t) x).2]
      exact hx
  let F := commonWeakCurlTrajectory hn pair T h hT₁ hh hG
  have hQ := hCurl hn₂ hn S B hT₁ hidx hCoeff hEq hq₀ hXq y hY hh g d hG hgm hdm hE₂ hE₂' hMI
  have hQb : (∫ t,‖F (Real.log t)‖^2 ∂logTime T) ≤ s*K := by
    refine hQ.2.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hM' ?_)).trans hCK)
    have hh₀ := Real.rpow_nonneg hh.1.le (49/100 : ℝ)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Components.traceConstant_nonneg hcC)) B.hs.le) hh₀
  have hFBound := (actual_common_scale_fisher_time B hF hS hLd).trans hFK
  have hFfin := hFBound.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hE₁,hE₂i,hE₁b,hE₂b⟩ := common_square_scalar_m18_time B hf hfC hF hS g d hgm hdm he he' hFfin
  have hE₁b' := (ENNReal.ofReal_le_ofReal_iff hK).mp (hE₁b.trans hFBound)
  have hE₂b' := (ENNReal.ofReal_le_ofReal_iff hK).mp (hE₂b.trans hFBound)
  have hTS : 2*(1+h)*T ≤ S.U := by
    have hh' : 2*(1+h) ≤ 4 := by linarith only [hh.2]
    exact (mul_le_mul_of_nonneg_right hh' B.hT.le).trans hLim
  have hSlice (t : ℝ) (ht : t ∈ Ioc 0 T) := common_square_scalar_m18_slice B ht hf hfC hF hS
    (hgm.comp (measurable_const.prodMk measurable_id)) (hdm.comp (measurable_const.prodMk measurable_id))
    (he t ht) (he' t ht)
  obtain ⟨Q,hQC,hQR,hQK,Zsum,hZi,hZb,hPair⟩ := hTensor hn₂ hn S B hT₁ h hh hTS g d hG hgm hdm
    (fun t ht x _ hx => (hGS t ht x hx).1)
    (fun t ht => (hZero t ht).mono fun _ hx h0 => (hx h0).1)
    (fun t ht => (hSlice t ht).1)
    (fun t ht => ae_of_all _ fun x hx => (hGS t ht x hx).2)
    (fun t ht => (hZero t ht).mono fun _ hx h0 => (hx h0).2)
    (fun t ht => (hSlice t ht).2.1) hE₂i hE₁ K hK hE₂b' hE₁b' hQ.1 hQb
  let Z t := Q.correctedTensor hh.1 (Real.log t)
  refine ⟨g,Z,Zsum,?_,hZi,hZb,?_,hPair⟩
  · exact he
  · intro t ht
    exact ⟨common_physical_tensor_trace_zero B hT₁ hh hG Q hQC hQR hQK ht,
      fun W => common_physical_tensor_scalar_test B hT₁ hh hG Q hQC hQR hQK ht W⟩

end YauGap.Geometry
