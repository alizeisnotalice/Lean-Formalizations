module

public import Gap.Geometry.CommonCurlUniformSum
public import Gap.Geometry.CommonCutoffRootIntegrable
public import Gap.Angular.UniformCommonScaleCurl

/-! # The common curl constants are chosen before the geometry and the weights -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

set_option maxHeartbeats 1600000 in
theorem actual_common_scale_curl_with_fixed_coefficients {ι : Type*} (I : Finset ι)
    (ε b P : ι → ℝ)
    (hε : ∀ i ∈ I, 0 < ε i) (hε₁ : ∀ i ∈ I, ε i ≤ 1)
    (hb : ∀ i ∈ I, 0 < b i) (hP : ∀ i ∈ I, 0 ≤ P i)
    {c ci Ci C : ℝ} (hc : 0 < c) (hci : c < ci) (hii : ci ≤ Ci) (hCi : Ci < C)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) (hF : ∀ r, |f r| ≤ 1)
    (hSupp : ∀ r ∉ Icc ci Ci, f r = 0) {L : ℝ} (hL : 0 ≤ L) (hLd : ∀ r, |deriv f r| ≤ L) :
    ∃ D : ι → ℝ, (∀ i ∈ I, 0 ≤ D i) ∧ ∀ {n : ℕ} (hn₂ : 2 ≤ n) (hn : 0 < n)
      {ρ : Amb n → ℝ} {A : Amb n → End n} {s T : ℝ}
      {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A}
      (S : CommonPhysicalSources hn p pair s ι) (R : Transport.Range S c C T),
      ∀ (hT : T ≤ 1), S.indices = I → (∀ i ∈ S.indices, S.c i ≤ 1) →
      (∀ i ∈ S.indices, (S.component i).ε = ε i ∧ (S.component i).b = b i ∧ (S.component i).M = P i) →
      (∀ i ∈ S.indices, weightedH2Value p (S.component i).q ≠ 0) →
      (∀ i ∈ S.indices, ∀ᵐ x ∂weighted ρ, |weightedH2X p pair.1.continuous s (S.component i).q x| ≤
        (S.component i).M) →
      ∀ (y : ι → RoundDomain n),
      (∀ i ∈ S.indices, weightedH2Value p (S.component i).q = weightedH2X p pair.1.continuous s (y i)) →
      ∀ {h : ℝ} (hh : h ∈ Ioc 0 1) (g : ℝ → Amb n → ℝ) (d : ℝ → Amb n → Amb n)
        (hG : ∀ t ∈ Ioc 0 T, VolumeHOne (g t) (d t)),
      Measurable (Function.uncurry g) → Measurable (Function.uncurry d) →
      (∀ t ∈ Ioc 0 T, g t =ᵐ[weighted ρ] fun x => S.weight x*commonScaleFactor S f t x) →
      (∀ t ∈ Ioc 0 T, d t =ᵐ[weighted ρ] fun x =>
        commonScaleFactor S f t x • Transport.commonGradient S x+S.weight x • commonScaleFactorGrad S f t x) →
      let M t := ∫ x in centralBand c C s S.scale t,
        commonCutoffRootCost S (commonScaleFactorGrad S f t) x ∂weighted ρ
      Integrable M (logTime T) →
      let F := commonWeakCurlTrajectory hn pair T h hT hh hG
      let Q t := ‖F (Real.log t)‖^2
      Integrable Q (logTime T) ∧
        (∫ t,Q t ∂logTime T) ≤
          2*commonBandLength c C*(1+C)*(∑ i ∈ S.indices,Real.sqrt (S.c i)*Real.sqrt (D i)*
            Real.sqrt (commonComponentGlobalCurlBudget S T y i))^2+
          8*Components.traceConstant C*s*h^(49/100 : ℝ)*(∫ t,M t ∂logTime T) := by
  classical
  have hLocal (i : ι) (hi : i ∈ I) := actual_common_scale_component_curl_uniform
    (hε i hi) (hε₁ i hi) (hb i hi) (hP i hi) hc hci hii hCi hf hF hSupp hL hLd
  choose C₀ hC₀ hEst using hLocal
  let D i := if hi : i ∈ I then C₀ i hi else 0
  have hD (i : ι) (hi : i ∈ I) : 0 ≤ D i := by
    simpa only [D,dite_eq_left hi] using hC₀ i hi
  refine ⟨D,hD,?_⟩
  intro n hn₂ hn ρ A s T p pair S R hT hI hC hEq hq₀ hXq y hY h hh g d hG hg hd he he' M hMI F Q
  have hHt (t : ℝ) (ht : t ∈ Ioc 0 T) : t ∈ Ioc 0 S.U :=
    ⟨ht.1,by linarith only [ht.1,(R.time ht).1]⟩
  have hH (t : ℝ) (ht : t ∈ Ioc 0 T) : VolumeHOne (commonScaleFactor S f t) (commonScaleFactorGrad S f t) :=
    actual_common_scale_factor_HOne S R.hs (hHt t ht) hf hfC
  have hI' (i : ι) (hi : i ∈ S.indices) : i ∈ I := hI ▸ hi
  have hComp (t : ℝ) (ht : t ∈ Ioc 0 T) (i : ι) (hi : i ∈ S.indices) (F : SmoothRankThreeFields n) :
      |∫ x,commonScaleFactor S f t x*normalTensorSobolevPair ρ (S.component i).weight A
        (obstacleWeightedGrad (S.component i).b p (S.component i).u) F.val x ∂round n| ≤
          Real.sqrt (D i*(1+C)/S.c i*commonComponentBandCurlBudget S c C y i t)*‖rankThreeSobolevJet n t F‖ := by
    obtain ⟨he',hb',hP'⟩ := hEq i hi
    simpa only [D,dite_eq_left (hI' i hi),commonComponentBandCurlBudget] using
      hEst i (hI' i hi) hn hn₂ S R hi (hC i hi) he' hb' hP' (hq₀ i hi) (hXq i hi) (y i) ht (ht.2.trans hT) F
  have hAC : round n ≪ weighted ρ := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hS : ∀ r ∉ Icc c C, f r = 0 := fun r hr => hSupp r fun h => hr ⟨hci.le.trans h.1,h.2.trans hCi.le⟩
  exact actual_common_curl_uniform_sum R hT hh (commonScaleFactor S f) g (commonScaleFactorGrad S f) d
    hH (fun t _ => ae_of_all _ fun x => hF _) hG hg hd (fun t ht => hAC (he t ht))
    (fun t ht => hAC (he' t ht)) (fun t ht => ae_of_all _ fun x hx => (common_scale_factor_zero R ht hS hx).2)
    y D hY (fun i hi => hD i (hI' i hi)) hComp hMI

set_option maxHeartbeats 1600000 in
theorem actual_common_scale_curl_with_shape_coefficients.{u}
    {c ci Ci C : ℝ} (hc : 0 < c) (hci : c < ci) (hii : ci ≤ Ci) (hCi : Ci < C)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) (hF : ∀ r, |f r| ≤ 1)
    (hSupp : ∀ r ∉ Icc ci Ci, f r = 0) {L : ℝ} (hL : 0 ≤ L) (hLd : ∀ r, |deriv f r| ≤ L) :
    ∃ D : ℝ → ℝ → ℝ → ℝ, (∀ ε b M, 0 ≤ D ε b M) ∧
      ∀ {ι : Type u} (I : Finset ι) (ε b P : ι → ℝ)
      (hε : ∀ i ∈ I, 0 < ε i) (hε₁ : ∀ i ∈ I, ε i ≤ 1)
      (hb : ∀ i ∈ I, 0 < b i) (hP : ∀ i ∈ I, 0 ≤ P i),
      let D' i := D (ε i) (b i) (P i)
      ∀ {n : ℕ} (hn₂ : 2 ≤ n) (hn : 0 < n)
      {ρ : Amb n → ℝ} {A : Amb n → End n} {s T : ℝ}
      {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A}
      (S : CommonPhysicalSources hn p pair s ι) (R : Transport.Range S c C T),
      ∀ (hT : T ≤ 1), S.indices = I → (∀ i ∈ S.indices, S.c i ≤ 1) →
      (∀ i ∈ S.indices, (S.component i).ε = ε i ∧ (S.component i).b = b i ∧ (S.component i).M = P i) →
      (∀ i ∈ S.indices, weightedH2Value p (S.component i).q ≠ 0) →
      (∀ i ∈ S.indices, ∀ᵐ x ∂weighted ρ, |weightedH2X p pair.1.continuous s (S.component i).q x| ≤
        (S.component i).M) →
      ∀ (y : ι → RoundDomain n),
      (∀ i ∈ S.indices, weightedH2Value p (S.component i).q = weightedH2X p pair.1.continuous s (y i)) →
      ∀ {h : ℝ} (hh : h ∈ Ioc 0 1) (g : ℝ → Amb n → ℝ) (d : ℝ → Amb n → Amb n)
        (hG : ∀ t ∈ Ioc 0 T, VolumeHOne (g t) (d t)),
      Measurable (Function.uncurry g) → Measurable (Function.uncurry d) →
      (∀ t ∈ Ioc 0 T, g t =ᵐ[weighted ρ] fun x => S.weight x*commonScaleFactor S f t x) →
      (∀ t ∈ Ioc 0 T, d t =ᵐ[weighted ρ] fun x =>
        commonScaleFactor S f t x • Transport.commonGradient S x+S.weight x • commonScaleFactorGrad S f t x) →
      let M t := ∫ x in centralBand c C s S.scale t,
        commonCutoffRootCost S (commonScaleFactorGrad S f t) x ∂weighted ρ
      Integrable M (logTime T) →
      let F := commonWeakCurlTrajectory hn pair T h hT hh hG
      let Q t := ‖F (Real.log t)‖^2
      Integrable Q (logTime T) ∧
        (∫ t,Q t ∂logTime T) ≤
          2*commonBandLength c C*(1+C)*(∑ i ∈ S.indices,Real.sqrt (S.c i)*Real.sqrt (D' i)*
            Real.sqrt (commonComponentGlobalCurlBudget S T y i))^2+
          8*Components.traceConstant C*s*h^(49/100 : ℝ)*(∫ t,M t ∂logTime T) := by
  let dc (ε b M : ℝ) := if h : (0 < ε ∧ ε ≤ 1 ∧ 0 < b ∧ 0 ≤ M) then
    (actual_common_scale_component_curl_uniform.{u} h.1 h.2.1 h.2.2.1 h.2.2.2
      hc hci hii hCi hf hF hSupp hL hLd).choose else 0
  have hD (ε b M : ℝ) : 0 ≤ dc ε b M := by
    unfold dc
    split
    next h => exact (actual_common_scale_component_curl_uniform.{u} h.1 h.2.1 h.2.2.1 h.2.2.2
        hc hci hii hCi hf hF hSupp hL hLd).choose_spec.1
    next => exact le_rfl
  refine ⟨dc,hD,?_⟩
  intro ι I ε b P hε hε₁ hb hP D n hn₂ hn ρ A s T p pair S R hT hI hC hEq hq₀ hXq y hY h hh g d hG hg hd he he' M hMI F Q
  have hHt (t : ℝ) (ht : t ∈ Ioc 0 T) : t ∈ Ioc 0 S.U :=
    ⟨ht.1,by linarith only [ht.1,(R.time ht).1]⟩
  have hH (t : ℝ) (ht : t ∈ Ioc 0 T) : VolumeHOne (commonScaleFactor S f t) (commonScaleFactorGrad S f t) :=
    actual_common_scale_factor_HOne S R.hs (hHt t ht) hf hfC
  have hI' (i : ι) (hi : i ∈ S.indices) : i ∈ I := hI ▸ hi
  have hComp (t : ℝ) (ht : t ∈ Ioc 0 T) (i : ι) (hi : i ∈ S.indices) (F : SmoothRankThreeFields n) :
      |∫ x,commonScaleFactor S f t x*normalTensorSobolevPair ρ (S.component i).weight A
        (obstacleWeightedGrad (S.component i).b p (S.component i).u) F.val x ∂round n| ≤
          Real.sqrt (D i*(1+C)/S.c i*commonComponentBandCurlBudget S c C y i t)*‖rankThreeSobolevJet n t F‖ := by
    obtain ⟨he',hb',hP'⟩ := hEq i hi
    let h : (0 < ε i ∧ ε i ≤ 1 ∧ 0 < b i ∧ 0 ≤ P i) := ⟨hε i (hI' i hi),hε₁ i (hI' i hi),hb i (hI' i hi),hP i (hI' i hi)⟩
    have hEst := (actual_common_scale_component_curl_uniform.{u} h.1 h.2.1 h.2.2.1 h.2.2.2
      hc hci hii hCi hf hF hSupp hL hLd).choose_spec.2
      hn hn₂ S R hi (hC i hi) he' hb' hP' (hq₀ i hi) (hXq i hi) (y i) ht (ht.2.trans hT) F
    simpa only [D,dc,dite_eq_left h,commonComponentBandCurlBudget] using hEst
  have hAC : round n ≪ weighted ρ := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hS : ∀ r ∉ Icc c C, f r = 0 := fun r hr => hSupp r fun h => hr ⟨hci.le.trans h.1,h.2.trans hCi.le⟩
  exact actual_common_curl_uniform_sum R hT hh (commonScaleFactor S f) g (commonScaleFactorGrad S f) d
    hH (fun t _ => ae_of_all _ fun x => hF _) hG hg hd (fun t ht => hAC (he t ht))
    (fun t ht => hAC (he' t ht)) (fun t ht => ae_of_all _ fun x hx => (common_scale_factor_zero R ht hS hx).2)
    y D hY (fun i _ => hD (ε i) (b i) (P i)) hComp hMI

end YauGap.Geometry
