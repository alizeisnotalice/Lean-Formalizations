module

public import Gap.Geometry.CommonPrimitiveFiniteEnergy
public import Gap.Geometry.CommonCentralPhysicalJet
public import Gap.Geometry.CommonCurlUniformSum
public import Gap.Angular.ActualCommonCentralMultiplier
public import Gap.Geometry.CommonLinearCurrentTime

/-! # Sum the physical primitive cutoff cost with the original square-root coefficients -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

set_option maxHeartbeats 1400000 in
theorem actual_common_primitive_curl_with_coefficients (B : Transport.Range S c C T) (hT₁ : T ≤ 1)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hca : c ≤ a/4) (hbC : 96*b ≤ C)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) (hF : ∀ r, |f r| ≤ 1)
    (hSupp : ∀ r ∉ Icc a b, f r = 0) {Lf : ℝ} (hLf : 0 ≤ Lf) (hfD : ∀ r, |deriv f r| ≤ Lf)
    (y : ι → RoundDomain n) (D : ι → ℝ) (hD : ∀ i ∈ S.indices, 0 ≤ D i)
    (hY : ∀ i ∈ S.indices, weightedH2Value p (S.component i).q = weightedH2X p pair.1.continuous s (y i))
    (hComp : ∀ t ∈ Ioc 0 T, ∀ i ∈ S.indices, ∀ F : SmoothRankThreeFields n,
      |∫ x,f (scalePrimitive S.scale t x/s)*normalTensorSobolevPair ρ (S.component i).weight A
        (obstacleWeightedGrad (S.component i).b p (S.component i).u) F.val x ∂round n| ≤
          Real.sqrt (D i*(1+C)/S.c i*commonComponentBandCurlBudget S c C y i t)*‖rankThreeSobolevJet n t F‖) :
    let H t x := f (scalePrimitive S.scale t x/s)
    let dH t x := deriv f (scalePrimitive S.scale t x/s) • (s⁻¹ • scalePrimitiveGradient S.scale t x)
    let M t := ∫ x in centralBand c C s S.scale t,commonCutoffRootCost S (dH t) x ∂weighted ρ
    ∃ (g : ℝ → Amb n → ℝ) (d : ℝ → Amb n → Amb n)
      (hG : ∀ t ∈ Ioc 0 T, VolumeHOne (g t) (d t)),
      Measurable (Function.uncurry g) ∧ Measurable (Function.uncurry d) ∧
      (∀ t x, x ∉ centralBand (a/4) (96*b) s S.scale t → g t x = 0 ∧ d t x = 0) ∧
      (∀ t ∈ Ioc 0 T, (g t =ᵐ[weighted ρ] fun x => S.weight x*H t x) ∧
        (d t =ᵐ[weighted ρ] fun x => H t x • Transport.commonGradient S x+S.weight x • dH t x)) ∧
      Integrable M (logTime T) ∧
      (let J t := ∫ x,currentFisher A (d t) S.weight x ∂weighted ρ
       Integrable J (logTime T) ∧
        (∫ t,J t ∂logTime T) ≤ 2*commonBandLength c C*
          (∑ i ∈ S.indices,S.c i*(∫ x,componentFisherBase (S.component i) x ∂weighted ρ))+
            2*(∫ t,M t ∂logTime T) ∧
        ∀ t ∈ Ioc 0 T, ∀ h ∈ Ioc (0:ℝ) 1,
          RankOne.DualBound (h*t) (fun x => ρ x • A x (d t x))
            (Real.sqrt (Components.traceConstant C*s*h^(49/100 : ℝ)*J t))) ∧
      ∀ (h : ℝ) (hh : h ∈ Ioc 0 1),
      let F := commonWeakCurlTrajectory hn pair T h hT₁ hh hG
      let Q t := ‖F (Real.log t)‖^2
      Integrable Q (logTime T) ∧
      (∫ t,Q t ∂logTime T) ≤
        2*commonBandLength c C*(1+C)*(∑ i ∈ S.indices,Real.sqrt (S.c i)*Real.sqrt (D i)*
          Real.sqrt (commonComponentGlobalCurlBudget S T y i))^2+
        8*Components.traceConstant C*s*h^(49/100 : ℝ)*(∫ t,M t ∂logTime T) := by
  intro H dH M
  have hTU := (B.time (show T ∈ Ioc 0 T from ⟨B.hT,le_rfl⟩)).1
  have hC : 0 ≤ C := (B.hc.trans_le B.hcc).le
  have hOrd : a/4 ≤ 96*b := by linarith only [ha,hab]
  have hCeil (t : ℝ) (ht : t ∈ Ioc 0 T) : (a/4)*s ≤ scaleCeiling s t/(2^52 : ℝ) :=
    (mul_le_mul_of_nonneg_right (hOrd.trans hbC) B.hs.le).trans
      (common_central_ceiling B.hs ht.1 hC (B.time ht).2)
  obtain ⟨g,d,hg,hd,hG,hBand,hPhys⟩ := actual_common_central_physical_jet S B.hs hTU ha hab hCeil hf hfC hSupp
  have hMI : Integrable M (logTime T) :=
    actual_common_primitive_cutoff_root_integrable B ha hLf hf hfC
      (fun r hr => hSupp r fun h => hr.not_ge h.1) hfD
  have hH (t : ℝ) (ht : t ∈ Ioc 0 T) : VolumeHOne (H t) (dH t) :=
    volumeHOne_comp_smooth_compact (actual_common_normalized_primitive_HOne S B.hs ht.1 (B.time ht).1) hf hfC
  have hDout (t : ℝ) (_ht : t ∈ Ioc 0 T) : ∀ᵐ x ∂weighted ρ,
      x ∉ centralBand c C s S.scale t → d t x = 0 := by
    refine ae_of_all _ fun x hV => (hBand t x ?_).2
    exact fun hv => hV ⟨(mul_le_mul_of_nonneg_right hca B.hs.le).trans hv.1,
      hv.2.trans (mul_le_mul_of_nonneg_right hbC B.hs.le)⟩
  have hCurrent := common_linear_cutoff_current_time B H dH d hH
    (fun t _ => ae_of_all _ fun x => hF _) hd hDout (fun t ht => (hPhys t ht).2) hMI
  refine ⟨g,d,hG,hg,hd,hBand,hPhys,hMI,hCurrent,?_⟩
  intro h hh
  have hAC : round n ≪ weighted ρ := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hOut (t : ℝ) (ht : t ∈ Ioc 0 T) : ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → dH t x = 0 := by
    filter_upwards [pair.2.2.1.2.1] with x hx hB
    have hxS : x ∉ centralBand (a/4) (96*b) s S.scale t :=
      fun hv => hB ⟨(mul_le_mul_of_nonneg_right hca B.hs.le).trans hv.1,
        hv.2.trans (mul_le_mul_of_nonneg_right hbC B.hs.le)⟩
    have he := (actual_common_primitive_cutoff_support S B.hs ht.1 (B.time ht).1 ha hab (hCeil t ht) hf hSupp hx hxS).2
    change deriv f (scalePrimitive S.scale t x/s) • (s⁻¹ • scalePrimitiveGradient S.scale t x) = 0
    rw [he,zero_smul]
  exact actual_common_curl_uniform_sum B hT₁ hh H g dH d hH
    (fun t _ => ae_of_all _ fun x => hF _) hG hg hd
    (fun t ht => hAC (hPhys t ht).1) (fun t ht => hAC (hPhys t ht).2) hOut y D hY hD hComp hMI

end YauGap.Geometry
