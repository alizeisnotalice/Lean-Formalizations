module
public import Gap.Recovery.Section10.ActualM13Horizon
public import Gap.Recovery.Section10.ActualM13FisherBudget
public import Gap.Recovery.Section10.ActualM13ScaleShape
public import Gap.Recovery.Section10.ActualM13LogTransfer
public import Gap.Geometry.ActualCommonM6Uniform

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Geometry Endpoint Moving Selection Heat Transport Comparison Filter Function
open scoped ENNReal NNReal InnerProductSpace Topology ContDiff

set_option maxHeartbeats 3000000 in
/-- Choose the fixed-fraction M13 coefficient majorant before the dimension,
physical inputs and component mixture; the exact square profile is unchanged. -/
theorem actual_m13_uniform_shape.{u}
    {c ci Ci C M₀ R : ℝ}(hc:0<c)(hci:c<ci)(hii:ci≤Ci)(hCi:Ci<C)
    (ha:4*c≤C/96)(hM₀:0≤M₀)(hR:0≤R)
    {f:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)
    (hF:∀z,|f z|≤1)(hSupp:∀z∉Icc ci Ci,f z=0)
    {Lf:ℝ}(hLf:0≤Lf)(hLd:∀z,|deriv f z|≤Lf) :
    ∃ (D : ℝ→ℝ→ℝ→ℝ) (A₀ : ℝ),0<A₀ ∧ (∀ε b M,0≤D ε b M) ∧
    ∀ {ι:Type u}{n:ℕ}(hn:0<n)(hn₂:2≤n){ρ:Amb n→ℝ}{A:Amb n→End n}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{s T:ℝ}
      (Q:CommonPhysicalSources hn p pair s ι)(B:Transport.Range Q c C T),
      (∀i∈Q.indices,Q.c i≤1) →
      (∀i∈Q.indices,(Q.component i).ε≤1) →
      (∀i∈Q.indices,0<(Q.component i).b) →
      (∀i∈Q.indices,weightedH2Value p (Q.component i).q≠0) →
      (∀i∈Q.indices,∀ᵐx∂weighted ρ,|weightedH2X p pair.1.continuous s (Q.component i).q x|≤(Q.component i).M) →
      ∀ y:ι→RoundDomain n,
      (∀i∈Q.indices,weightedH2Value p (Q.component i).q=weightedH2X p pair.1.continuous s (y i)) →
      ∀ K:ι→ℝ,
      (∀i∈Q.indices,‖weightedH2Value p (Q.component i).q‖^2≤K i) →
      (∀i∈Q.indices,(∫x,⟪A x (roundH2Gradient (Q.component i).u x),roundH2Gradient (Q.component i).u x⟫_ℝ∂weighted ρ)≤9*K i) →
      (∀i∈Q.indices,⟪weightedH2Value p (y i),weightedH2L p A pair.2.1.continuous (y i)⟫_ℝ+
        ⟪weightedH2Value p (Q.component i).q,weightedH2L p A pair.2.1.continuous (Q.component i).q⟫_ℝ≤K i) →
      (∀i∈Q.indices,s*‖roundH2Gradient (y i)‖^2≤K i) →
      T≤1 → 4*cutoffTime T≤Q.U → (2^57:ℝ)*Real.exp 1920000*T^30≤1 →
      C*(2^196:ℝ)*T^36≤1 → (10^9:ℝ)*9≤ -Real.log T → Real.log C≤3*(-Real.log T) →
      (∀ᵐx∂round n,Q.weight x≤M₀) →
      ∀ K₀≥0,
      let d i := D (Q.component i).ε (Q.component i).b (Q.component i).M
      (∑i∈Q.indices,Q.c i*(d i*K i))≤K₀ →
      (∑i∈Q.indices,Real.sqrt (Q.c i)*d i*Real.sqrt (K i))≤Real.sqrt K₀ →
      commonScaleGradientBudget B≤ENNReal.ofReal (R*K₀) →
      ∀ W:Amb n→ℝ,Charge W → W =ᵐ[weighted ρ] Q.weight → raw (ρ*W)=Q.law →
      ∀η∈Ioc (0:ℝ) 1,
        mixedTime T η (RoundNormal.angularI n hn ρ A) W W (commonScaleFactor Q (f^2))≤ENNReal.ofReal (A₀*s*K₀) ∧
        mixedTime T η (RoundNormal.angularIHat n hn ρ A) W W (commonScaleFactor Q (f^2))≤ENNReal.ofReal (A₀*s*K₀) := by
  have hcc : c≤C := (hci.le.trans hii).trans hCi.le
  have hC : 0<C := hc.trans_le hcc
  have hF₂ (z:ℝ): |(f^2) z|≤1:=by
    change |(f z)^2|≤1
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hF z) 2
  have hfC₂:HasCompactSupport (f^2):=by rw [pow_two]; exact hfC.mul_right
  have hSupp₂:∀z∉Icc ci Ci,(f^2) z=0:=fun z hz=>by change f z^2=0; simp [hSupp z hz]
  have hSupp' :∀z∉Icc c C,f z=0:=fun z hz=>hSupp z (fun h=>hz ⟨hci.le.trans h.1,h.2.trans hCi.le⟩)
  have hSupp₂' :∀z∉Icc c C,(f^2) z=0:=fun z hz=>by change f z^2=0; simp [hSupp' z hz]
  have hLd₂:∀z,|deriv (f^2) z|≤2*Lf:=by
    intro z
    rw [commonDerivative_sq hf,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have h:=mul_le_mul (hF z) (hLd z) (abs_nonneg _) zero_le_one
    linarith only [h]
  obtain ⟨d₃,d₀,D₁,hd₃,hd₀,hD₁,hDual⟩:=actual_common_scale_angle_fraction_shape.{u}
    hc hci hii hCi (hf.pow 2) hfC₂ hF₂ hSupp₂ (by positivity : 0≤2*Lf) hLd₂
  obtain ⟨D,hD⟩:=smoothTransition_lipschitz
  let F ε b M:=commonM6ComponentCoeff (4*c) (C/96) M₀ D (d₃ ε b M) (d₀ ε b M) ε b M
  let Kf:=2*commonBandLength c C+8*Lf^2*R
  let Kd:=(Real.sqrt (2*commonBandLength c C*(1+C)+8*Components.traceConstant C)+
          D₁*Real.sqrt (4*Components.traceConstant C*(commonBandLength c C+1))) *
       Real.sqrt (1+4*Lf^2*R)
  let A₀:=|actualM13AngleConstant c C Kf Kd D|+1
  have hKf:0≤Kf:=by unfold Kf; positivity [commonBandLength_nonneg hc hcc]
  have hKd:0≤Kd:=by unfold Kd; positivity
  refine ⟨F,A₀,by unfold A₀; positivity,fun ε b M=>commonM6ComponentCoeff_nonneg _ _ _ _ _ _ _ _ _,?_⟩
  intro ι n hn hn₂ ρ A p pair s T Q B hCoeff hε₁ hb hq₀ hXq y hY K hK hE hL hY'
    hT₁ hCut hShort hSmall₂ hN hLog hUpper K₀ hK₀ d hSum hNorm hΓ W hW hWL hLaw
  let ε i:=(Q.component i).ε
  let b i:=(Q.component i).b
  let M i:=(Q.component i).M
  let D₃ i:=d₃ (ε i) (b i) (M i)
  let D₀ i:=d₀ (ε i) (b i) (M i)
  have hd₀' (i:ι)(_hi:i∈Q.indices):0≤D₀ i:=(hd₀ _ _ _).le
  have hBud:=common_m6_budget_of_summability Q B.hs hT₁ (by positivity:0<4*c) ha hM₀ D D₃ D₀ hd₀'
    y K hε₁ hY hK hE hL hY' hSum hNorm
  obtain ⟨hEI,hEB,hFB⟩:=actual_m13_fisher_root Q B hf hfC hF hSupp' hLf hLd hK₀ hR hBud hΓ
  obtain ⟨hCut',hSmall,hLog'⟩:=actual_m13_horizon Q B hCut hSmall₂ hN hLog
  have h4T:4*T≤Q.U:=(mul_le_mul_of_nonneg_left (cutoffTime_ge B.hT hT₁) (by norm_num)).trans hCut
  have hMask:CommonMask Q c C T 1 (commonScaleFactor Q (f^2)):=⟨B.hs,B.hc,B.hcc,B.hT,B.hU,B.small,
      (commonScaleFactor_borel Q B.hs (hf.pow 2)).1,
      fun t ht=>common_scale_mask_at Q B ht (hf.pow 2) (fun z=>⟨sq_nonneg _,by have h:=hF₂ z; change |f z^2|≤1 at h; rwa [abs_of_nonneg (sq_nonneg _)] at h⟩) hSupp₂'⟩
  have hDul (η:ℝ)(hη:η∈Ioc 0 1) := hDual Q.indices ε b M (fun i _=>(Q.component i).ε_pos) hε₁ hb
    (fun i _=>(Q.component i).M_nonneg) hn hn₂ Q B rfl hCoeff (fun i _=>⟨rfl,rfl,rfl⟩)
    hq₀ hXq y hY hT₁ h4T hShort hEI η hη
  have hDual' : ∀η∈Ioc (0:ℝ) 1,∃F₃ F₁:ℝ→ℝ,Measurable F₃ ∧ Measurable F₁ ∧
      (∀t∈Ioc 0 T,
        ∃ hG : VolumeHOne (Q.weight*commonScaleFactor Q (f^2) t) (commonScaleChargeJet Q (f^2) t),
        ∃ hV : VolumeHOne (Q.weight*(fun x=>1-sharpHighMovingCutoff s t (Q.scale t) x)) (commonRetainedJet Q t),
        let κ:=rotationTimeMixture hn 0 (η*t)
        F₃ t=angularRankThreePair κ (angularCurlSource pair (volumeHOneAngularJet hG))
          (angularCurlSource pair (volumeHOneAngularJet hV)) ∧
        F₁ t=angularVectorPair κ (angularCurrentSource pair (volumeHOneAngularJet hG))
          (angularCurrentSource pair (volumeHOneAngularJet hV))) ∧
      Integrable (fun t=>|F₃ t|+|F₁ t|) (logTime T) ∧
      (∫t,|F₃ t|+|F₁ t|∂logTime T)≤Kd*s*K₀:=by
    intro η hη
    obtain ⟨F₃,F₁,hm₃,hm₁,he,hi,hB⟩:=hDul η hη
    let G₃ t:=F₃ (Real.log t)
    let G₁ t:=F₁ (Real.log t)
    obtain ⟨hGI,hGE⟩:=logTime_log_composition B.hT hi
    have hNrm:=actual_m13_normalize Q B D D₃ D₀ y K hd₀' hD₁.le hK₀
      (by positivity : 0≤4*Lf^2*R) hEB hBud
    refine ⟨G₃,G₁,hm₃.comp Real.measurable_log,hm₁.comp Real.measurable_log,?_,hGI,?_⟩
    · intro t ht
      have hp:Real.exp (Real.log t)=t:=Real.exp_log ht.1
      obtain ⟨hG,hV,hP⟩:=he (Real.log t) (hp.symm ▸ ht.2)
      -- The equality rewrites the dependent physical jet witness itself.
      simp only [hp] at hG hV hP
      exact ⟨hG,hV,hP⟩
    · exact hGE.trans_le (hB.trans hNrm)
  have hθ:=actual_m13_absorb Q B hT₁ hCut' hSmall hN hLog' hD hf hfC hF hSupp'
    hMask hW hWL hLaw hM₀ hK₀ hKf hKd hUpper hK hE hBud hFB hDual'
  intro η hη
  have hA:actualM13AngleConstant c C Kf Kd D≤A₀:=(le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  exact ⟨(hθ η hη).1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hA B.hs.le) hK₀)),
    (hθ η hη).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hA B.hs.le) hK₀))⟩

end YauGap.Recovery
