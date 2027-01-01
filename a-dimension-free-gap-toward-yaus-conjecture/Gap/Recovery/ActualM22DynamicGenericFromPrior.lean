module
public import Gap.Recovery.ActualM22DynamicFromPrior
public import Gap.Recovery.ActualM22CommonReindex

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal

set_option maxHeartbeats 4000000 in
/-- Original M22, receiving the actual preceding M6/M13/M18 component
budgets on the very same common physical source. The output is a true
supremum over every heat fraction, with only the original input mass +
intrinsic energy. The central cutoff is the original unscaled one. -/
theorem actual_M22_dynamic_generic_from_prior_costs.{u} {c C WC M δ B₀ D:ℝ}
    (hc:0<c)(hcc:c≤C)(hWC:1≤WC)(hM:2≤M)(hWM:WC≤M)
    (hδ:0<δ)(hB₀:0≤B₀)(hB₁:B₀≤M)(hB₂:2*B₀/δ≤M)
    (hMC:massConstant C≤M)(hD:0≤D)
    {f:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hSupp:∀x∉Icc c C,f x=0)(hDeriv:∀x,|deriv (M22CapProfile WC f) x|≤D):
    ∃ P≥0, ∀ {ι:Type u}{n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
      (X:CommonPhysicalSources hn p pair s ι)(B:Transport.Range X c C T)(hT:T≤1)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (hUpper:∀ᵐx∂round n,X.weight x≤WC)
      (W₀:Amb n→ℝ)(hW₀:Charge W₀)(hW:W₀=ᵐ[weighted ρ]X.weight)(hLaw:raw (ρ*W₀)=X.law)
      (Wg:ℝ→Lp ℝ 2 (weighted ρ))(G:ℝ→Amb n→ℝ)(dG:ℝ→Amb n→Amb n)
      (hWgm:Measurable (fun t=>‖Wg t‖^2))(hdG:Measurable (Function.uncurry dG))
      (hWg:∀t∈Ioc 0 T,Wg t=ᵐ[weighted ρ]G t)
      (hG:∀t∈Ioc 0 T,VolumeHOne (G t) (dG t))
      (hGB:∀t∈Ioc 0 T,∀ᵐx∂round n,|G t x|≤B₀)
      (hGS:∀t∈Ioc 0 T,∀ᵐx∂round n,(G t x=0∧dG t x=0)∨1≤M*X.weight x)
      (hGW:∀t∈Ioc 0 T,∀ᵐx∂round n,(G t x)^2≤M*X.weight x)
      {K K₂:ℝ}(hK:0≤K)(hK₂:0≤K₂)
      (hMass:(X.law univ).toReal≤K)
      (hFBase:(∑i∈X.indices,X.c i*∫x,componentFisherBase (X.component i) x∂weighted ρ)≤K)
      (hDBase:(∑i∈X.indices,X.c i*(X.component i).M^2*
        ∫x,chargeDefectDensity ρ (weightedH2Value p (X.component i).q) A x∂round n)≤s*K)
      (hGrad:commonScaleGradientBudget B≤ENNReal.ofReal K)
      (hAngle:∀h∈Ioc (0:ℝ) 1,
        mixedTime T h (RoundNormal.angularI n hn ρ A) W₀ W₀ (commonScaleFactor X ((M22CapProfile WC f)^2))+
        mixedTime T h (RoundNormal.angularIHat n hn ρ A) W₀ W₀ (commonScaleFactor X ((M22CapProfile WC f)^2))
          ≤ENNReal.ofReal (s*K))
      (hTensor:∀h∈Ioc (0:ℝ) 1, ∃ (g:ℝ→Amb n→ℝ)(Z:ℝ→Lp (TensorCoordinates n) 2 (round n))
        (Zsum:Lp (TensorCoordinates n) 2 (round n)),
        (∀t∈Ioc 0 T,g t=ᵐ[weighted ρ]fun x=>X.weight x*(M22CapProfile WC f (X.scale t x/s))^2) ∧
        Integrable (fun t=>‖Z t‖^2) (logTime T) ∧ (∫t,‖Z t‖^2∂logTime T)+‖Zsum‖^2≤s*K ∧
        (∀t∈Ioc 0 T,tensorVolumeTrace n (Z t)=0 ∧ ∀W:SmoothSymTangentTensorFields n,
          ⟪Z t,smoothSymTangentToLp W⟫_ℝ=∫x,(ρ x*g t x)*localTensorScalarTest hn (h*t) A W x∂round n) ∧
        (∀W:SmoothSymTangentTensorFields n,Integrable (fun t=>⟪Z t,smoothSymTangentToLp W⟫_ℝ) (logTime T) ∧
          ⟪Zsum,smoothSymTangentToLp W⟫_ℝ=∫t,⟪Z t,smoothSymTangentToLp W⟫_ℝ∂logTime T))
      (hE:(∫⁻t,ENNReal.ofReal (‖Wg t‖^2+(∫x,weakStressEnergyDensity A (dG t) x∂weighted ρ))∂logTime T)≤ENNReal.ofReal K₂),
      let u t:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm (Wg t)
      let F₀ t:=actualM22Target (u t) M
      (⨆h:{h:ℝ//h∈Ioc 0 1},
        ∫⁻t,(∫⁻x,ENNReal.ofReal (directionCost hn (h.val*t) ρ A
          (W₀*commonScaleFactor X (f^2) t) x (roundH2Gradient (u t) x))∂round n)+
        ENNReal.ofReal s⁻¹*(ENNReal.ofReal (RoundNormal.angularI n hn ρ A (h.val*t) (F₀ t∘radial n) ((W₀*commonScaleFactor X (f^2) t)∘radial n))+
          ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (h.val*t) (F₀ t∘radial n) ((W₀*commonScaleFactor X (f^2) t)∘radial n)))∂logTime T)
        ≤ ENNReal.ofReal (P*(K+K₂)):=by
  obtain ⟨P,hP,hMain⟩:=actual_M22_dynamic_from_prior_costs hc hcc hWC hM hWM hδ hB₀ hB₁ hB₂ hMC hD hf hfC hF hSupp hDeriv
  refine ⟨P,hP,?_⟩
  intro ι n hn ρ A s T p pair X B hT hSmall hUpper W₀ hW₀ hW hLaw Wg G dG hWgm hdG hWg hG hGB hGS hGW
    K K₂ hK hK₂ hMass hFBase hDBase hGrad hAngle hTensor hE u F₀
  obtain ⟨R⟩:=exists_common_M22_reindex X
  have hUpper':∀ᵐx∂round n,R.source.weight x≤WC:=by rwa [R.weight_eq]
  have hW':W₀=ᵐ[weighted ρ]R.source.weight:=by rwa [R.weight_eq]
  have hLaw':raw (ρ*W₀)=R.source.law:=by rwa [R.law_eq]
  have hGS':∀t∈Ioc 0 T,∀ᵐx∂round n,(G t x=0∧dG t x=0)∨1≤M*R.source.weight x:=by
    rw [R.weight_eq];exact hGS
  have hGW':∀t∈Ioc 0 T,∀ᵐx∂round n,G t x^2≤M*R.source.weight x:=by
    rw [R.weight_eq];exact hGW
  have hMass':(R.source.law univ).toReal≤K:=by rwa [R.law_eq]
  have hFBase':(∑ i∈R.source.indices,R.source.c i*∫x,componentFisherBase (R.source.component i) x∂weighted ρ)≤K:=by
    rw [R.sum_eq (fun c O=>c*∫x,componentFisherBase O x∂weighted ρ)]
    exact hFBase
  have hDBase':(∑i∈R.source.indices,R.source.c i*(R.source.component i).M^2*
    ∫x,chargeDefectDensity ρ (weightedH2Value p (R.source.component i).q) A x∂round n)≤s*K:=by
    rw [R.sum_eq (fun c O=>c*O.M^2*∫x,chargeDefectDensity ρ (weightedH2Value p O.q) A x∂round n)]
    exact hDBase
  have hGrad':commonScaleGradientBudget (R.range B)≤ENNReal.ofReal K:=by rwa [R.gradient_budget_eq]
  have hAngle':∀h∈Ioc (0:ℝ) 1,
      mixedTime T h (RoundNormal.angularI n hn ρ A) W₀ W₀ (commonScaleFactor R.source ((M22CapProfile WC f)^2))+
      mixedTime T h (RoundNormal.angularIHat n hn ρ A) W₀ W₀ (commonScaleFactor R.source ((M22CapProfile WC f)^2))
        ≤ENNReal.ofReal (s*K):=by
    intro h hh
    rw [R.factor_eq]
    exact hAngle h hh
  have hTensor':∀h∈Ioc (0:ℝ) 1,∃Z:CommonOrderSquareTensorData (T:=T) (h:=h) R.source (M22CapProfile WC f),
      Z.cost≤s*K:=by
    intro h hh
    obtain ⟨g,Z,Zsum,hg,hi,hBound,hp,hs⟩:=hTensor h hh
    let Y:CommonOrderSquareTensorData (T:=T) (h:=h) R.source (M22CapProfile WC f):=
      ⟨g,Z,Zsum,by intro t ht;rw [R.weight_eq,R.scale_eq];exact hg t ht,hi,hp,hs⟩
    exact ⟨Y,hBound⟩
  have hFin:=hMain hn R.source (R.range B) hT hSmall hUpper' W₀ hW₀ hW' hLaw' Wg G dG hWgm hdG hWg hG hGB hGS' hGW'
    hK hK₂ hMass' hFBase' hDBase' hGrad' hAngle' hTensor' hE
  dsimp only at hFin
  simpa only [R.factor_eq] using hFin
end YauGap.Recovery
