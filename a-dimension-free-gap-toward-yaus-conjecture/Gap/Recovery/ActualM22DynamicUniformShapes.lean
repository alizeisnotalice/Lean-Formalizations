module
public import Gap.Recovery.ActualM22DynamicGenericFromPrior
public import Gap.Recovery.ActualM22CommonReindex
public import Gap.Paper.MixedAngleScore
public import Gap.Geometry.ActualCommonM18Uniform

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal

set_option maxHeartbeats 4000000 in
/-- Original M22, deriving the actual preceding M6/M13/M18 component
budgets from the original two shape-cost sums on the very same common physical source. The output is a true
supremum over every heat fraction, with only the original input mass +
intrinsic energy. The central cutoff is the original unscaled one. -/
theorem actual_M22_dynamic_uniform_shapes.{u} {c ci Ci C WC M δ B₀ D:ℝ}
    (hc:0<c)(hci:c<ci)(hii:ci≤Ci)(hCi:Ci<C)(ha:4*c≤C/96)(hWC:1≤WC)(hM:2≤M)(hWM:WC≤M)
    (hδ:0<δ)(hB₀:0≤B₀)(hB₁:B₀≤M)(hB₂:2*B₀/δ≤M)
    (hMC:massConstant C≤M)(hD:0≤D)
    {f:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hSupp:∀x∉Icc ci Ci,f x=0)(hDeriv:∀x,|deriv (M22CapProfile WC f) x|≤D):
    ∃ (D₀:ℝ→ℝ→ℝ→ℝ) (P:ℝ),0≤P ∧ (∀ε b M,0≤D₀ ε b M) ∧ ∀ {ι:Type u}{n:ℕ}(hn:0<n)(hn₂:2≤n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
      (X:CommonPhysicalSources hn p pair s ι)(B:Transport.Range X (c/1536) (1536*C) T)(hT:T≤1)
      (hCut:4*cutoffTime T≤X.U)(hShort:(2^57:ℝ)*Real.exp 1920000*T^30≤1)
      (hSmall₂:(768*C)*(2^196:ℝ)*T^36≤1)(hN:(10^9:ℝ)*9≤ -Real.log T)
      (hLog:Real.log (768*C)≤3*(-Real.log T))
      (hCoeff:∀i∈X.indices,X.c i≤1)
      (hε:∀i∈X.indices,(X.component i).ε≤1)
      (hb:∀i∈X.indices,0<(X.component i).b)
      (hq:∀i∈X.indices,weightedH2Value p (X.component i).q≠0)
      (hXq:∀i∈X.indices,∀ᵐx∂weighted ρ,|weightedH2X p pair.1.continuous s (X.component i).q x|≤(X.component i).M)
      (y:ι→RoundDomain n)
      (hY:∀i∈X.indices,weightedH2Value p (X.component i).q=weightedH2X p pair.1.continuous s (y i))
      (K:ι→ℝ)
      (hK:∀i∈X.indices,‖weightedH2Value p (X.component i).q‖^2≤K i)
      (hE:∀i∈X.indices,(∫x,⟪A x (roundH2Gradient (X.component i).u x),roundH2Gradient (X.component i).u x⟫_ℝ∂weighted ρ)≤9*K i)
      (hL:∀i∈X.indices,⟪weightedH2Value p (y i),weightedH2L p A pair.2.1.continuous (y i)⟫_ℝ+
        ⟪weightedH2Value p (X.component i).q,weightedH2L p A pair.2.1.continuous (X.component i).q⟫_ℝ≤K i)
      (hY':∀i∈X.indices,s*‖roundH2Gradient (y i)‖^2≤K i)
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
      {K₀ K₂:ℝ}(hK₀:0≤K₀)(hK₂:0≤K₂)
      (hSum:(∑i∈X.indices,X.c i*(D₀ (X.component i).ε (X.component i).b (X.component i).M*K i))≤K₀)
      (hNorm:(∑i∈X.indices,Real.sqrt (X.c i)*D₀ (X.component i).ε (X.component i).b (X.component i).M*Real.sqrt (K i))≤Real.sqrt K₀)
      (hInput:(∫⁻t,ENNReal.ofReal (‖Wg t‖^2+(∫x,weakStressEnergyDensity A (dG t) x∂weighted ρ))∂logTime T)≤ENNReal.ofReal K₂),
      let u t:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm (Wg t)
      let F₀ t:=actualM22Target (u t) M
      (⨆h:{h:ℝ//h∈Ioc 0 1},
        ∫⁻t,(∫⁻x,ENNReal.ofReal (directionCost hn (h.val*t) ρ A
          (W₀*commonScaleFactor X (f^2) t) x (roundH2Gradient (u t) x))∂round n)+
        ENNReal.ofReal s⁻¹*(ENNReal.ofReal (RoundNormal.angularI n hn ρ A (h.val*t) (F₀ t∘radial n) ((W₀*commonScaleFactor X (f^2) t)∘radial n))+
          ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (h.val*t) (F₀ t∘radial n) ((W₀*commonScaleFactor X (f^2) t)∘radial n)))∂logTime T)
        ≤ ENNReal.ofReal (P*(K₀+K₂)):=by
  have hcc:c≤C:=(hci.trans_le hii).le.trans hCi.le
  have hC:0<C:=hc.trans_le hcc
  let f':=M22CapProfile WC f
  have hf':ContDiff ℝ ∞ f':=M22CapProfile_smooth hf
  have hfC':HasCompactSupport f':=M22CapProfile_compact hfC
  have hF':∀a,|f' a|≤1:=M22CapProfile_bound hWC hF
  have hS':∀a∉Icc ci Ci,f' a=0:=M22CapProfile_support hSupp
  have hS:∀a∉Icc c C,f a=0:=by
    intro a h;apply hSupp;intro ha;exact h ⟨hci.le.trans ha.1,ha.2.trans hCi.le⟩
  obtain ⟨D₆,A₆,hA₆,hD₆,h6⟩:=actual_common_M6_gradient_uniform_shapes.{u} hc hcc (zero_le_one.trans hWC)
  obtain ⟨D₁₃,A₁₃,hA₁₃,hD₁₃,h13⟩:=Paper.lemma_8_4_mixed.{u} hc hci hii hCi ha (zero_le_one.trans hWC) hA₆.le hf' hfC' hF' hS' hD hDeriv
  obtain ⟨D₁₈,A₁₈,hA₁₈,hD₁₈,h18⟩:=actual_common_square_M18_uniform_shapes.{u} hc hci hii hCi (zero_le_one.trans hWC) hf' hfC' hF' hS' hD hDeriv
  obtain ⟨P,hP,hMain⟩:=actual_M22_dynamic_generic_from_prior_costs.{u} hc hcc hWC hM hWM hδ hB₀ hB₁ hB₂ hMC hD hf hfC hF hS hDeriv
  let D₀ ε b M:=D₆ ε b M+D₁₃ ε b M+D₁₈ ε b M+145*M^2
  let R:=1+A₆+A₁₃+A₁₈
  have hR:1≤R:=by unfold R;linarith only [hA₆,hA₁₃,hA₁₈]
  have hR0:0≤R:=zero_le_one.trans hR
  have hD₀ ε b M:0≤D₀ ε b M:=by unfold D₀; have := hD₆ ε b M; have := hD₁₃ ε b M; have := hD₁₈ ε b M; positivity
  refine ⟨D₀,P*R,mul_nonneg hP hR0,hD₀,?_⟩
  intro ι n hn hn₂ ρ A s T p pair X B hT hCut hShort hSmall₂ hN hLog hCoeff hε hb hq hXq y hY K hK hE hL hY' hSmall hUpper W₀ hW₀ hW hLaw Wg G dG hWgm hdG hWg hG hGB hGS hGW K₀ K₂ hK₀ hK₂ hSum hNorm hInput u F₀
  let B' := common_transport_subrange X B hc hcc (show C≤1536*C by linarith only [hC])
  let ε i:=(X.component i).ε
  let β i:=(X.component i).b
  let m i:=(X.component i).M
  let d i:=D₀ (ε i) (β i) (m i)
  have hKn (i:ι)(hi:i∈X.indices):0≤K i:=(sq_nonneg _).trans (hK i hi)
  have hLinear (E:ι→ℝ)(hE:∀i∈X.indices,E i≤d i):
      (∑i∈X.indices,X.c i*(E i*K i))≤K₀:=
    (Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hE i hi) (hKn i hi)) (X.positive i hi).le).trans hSum
  have hNonlinear (E:ι→ℝ)(hE:∀i∈X.indices,E i≤d i):
      (∑i∈X.indices,Real.sqrt (X.c i)*E i*Real.sqrt (K i))≤Real.sqrt K₀:=
    (Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE i hi) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).trans hNorm
  have h6D (i:ι)(_hi:i∈X.indices):D₆ (ε i) (β i) (m i)≤d i:=by
    unfold d D₀
    linarith only [hD₁₃ (ε i) (β i) (m i),hD₁₈ (ε i) (β i) (m i),sq_nonneg (m i)]
  have h13D (i:ι)(_hi:i∈X.indices):D₁₃ (ε i) (β i) (m i)≤d i:=by
    unfold d D₀
    linarith only [hD₆ (ε i) (β i) (m i),hD₁₈ (ε i) (β i) (m i),sq_nonneg (m i)]
  have h18D (i:ι)(_hi:i∈X.indices):D₁₈ (ε i) (β i) (m i)≤d i:=by
    unfold d D₀
    linarith only [hD₆ (ε i) (β i) (m i),hD₁₃ (ε i) (β i) (m i),sq_nonneg (m i)]
  have hmD (i:ι)(_hi:i∈X.indices):145*(m i)^2≤d i:=by
    unfold d D₀
    linarith only [hD₆ (ε i) (β i) (m i),hD₁₃ (ε i) (β i) (m i),hD₁₈ (ε i) (β i) (m i)]
  have hm'D (i:ι)(hi:i∈X.indices):(m i)^2≤d i:=(show (m i)^2≤145*(m i)^2 by nlinarith only [sq_nonneg (m i)]).trans (hmD i hi)
  have hΓ:commonScaleGradientBudget B'≤ENNReal.ofReal (A₆*K₀):=by
    rw [common_scale_gradient_budget_law]
    exact h6 hn hn₂ X B hCoeff hε hb hq hXq y hY K hK hE hL hY' hT hCut hShort hSmall₂ hN hLog hUpper K₀ (hLinear _ h6D) (hNonlinear _ h6D)
  have hSmall₃:C*(2^196:ℝ)*T^36≤1:=by
    refine le_trans ?_ hSmall₂
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show C≤768*C by linarith only [hC]) (by positivity)) (pow_nonneg B.hT.le _)
  have hLog':Real.log C≤3*(-Real.log T):=(Real.log_le_log hC (show C≤768*C by linarith only [hC])).trans hLog
  have hAngle:=h13 hn hn₂ X B' hCoeff hε hb hq hXq y hY K hK hE hL hY' hT hCut hShort hSmall₃ hN hLog' hUpper K₀ hK₀ (hLinear _ h13D) (hNonlinear _ h13D) hΓ W₀ hW₀ hW hLaw
  have hK':K₀≤R*K₀:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right hR hK₀
  have hA₆R:A₆≤R:=by unfold R;linarith only [hA₁₃,hA₁₈]
  have hA₁₃R:A₁₃≤R:=by unfold R;linarith only [hA₆,hA₁₈]
  have hA₁₈R:A₁₈≤R:=by unfold R;linarith only [hA₆,hA₁₃]
  have hComp i hi:=common_m6_component_costs X B.hs hT y K i (hY i hi) (hK i hi) (hE i hi) (hL i hi) (hY' i hi)
  have hMass:(X.law univ).toReal≤R*K₀:=
    (common_m6_mass_le X B.hs K hK).trans ((hLinear _ hm'D).trans hK')
  have hFBase:(∑i∈X.indices,X.c i*∫x,componentFisherBase (X.component i) x∂weighted ρ)≤R*K₀:=
    (Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left (hComp i hi).2.1 (X.positive i hi).le).trans ((hLinear _ hmD).trans hK')
  have hDBase:(∑i∈X.indices,X.c i*(X.component i).M^2*∫x,chargeDefectDensity ρ (weightedH2Value p (X.component i).q) A x∂round n)≤s*(R*K₀):=by
    have hs:=B.hs
    calc
      _≤∑i∈X.indices,s*(X.c i*((m i)^2*K i)):=by
        apply Finset.sum_le_sum;intro i hi
        exact (mul_le_mul_of_nonneg_left (hComp i hi).2.2.1 (mul_nonneg (X.positive i hi).le (sq_nonneg _))).trans_eq (by unfold m;ring)
      _=s*(∑i∈X.indices,X.c i*((m i)^2*K i)):=by rw [Finset.mul_sum]
      _≤s*(R*K₀):=mul_le_mul_of_nonneg_left ((hLinear _ hm'D).trans hK') hs.le
  have hΓ':commonScaleGradientBudget B'≤ENNReal.ofReal (R*K₀):=hΓ.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA₆R hK₀))
  have hAngle' (h:ℝ)(hh:h∈Ioc 0 1):
      mixedTime T h (RoundNormal.angularI n hn ρ A) W₀ W₀ (commonScaleFactor X (f'^2))+
        mixedTime T h (RoundNormal.angularIHat n hn ρ A) W₀ W₀ (commonScaleFactor X (f'^2))
          ≤ENNReal.ofReal (s*(R*K₀)):=by
    refine (le_iSup (fun η:{η:ℝ//η∈Ioc 0 1}=>mixedTime T η.val (RoundNormal.angularI n hn ρ A) W₀ W₀ (commonScaleFactor X (f'^2))+mixedTime T η.val (RoundNormal.angularIHat n hn ρ A) W₀ W₀ (commonScaleFactor X (f'^2))) ⟨h,hh⟩).trans (hAngle.trans (ENNReal.ofReal_le_ofReal ?_))
    calc
      _≤R*s*K₀:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA₁₃R B.hs.le) hK₀
      _=s*(R*K₀):=by ring
  have hTensor' (h:ℝ)(hh:h∈Ioc 0 1):
      ∃ (g:ℝ→Amb n→ℝ)(Z:ℝ→Lp (TensorCoordinates n) 2 (round n))
        (Zsum:Lp (TensorCoordinates n) 2 (round n)),
        (∀t∈Ioc 0 T,g t=ᵐ[weighted ρ]fun x=>X.weight x*(f' (X.scale t x/s))^2) ∧
        Integrable (fun t=>‖Z t‖^2) (logTime T) ∧ (∫t,‖Z t‖^2∂logTime T)+‖Zsum‖^2≤s*(R*K₀) ∧
        (∀t∈Ioc 0 T,tensorVolumeTrace n (Z t)=0 ∧ ∀W:SmoothSymTangentTensorFields n,
          ⟪Z t,smoothSymTangentToLp W⟫_ℝ=∫x,(ρ x*g t x)*localTensorScalarTest hn (h*t) A W x∂round n) ∧
        (∀W:SmoothSymTangentTensorFields n,Integrable (fun t=>⟪Z t,smoothSymTangentToLp W⟫_ℝ) (logTime T) ∧
          ⟪Zsum,smoothSymTangentToLp W⟫_ℝ=∫t,⟪Z t,smoothSymTangentToLp W⟫_ℝ∂logTime T):=by
    obtain ⟨g,Z,Zsum,hg,hi,hB,hp,hs⟩:=h18 hn hn₂ X B hCoeff hε hb hq hXq y hY K hK hE hL hY' hT hCut hShort hSmall₂ hN hLog hUpper K₀ h hh (hLinear _ h18D) (hNonlinear _ h18D)
    refine ⟨g,Z,Zsum,hg,hi,?_,hp,hs⟩
    calc
      _≤A₁₈*s*K₀:=hB
      _≤R*s*K₀:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA₁₈R B.hs.le) hK₀
      _=s*(R*K₀):=by ring
  have hResult:=hMain hn X B' hT hSmall hUpper W₀ hW₀ hW hLaw Wg G dG hWgm hdG hWg hG hGB hGS hGW
    (mul_nonneg hR0 hK₀) hK₂ hMass hFBase hDBase hΓ' hAngle' hTensor' hInput
  refine hResult.trans (ENNReal.ofReal_le_ofReal ?_)
  have hAdd:R*K₀+K₂≤R*(K₀+K₂):=by rw [mul_add];exact add_le_add le_rfl (show K₂≤R*K₂ by simpa only [one_mul] using mul_le_mul_of_nonneg_right hR hK₂)
  exact (mul_le_mul_of_nonneg_left hAdd hP).trans_eq (mul_assoc P R (K₀+K₂)).symm
end YauGap.Recovery
