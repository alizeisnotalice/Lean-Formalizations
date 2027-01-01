module
public import Gap.Recovery.Section10.ActualM13PrimitiveBudget
public import Gap.Recovery.Section10.ActualM13AngleReal
public import Gap.Recovery.Section10.ActualM13SignedNormalize
public import Gap.Recovery.Section10.ActualM13AbsorbScalar

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Geometry Endpoint Moving Selection Heat Transport Comparison Filter Function
open scoped ENNReal NNReal InnerProductSpace Topology ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def actualM13AngleConstant (c C Kf Kd : ℝ) (D : ℝ≥0) :=
  let B:=1+commonPositivePrimitiveConstant c C+Kd
  let P:=Kf*actualM13PrimitiveConstant c C D
  let A:=|comparisonCost 1 1 c C|
  let G:=4*B+2*A+4*P+1
  G+B+Real.sqrt P*Real.sqrt (G+1)

set_option maxHeartbeats 2200000 in
/-- M13 fixed-fraction absorption for the actual square profile.
Only the original component budgets, the physical M6 gradient bound
(after root/Fisher control), and the actual weak dual identities enter. -/
theorem actual_m13_absorb (Q : CommonPhysicalSources hn p pair s ι)
    {c C T : ℝ}(B : Transport.Range Q c C T) (hT₁ : T≤1)
    (hCut : ∀t∈Ioc 0 T,4*cutoffTime t≤Q.U)
    (hSmall : ∀t∈Ioc 0 T,C*(2^52:ℝ)*t^48≤1 ∧ C*(2^196:ℝ)*t^36≤1 ∧
      C*Real.exp 1920000*(2^52:ℝ)*t^48≤1)
    (hN:(10^9:ℝ)*9≤ -Real.log T)
    (hLog : ∀t∈Ioc 0 T,(4*10^9:ℝ)≤ -Real.log t ∧ Real.log C≤3*(-Real.log t))
    {D : ℝ≥0}(hD:LipschitzWith D Real.smoothTransition)
    {f:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)
    (hF:∀z,|f z|≤1)(hSupp:∀z∉Icc c C,f z=0)
    (mask:CommonMask Q c C T 1 (commonScaleFactor Q (f^2)))
    {W:Amb n→ℝ}(hW:Charge W)(hWL:W=ᵐ[weighted ρ]Q.weight)(hLaw:raw (ρ*W)=Q.law)
    {M₀ K₀ Kf Kd:ℝ}(hM₀:0≤M₀)(hK₀:0≤K₀)(hKf:0≤Kf)(hKd:0≤Kd)
    (hUpper:∀ᵐx∂round n,Q.weight x≤M₀)
    {D₃ D₀:ι→ℝ}{y:ι→RoundDomain n}{K:ι→ℝ}
    (hK:∀i∈Q.indices,‖weightedH2Value p (Q.component i).q‖^2≤K i)
    (hE:∀i∈Q.indices,(∫x,⟪A x (roundH2Gradient (Q.component i).u x),roundH2Gradient (Q.component i).u x⟫_ℝ ∂weighted ρ)≤9*K i)
    (hBud:CommonM6Budget Q (4*c) (C/96) T M₀ D D₃ D₀ y K K₀)
    (hFB:(∫⁻t,∫⁻x,ENNReal.ofReal (commonCutoffFisher Q (commonScaleFactor Q f t)
      (commonScaleFactorGrad Q f t) x)∂weighted ρ∂logTime T)≤ENNReal.ofReal (Kf*K₀))
    (hDual : ∀η∈Ioc (0:ℝ) 1,∃F₃ F₁:ℝ→ℝ, Measurable F₃ ∧ Measurable F₁ ∧
      (∀t∈Ioc 0 T,
        ∃ hG : VolumeHOne (Q.weight*commonScaleFactor Q (f^2) t) (commonScaleChargeJet Q (f^2) t),
        ∃ hV : VolumeHOne (Q.weight*(fun x=>1-sharpHighMovingCutoff s t (Q.scale t) x)) (commonRetainedJet Q t),
        let κ:=rotationTimeMixture hn 0 (η*t)
        F₃ t=angularRankThreePair κ (angularCurlSource pair (volumeHOneAngularJet hG))
          (angularCurlSource pair (volumeHOneAngularJet hV)) ∧
        F₁ t=angularVectorPair κ (angularCurrentSource pair (volumeHOneAngularJet hG))
          (angularCurrentSource pair (volumeHOneAngularJet hV))) ∧
      Integrable (fun t=>|F₃ t|+|F₁ t|) (logTime T) ∧
      (∫t,|F₃ t|+|F₁ t|∂logTime T)≤Kd*s*K₀) :
    let F:=commonScaleFactor Q (f^2)
    ∀η∈Ioc (0:ℝ) 1,
      mixedTime T η (RoundNormal.angularI n hn ρ A) W W F ≤
        ENNReal.ofReal (actualM13AngleConstant c C Kf Kd D*s*K₀) ∧
      mixedTime T η (RoundNormal.angularIHat n hn ρ A) W W F ≤
        ENNReal.ofReal (actualM13AngleConstant c C Kf Kd D*s*K₀) := by
  intro F
  let I r := mixedTime T r (RoundNormal.angularI n hn ρ A) W W F
  let J r := mixedTime T r (RoundNormal.angularIHat n hn ρ A) W W F
  let Ca:=|comparisonCost 1 1 c C|
  let CP:=commonPositivePrimitiveConstant c C
  let B₀:=1+CP+Kd
  let R:=actualM13PrimitiveConstant c C D
  let P:=Kf*R
  let E:=s*K₀
  let L:=Real.sqrt (P*E)
  have hs:=B.hs.le
  have hCa:0≤Ca:=abs_nonneg _
  have hCP:0≤CP:=by unfold CP commonPositivePrimitiveConstant; positivity [B.hc.trans_le B.hcc,commonGaussianOccupationConstant_nonneg B.hc B.hcc]
  have hB₀:0≤B₀:=by unfold B₀; positivity
  have hR:0≤R:=actual_m13_primitive_const_nonneg B.hc B.hcc D
  have hP:0≤P:=mul_nonneg hKf hR
  have hE₀:0≤E:=mul_nonneg hs hK₀
  have hL:0≤L:=Real.sqrt_nonneg _
  obtain ⟨hMass₀,_,_,hMass,_,_,hMassEq⟩:=actual_m13_mass_fisher Q B.hs hBud.time
  have hCompare(r:ℝ)(hr:r∈Ioc 0 1):J r≤2*I r+ENNReal.ofReal (Ca*E):=by
    have h:=common_angle Q mask (by norm_num : (0:ℝ)<1) hr hW hLaw hW
    have hpow:0≤r^gainExponent∧r^gainExponent≤1:=⟨Real.rpow_nonneg hr.1.le _,
      Real.rpow_le_one hr.1.le hr.2 (by unfold gainExponent; norm_num)⟩
    have hB:comparisonCost 1 1 c C*s*r^gainExponent≤Ca*s:=by
      calc
        _≤Ca*s*r^gainExponent:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hs) hpow.1
        _≤_:=mul_le_of_le_one_right (mul_nonneg hCa hs) hpow.2
    have hm : 0≤(Q.law univ).toReal:=ENNReal.toReal_nonneg
    have hFin:Q.law univ≠⊤:=((Q.law_mass_sq_budget hs).trans_lt ENNReal.ofReal_lt_top).ne
    rw [hLaw] at h
    refine h.trans (add_le_add (by norm_num; rfl) ?_)
    rw [←ENNReal.ofReal_toReal hFin]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hB) (ENNReal.ofReal_le_ofReal (hMassEq ▸ hMass))).trans_eq ?_
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1; unfold E; ring
  have hCut' : 2*cutoffTime T≤Q.U:=by
    have hh:=hCut T ⟨B.hT,le_rfl⟩
    have hp:0≤cutoffTime T := Real.rpow_nonneg B.hT.le _
    linarith only [hh,hp]
  have hLog' := (hLog T ⟨B.hT,le_rfl⟩).2
  have hSigned (M:ℝ)(hM:0≤M)(hAngle:∀r∈Ioc (0:ℝ) 1,J r≤ENNReal.ofReal M)
      (r:ℝ)(hr:r∈Ioc (0:ℝ) 1): I r≤ENNReal.ofReal (B₀*E+L*Real.sqrt (M+E)):=by
    obtain ⟨F₃,F₁,hm₃,hm₁,hPair,hI,hB⟩:=hDual r hr
    have hS:=common_short_angular_signed_budget Q B hT₁ hCut' hN hLog' hD K hK hE mask
      hW hWL hLaw hM₀ hUpper hr hPair hm₃ hm₁ hI hB
    have hPrim:=actual_m13_primitive_budget Q B hT₁ hr hCut hSmall hLog hD mask hW hWL hLaw hM hK₀ hBud.time hAngle
    have hQ:=actual_m13_first_mixed Q B hr hf hfC hF hSupp hW hWL
      (mul_nonneg hKf hK₀) (by positivity : 0≤R*s*(M+s*K₀)) hFB hPrim
    have hJ: Real.sqrt (Kf*K₀)*Real.sqrt (R*s*(M+s*K₀))=L*Real.sqrt (M+E):=by
      rw [Real.sqrt_mul (mul_nonneg hR hs),←mul_assoc,←Real.sqrt_mul (mul_nonneg hKf hK₀)]
      congr 1
      unfold L P E
      congr 1
      ring
    rw [hJ] at hQ
    have hSignedN:=actual_m13_signed_normalize Q B hBud
    have hIReal:=actual_m13_angle_real Q B hr hT₁ hCut' hN hLog' mask hW hLaw
    unfold I
    rw [hIReal]
    apply ENNReal.ofReal_le_ofReal
    have hj:=neg_le_abs (∫t,∫x,⟪commonScaleChargeJet Q (f^2) t x,A x
      (stressHeatPrimitiveGradient (weighted ρ) (commonRetainedWeight Q W t) t (r*t) x)⟫_ℝ∂weighted ρ∂logTime T)
    dsimp only at hS hSignedN ⊢
    have hsum : (∑ i∈Q.indices,Q.c i*(Q.component i).M^2*(∫x,chargeDefectDensity ρ (weightedH2Value p (Q.component i).q) A x∂round n)) =
      ∑ i∈Q.indices,Q.c i*((Q.component i).M^2*∫x,chargeDefectDensity ρ (weightedH2Value p (Q.component i).q) A x∂round n) := by
      apply Finset.sum_congr rfl; intro i hi; ring
    have hS2:=hS.2
    rw [hsum] at hS2
    unfold B₀ CP E
    simp only [add_mul] at hSignedN ⊢
    linarith only [hS2,hSignedN,hQ,hj]
  obtain ⟨S,hS,hFin⟩:=common_mixed_angle_uniform_finite Q B mask hW hLaw
  have h:=actual_m13_absorb_scalar I J hS (fun r _=>hFin r)
    (mul_nonneg hCa hE₀) (mul_nonneg hB₀ hE₀) hL hE₀ hCompare hSigned
  intro r hr
  obtain ⟨hJ,hI⟩:=h r hr
  let G:=4*B₀+2*Ca+4*P+1
  have hG:0≤G:=by unfold G; positivity
  have hLsq:L^2=P*E:=Real.sq_sqrt (mul_nonneg hP hE₀)
  have he:4*(B₀*E)+2*(Ca*E)+4*L^2+E=G*E:=by rw [hLsq]; unfold G; ring
  rw [he] at hI hJ
  have he': B₀*E+L*Real.sqrt (G*E+E)=(B₀+Real.sqrt P*Real.sqrt (G+1))*E:=by
    rw [show G*E+E=(G+1)*E by ring, Real.sqrt_mul (by positivity : 0≤G+1)]
    unfold L
    rw [Real.sqrt_mul hP]
    calc
      _=(B₀+Real.sqrt P*Real.sqrt (G+1))*(Real.sqrt E)^2+B₀*(E-(Real.sqrt E)^2):=by ring
      _=_:=by rw [Real.sq_sqrt hE₀]; ring
  rw [he'] at hI
  change I r≤ENNReal.ofReal (actualM13AngleConstant c C Kf Kd D*s*K₀) ∧ _
  constructor
  · refine hI.trans (ENNReal.ofReal_le_ofReal ?_)
    have h: B₀+Real.sqrt P*Real.sqrt (G+1)≤G+B₀+Real.sqrt P*Real.sqrt (G+1):=by linarith
    calc
      _≤(G+B₀+Real.sqrt P*Real.sqrt (G+1))*E:=mul_le_mul_of_nonneg_right h hE₀
      _=_:=by unfold actualM13AngleConstant G B₀ Ca CP P R E; ring
  · refine hJ.trans (ENNReal.ofReal_le_ofReal ?_)
    have h:G≤G+B₀+Real.sqrt P*Real.sqrt (G+1):=by linarith only [hB₀,mul_nonneg (Real.sqrt_nonneg P) (Real.sqrt_nonneg (G+1))]
    calc
      _≤(G+B₀+Real.sqrt P*Real.sqrt (G+1))*E:=mul_le_mul_of_nonneg_right h hE₀
      _=_:=by unfold actualM13AngleConstant G B₀ Ca CP P R E; ring

end YauGap.Recovery
