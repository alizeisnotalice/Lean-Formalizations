module
public import Gap.Recovery.Section8.ActualM23BeforeTraceFinite
public import Gap.Recovery.Section8.ActualM23BeforeWedgeFinite
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace Interval TensorProduct
set_option maxHeartbeats 2900000 in
theorem actual_M23_before_singleton_score {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}(Q:CommonPhysicalSources hn p pair s ι)
      (B:Transport.Range Q c C T)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      {M₀:ℝ}(hM₀:0≤M₀)(J:M23GeneralSources Q c C T M₀)
      {F:ℝ→Amb n→ℝ}(hF:Measurable (Function.uncurry F))(hF₀:∀ᵐt∂logTime T,∀ᵐx∂weighted ρ,0≤F t x){Z:ℝ→Amb n→Amb n}(hZ:Measurable (Function.uncurry Z))(hTan:∀ᵐt∂logTime T,∀ᵐx∂round n,⟪Z t x,x⟫_ℝ=0)
      {h K:ℝ}(hh:h∈Ioc 0 1)(hK:0≤K)
      (hAngle:∀β∈Ioc (0:ℝ) 1,(∫⁻t,∫⁻x,ENNReal.ofReal (F t x*commonM21AnglePoint (A:=A) (ρ:=ρ) J.v β t x)∂weighted ρ∂logTime T)≤ENNReal.ofReal (s*K))
      (hWedge:∀β∈Ioc (0:ℝ) 1,(∫⁻t,∫⁻x,ENNReal.ofReal (wedgeDensity n (β*t) ρ A (J.v t) x (Z t x))∂round n∂logTime T)≤ENNReal.ofReal K)(N:ℕ),
      let E(t:ℝ)(x:Amb n):=∑q∈Finset.range N,∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
      normalScoreVector n (weighted ρ) A (J.g t) l x
      ((∫⁻t,∫⁻x,ENNReal.ofReal (F t x*roundBivectorStressQuad n A x (E t x))∂weighted ρ∂logTime T)≤ENNReal.ofReal (M₀^2*D*s^2*h^(49/100:ℝ)*K)) ∧
      ((∫⁻t,∫⁻x,ENNReal.ofReal (‖bivector (sphereBivector n x (Z t x)) (E t x)‖^2)∂round n∂logTime T)≤ENNReal.ofReal (M₀^2*D*s*h^(49/100:ℝ)*K)):=by
  obtain ⟨D₁,hD₁,hTr⟩:=actual_M23_before_trace_finite hc hcc
  obtain ⟨D₂,hD₂,hWe⟩:=actual_M23_before_wedge_finite hc hcc
  let D:=max D₁ D₂
  have hD:0≤D:=hD₁.trans (le_max_left _ _)
  refine ⟨D,hD,?_⟩
  intro n hn ρ A s T p pair ι Q B hSmall M₀ hM₀ J F hF hF₀ Z hZ hTan h K hh hK hAngle hWedge N E
  have ht:=hTr hn ({()} : Finset Unit) (fun _=>1) (fun _=>Q) B.hs hSmall (fun _=>B) hM₀ (fun _=>J) (fun _=>F) (fun _ _=>hF) (fun _ _=>hF₀) hh (mul_nonneg B.hs.le hK)
    (by intro β hβ; simpa only [recoveryBracket,Finset.sum_singleton,one_mul] using hAngle β hβ) N
  have hw:=hWe hn ({()} : Finset Unit) (fun _=>1) (fun _=>Q) B.hs hSmall (fun _=>B) hM₀ (fun _=>J) (fun _=>Z) (fun _ _=>hZ) (fun _ _=>hTan) hh hK
    (by intro β hβ;simpa only [recoveryBracket,Finset.sum_singleton,one_mul] using hWedge β hβ) N
  constructor
  · refine (by simpa only [recoveryBracket,Finset.sum_singleton,one_mul,E] using ht : _≤ENNReal.ofReal (M₀^2*D₁*s*h^(49/100:ℝ)*(s*K))).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have he:M₀^2*D₁*s*h^(49/100:ℝ)*(s*K)=D₁*(M₀^2*s^2*h^(49/100:ℝ)*K):=by ring
    rw [he]
    calc
      _≤ D*(M₀^2*s^2*h^(49/100:ℝ)*K):=mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.rpow_nonneg hh.1.le _)) hK)
      _=_:=by ring
  · refine (by simpa only [recoveryBracket,Finset.sum_singleton,one_mul,E] using hw : _≤ENNReal.ofReal (M₀^2*D₂*s*h^(49/100:ℝ)*K)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    calc
      _=D₂*(M₀^2*s*h^(49/100:ℝ)*K):=by ring
      _≤D*(M₀^2*s*h^(49/100:ℝ)*K):=mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) B.hs.le) (Real.rpow_nonneg hh.1.le _)) hK)
      _=_:=by ring
end YauGap.Recovery
