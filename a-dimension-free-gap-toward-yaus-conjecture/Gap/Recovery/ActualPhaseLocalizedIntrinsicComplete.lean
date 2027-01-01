module
public import Gap.Recovery.ActualPhaseLocalizedIntrinsicBudget
public import Gap.Recovery.ActualPhaseLocalizedHBounds
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport InnerProductSpace
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
open ActualPhaseP18Data

/-- Both actual localized weak derivatives have the same integrated
intrinsic budget. All constants are fixed before the original input,
even when δ and the retained rows vary. -/
theorem selected_phase_localized_intrinsic {φ:ℝ→ℝ}{N ℓ:ℝ}
    (hN:0≤N)(hℓ:0<ℓ)(hφB:∀v,|φ v|≤1)(hφD:∀v,|deriv φ v|≤N):
    ∃ D₀≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(L:NNReal)(Nmin:ℕ→ℕ){j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
      (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      {δ C:ℝ}{hδ:0<δ}(S:ActualPhaseP18Data P δ C hδ){V:ℝ}(hV:0≤V)
      (hNorm:(graphClipNorm (p k) (I k).pair (r.s k)
        (smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩))^2≤4)
      (hM:(graphClipNorm (p k) (I k).pair (r.s k) (recoverySelectedMajorant I r p k))^2≤V),
      (∀ g∈({S.localizedXiD φ ℓ,S.localizedHD φ ℓ}:Set (ℕ→ℝ→Amb (I k).dim→Amb (I k).dim)),
      recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal ⟪(I k).A x (g i t x),g i t x⟫_ℝ ∂weighted (I k).ρ)≤
      ENNReal.ofReal D₀*(ENNReal.ofReal C+ENNReal.ofReal phaseExteriorOverlapBound*(ENNReal.ofReal V+4))):=by
  obtain ⟨D,E,hD,hE,hDb,hEb,hS⟩:=phase_ramp_divided_bounds
  obtain ⟨Q,hQ,hQb,hQs⟩:=phaseUpperCutoff_deriv_bound hℓ
  let Z:=E^2+(8*D*Q)^2+(8*D*N)^2+D^2+(8*Q)^2+(8*N)^2
  let D₀:=4*Z
  have hZ:0≤Z:=by unfold Z;positivity
  refine ⟨D₀,by unfold D₀;positivity,?_⟩
  intro I B r p L Nmin j J k K T α c hc P δ C hδ S V hV hNorm hM g hg
  apply S.localized_intrinsic_budget_receiver (show 0≤D₀ by unfold D₀;positivity) hV hNorm hM
  intro i hi t ht
  filter_upwards [(I k).pair.2.2.1.2.2.2.1] with x hx
  dsimp only
  let A:=(I k).A x
  let ζ:=S.localizedJointCutoff i t x
  let dw:=S.wJets.d i t x
  let dF:=S.second.G i (t,x)
  let dM:=localizedMajorGradient (r:=r) (p:=p) (k:=k) i x
  let df:=gradS (P.list.f i) x
  have hA:=hx.2.2.1
  have hw:0≤P.sec10w i t x:=(activationWeight_le_one K _).1
  have hF:0≤S.second.F i (t,x):=((S.second.fields i hi).2.2.2.2.1 _).1
  have hζ:0≤ζ:=by change 0≤(P.sec10w i t x+S.second.F i (t,x))/2;positivity
  have hW:0≤⟪A dw,dw⟫_ℝ+⟪A dF,dF⟫_ℝ:=add_nonneg (hA dw) (hA dF)
  have hM₀:0≤ζ^2*⟪A dM,dM⟫_ℝ:=mul_nonneg (sq_nonneg _) (hA _)
  have hF₀:0≤ζ^2*⟪A df,df⟫_ℝ:=mul_nonneg (sq_nonneg _) (hA _)
  have hZ1:E^2≤Z:=by unfold Z;nlinarith only [sq_nonneg (8*D*Q),sq_nonneg (8*D*N),sq_nonneg D,sq_nonneg (8*Q),sq_nonneg (8*N)]
  have hZ2:(8*D*Q)^2≤Z:=by unfold Z;nlinarith only [sq_nonneg E,sq_nonneg (8*D*N),sq_nonneg D,sq_nonneg (8*Q),sq_nonneg (8*N)]
  have hZ3:(8*D*N)^2≤Z:=by unfold Z;nlinarith only [sq_nonneg E,sq_nonneg (8*D*Q),sq_nonneg D,sq_nonneg (8*Q),sq_nonneg (8*N)]
  have hZ4:D^2≤Z:=by unfold Z;nlinarith only [sq_nonneg E,sq_nonneg (8*D*Q),sq_nonneg (8*D*N),sq_nonneg (8*Q),sq_nonneg (8*N)]
  have hZ5:(8*Q)^2≤Z:=by unfold Z;nlinarith only [sq_nonneg E,sq_nonneg (8*D*Q),sq_nonneg (8*D*N),sq_nonneg D,sq_nonneg (8*N)]
  have hZ6:(8*N)^2≤Z:=by unfold Z;nlinarith only [sq_nonneg E,sq_nonneg (8*D*Q),sq_nonneg (8*D*N),sq_nonneg D,sq_nonneg (8*Q)]
  rcases hg with hg|hg
  · have heq:g=S.localizedXiD φ ℓ:=hg
    rw [heq]
    obtain ⟨_,a,b,d,e,ha,hb,hd,he,_,hX⟩:=phase_localized_Xi_coefficients hℓ hD hE hN hQ hDb hEb hS hφB hφD hQb hQs
      (P.sec10w i t) (fun y=>S.second.F i (t,y)) (P.list.f i) (localizedMajorValue (r:=r) (p:=p) (k:=k) i)
      (S.wJets.d i t) (fun y=>S.second.G i (t,y)) (localizedMajorGradient (r:=r) (p:=p) (k:=k) i) x hw hF
    have hxD:S.localizedXiD φ ℓ i t x=(a • dw+b • dF)+(d • dM+e • df):=hX
    rw [hxD]
    refine (phase_localized_Xi_intrinsic_bound hA hE hD hN hQ hζ ha hb hd he dw dF dM df).trans ?_
    change 4*(E^2*(⟪A dw,dw⟫_ℝ+⟪A dF,dF⟫_ℝ)+(8*D*Q)^2*ζ^2*⟪A dM,dM⟫_ℝ+(8*D*N)^2*ζ^2*⟪A df,df⟫_ℝ)≤_
    unfold D₀
    linarith only [mul_le_mul_of_nonneg_right hZ1 hW,mul_le_mul_of_nonneg_right hZ2 hM₀,mul_le_mul_of_nonneg_right hZ3 hF₀]
  · have heq:g=S.localizedHD φ ℓ:=hg
    rw [heq]
    refine (S.localizedH_intrinsic_row hD hN hQ hDb hφB hφD hQb i hi t x hA).trans ?_
    change 4*(D^2*(⟪A dw,dw⟫_ℝ+⟪A dF,dF⟫_ℝ)+(8*Q)^2*ζ^2*⟪A dM,dM⟫_ℝ+(8*N)^2*ζ^2*⟪A df,df⟫_ℝ)≤_
    unfold D₀
    linarith only [mul_le_mul_of_nonneg_right hZ4 hW,mul_le_mul_of_nonneg_right hZ5 hM₀,mul_le_mul_of_nonneg_right hZ6 hF₀]
end YauGap.Recovery
