module
public import Gap.Recovery.ActualPhaseLocalizedBounds
public import Gap.Recovery.ActualPhaseLocalizedJet
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
set_option maxHeartbeats 2000000

theorem phase_ramp_value_linear {x:ℝ}(hx:0≤x):
    risingCutoff (1/3) (2/3) x≤3*x:=by
  by_cases h:x≤1/3
  · rw [risingCutoff_zero (by norm_num) h]
    positivity
  · exact (risingCutoff_le_one _ _ _).trans (by linarith only [lt_of_not_ge h])

theorem phase_ramp_value_square {x:ℝ}(hx:0≤x):
    risingCutoff (1/3) (2/3) x≤9*x^2:=by
  by_cases h:x≤1/3
  · rw [risingCutoff_zero (by norm_num) h];positivity
  · exact (risingCutoff_le_one _ _ _).trans (by nlinarith only [lt_of_not_ge h,sq_nonneg (x-1/3)])

variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

theorem localizedH_value_bound {φ:ℝ→ℝ}(hφ:∀v,|φ v|≤1){ℓ:ℝ}(i:ℕ)(hi:i∈P.indices)(t:ℝ)(x:Amb (I k).dim):
    |S.localizedH φ ℓ i t x|≤9*(S.second.F i (t,x))^2:=by
  have hF:0≤S.second.F i (t,x):=((S.second.fields i hi).2.2.2.2.1 (t,x)).1
  let m:=localizedMajorValue (r:=r) (p:=p) (k:=k) i x
  let y:=S.second.F i (t,x)
  change |risingCutoff (1/3) (2/3) y*phaseUpperCutoff ℓ m*φ (P.list.f i x)|≤9*y^2
  rw [abs_mul,abs_mul,abs_of_nonneg (risingCutoff_nonneg _ _ _),abs_of_nonneg (phaseUpperCutoff_bound ℓ m).1]
  have h1:=mul_le_of_le_one_right (risingCutoff_nonneg (1/3) (2/3) y) (phaseUpperCutoff_bound ℓ m).2
  have h2:=mul_le_of_le_one_right (mul_nonneg (risingCutoff_nonneg (1/3) (2/3) y) (phaseUpperCutoff_bound ℓ m).1) (hφ (P.list.f i x))
  exact (h2.trans h1).trans (phase_ramp_value_square hF)

/-- The regularized localized H derivative is paid by the same two
stationary weighted norms and true F derivative as the residual factor. -/
theorem localizedH_intrinsic_row {φ:ℝ→ℝ}{ℓ D N Q:ℝ}
    (hD:0≤D)(hN:0≤N)(hQ:0≤Q)
    (hχ:∀v,|deriv (risingCutoff (1/3) (2/3)) v|≤D)
    (hφB:∀v,|φ v|≤1)(hφD:∀v,|deriv φ v|≤N)
    (hθD:∀v,|deriv (phaseUpperCutoff ℓ) v|≤Q)
    (i:ℕ)(hi:i∈P.indices)(t:ℝ)(x:Amb (I k).dim)
    (hA:∀z,0≤⟪(I k).A x z,z⟫_ℝ):
    let A:=(I k).A x
    let ζ:=(P.sec10w i t x+S.second.F i (t,x))/2
    let dw:=S.wJets.d i t x
    let dF:=S.second.G i (t,x)
    let dM:=localizedMajorGradient (r:=r) (p:=p) (k:=k) i x
    let df:=gradS (P.list.f i) x
    ⟪A (S.localizedHD φ ℓ i t x),S.localizedHD φ ℓ i t x⟫_ℝ≤
      4*(D^2*(⟪A dw,dw⟫_ℝ+⟪A dF,dF⟫_ℝ)+(8*Q)^2*ζ^2*⟪A dM,dM⟫_ℝ+
      (8*N)^2*ζ^2*⟪A df,df⟫_ℝ):=by
  intro A ζ dw dF dM df
  let u:=risingCutoff (1/3) (2/3) (S.second.F i (t,x))
  let v:=phaseUpperCutoff ℓ (localizedMajorValue (r:=r) (p:=p) (k:=k) i x)
  let f:=P.list.f i x
  let b:=φ f*v*deriv (risingCutoff (1/3) (2/3)) (S.second.F i (t,x))
  let d:=φ f*u*deriv (phaseUpperCutoff ℓ) (localizedMajorValue (r:=r) (p:=p) (k:=k) i x)
  let e:=u*v*deriv φ f
  have hF:0≤S.second.F i (t,x):=((S.second.fields i hi).2.2.2.2.1 (t,x)).1
  have hw:0≤P.sec10w i t x:=(activationWeight_le_one K _).1
  have hζ:0≤ζ:=by dsimp [ζ];positivity
  have hu:0≤u:=risingCutoff_nonneg _ _ _
  have hv:v∈Icc (0:ℝ) 1:=phaseUpperCutoff_bound _ _
  have huζ:u≤8*ζ:=(phase_ramp_value_linear hF).trans (by unfold ζ;linarith only [hw,hF])
  have hb:|b|≤D:=by
    unfold b
    rw [abs_mul,abs_mul,abs_of_nonneg hv.1]
    have h1:=mul_le_mul (hφB f) hv.2 hv.1 (by norm_num)
    exact (mul_le_mul (h1.trans_eq (by norm_num)) (hχ _) (abs_nonneg _) (by norm_num)).trans_eq (one_mul D)
  have hd:|d|≤8*(1:ℝ)*Q*ζ:=by
    unfold d
    rw [abs_mul,abs_mul,abs_of_nonneg hu]
    have hh:|φ f| * u≤8*ζ:=(mul_le_mul_of_nonneg_right (hφB f) hu).trans (by simpa using huζ)
    exact (mul_le_mul hh (hθD _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have he:|e|≤8*(1:ℝ)*N*ζ:=by
    unfold e
    rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv.1]
    have hh:u*v≤8*ζ:=(mul_le_of_le_one_right hu hv.2).trans huζ
    exact (mul_le_mul hh (hφD f) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h:=phase_localized_Xi_intrinsic_bound hA hD (show 0≤(1:ℝ) by norm_num) hN hQ hζ
    (show |(0:ℝ)|≤D by simpa using hD) hb hd he dw dF dM df
  change ⟪A (b • dF+d • dM+e • df), b • dF+d • dM+e • df⟫_ℝ≤_
  simpa only [zero_smul,zero_add,mul_one,←add_assoc] using h
end ActualPhaseP18Data
end YauGap.Recovery
