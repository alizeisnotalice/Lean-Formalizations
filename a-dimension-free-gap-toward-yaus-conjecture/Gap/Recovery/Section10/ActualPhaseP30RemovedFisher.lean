module
public import Gap.Recovery.Section10.ActualPhaseP30CutoffScalar
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseSecondMarkerData
variable (S:ActualPhaseSecondMarkerData P δ C hδ)
def phaseRemovedD (φ:ℝ→ℝ)(ℓ:ℝ)(i:ℕ)(t:ℝ)(x:Amb (I k).dim):Amb (I k).dim:=
  ((1-phaseUpperCutoff ℓ (localizedMajorValue (r:=r) (p:=p) (k:=k) i x))*
    risingCutoff (1/3) (2/3) (S.F i (t,x))*deriv φ (P.list.f i x)) • gradS (P.list.f i) x
set_option maxHeartbeats 1000000 in
theorem phaseRemovedD_fisher_bound {φ:ℝ→ℝ}{D:ℝ}(hD:0≤D)(hd:∀v,|deriv φ v|≤D)
    (hSupport:∀v,4 < |v|→deriv φ v=0){ℓ:ℝ}(hℓ:0<ℓ)
    (i:ℕ)(hi:i∈P.indices)(t:ℝ):
    ∀ᵐ x∂weighted (I k).ρ,
      weakFisherDensity (I k).A (S.enlargedValue i t) (S.phaseRemovedD φ ℓ i t) x≤
      27*D^2*((amplitudeLevel i)⁻¹)^2*
      ({x | |P.list.f i x|≤4 ∧ ℓ<localizedMajorValue (r:=r) (p:=p) (k:=k) i x}).indicator
        (fun x=>S.F i (t,x)) x*
      ⟪(I k).A x (gradS (r.a k) x),gradS (r.a k) x⟫_ℝ:=by
  filter_upwards [(I k).pair.2.2.1.2.2.2.1] with x hA
  let F:=S.F i (t,x)
  let V:=S.enlargedValue i t x
  let a:=P.list.f i x
  let m:=localizedMajorValue (r:=r) (p:=p) (k:=k) i x
  let θ:=phaseUpperCutoff ℓ m
  let χ:=risingCutoff (1/3) (2/3) F
  let d:=deriv φ a
  let h:=(1-θ)*χ*d
  let E:=⟪(I k).A x (gradS (r.a k) x),gradS (r.a k) x⟫_ℝ
  have hE:0≤E:=hA.2.2.1 _
  have hF:F∈Icc (0:ℝ) 1:=(S.fields i hi).2.2.2.2.1 (t,x)
  have hV:F^2≤V:=by
    unfold V enlargedValue
    rw [←P.phasePsiRoot_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hScalar:=phase_P30_removed_phase_coeff (m:=m) hℓ hF hV hD (hd a) (hSupport a)
  change h^2≤V*(if |a|≤4∧ℓ<m then 27*D^2*F else 0) at hScalar
  have hGrad:gradS (P.list.f i) x=(amplitudeLevel i)⁻¹ • gradS (r.a k) x:=by
    change gradS ((amplitudeLevel i)⁻¹ • r.a k) x=_
    rw [gradS_smul _ (r.smooth k).2.1,Pi.smul_apply]
  unfold weakFisherDensity phaseRemovedD
  change ⟪(I k).A x (h • gradS (P.list.f i) x),h • gradS (P.list.f i) x⟫_ℝ/V≤_
  rw [hGrad,smul_smul,map_smul,real_inner_smul_left,real_inner_smul_right]
  change h*((amplitudeLevel i)⁻¹)*(h*((amplitudeLevel i)⁻¹)*E)/V≤_
  have hEq:h*((amplitudeLevel i)⁻¹)*(h*((amplitudeLevel i)⁻¹)*E)/V=(h^2/V)*((amplitudeLevel i)⁻¹)^2*E:=by ring
  rw [hEq]
  have hDiv:(h^2/V)≤(if |a|≤4∧ℓ<m then 27*D^2*F else 0):=by
    by_cases hv:V=0
    · rw [hv,div_zero];split
      · exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg D)) hF.1
      · exact le_rfl
    · have hv':0<V:=lt_of_le_of_ne ((sq_nonneg F).trans hV) (Ne.symm hv)
      exact (div_le_iff₀ hv').mpr (by simpa only [mul_comm V _] using hScalar)
  have hBound:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDiv (sq_nonneg ((amplitudeLevel i)⁻¹))) hE
  by_cases hh:|a|≤4∧ℓ<m
  · rw [if_pos hh] at hBound
    rw [Set.indicator_of_mem (show x∈{x | |P.list.f i x|≤4∧ℓ<localizedMajorValue (r:=r) (p:=p) (k:=k) i x} from hh)]
    exact hBound.trans_eq (by dsimp [F];ring)
  · rw [if_neg hh,zero_mul,zero_mul] at hBound
    rw [Set.indicator_of_notMem (show x∉{x | |P.list.f i x|≤4∧ℓ<localizedMajorValue (r:=r) (p:=p) (k:=k) i x} from hh),mul_zero,zero_mul]
    exact hBound
end ActualPhaseSecondMarkerData
end YauGap.Recovery
