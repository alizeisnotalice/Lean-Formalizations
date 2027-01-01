module
public import R604.ActualFlatGridWall

@[expose] public section
namespace R604
open MeasureTheory Set Filter Metric FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

def flatLayerEmbed {k m:ℕ} (hm:0<m) (q:Fin k→Fin m):Fin (k+1)→Fin m:=
  Fin.cases ⟨0,hm⟩ q

def flatGridLayer (k m:ℕ) (hm:0<m):Finset (Fin (k+1)→Fin m):=by
  classical
  exact Finset.univ.image (flatLayerEmbed hm)

theorem flatLayerEmbed_injective {k m:ℕ} (hm:0<m):
    Function.Injective (flatLayerEmbed (k:=k) hm):=by
  intro q q' h
  funext i
  exact congrFun h i.succ

theorem flatGridLayer_card (k m:ℕ) (hm:0<m):
    (flatGridLayer k m hm).card=m^k:=by
  unfold flatGridLayer
  rw [Finset.card_image_of_injective _ (flatLayerEmbed_injective hm)]
  simp

theorem flatGridLayer_first {k m:ℕ} {hm:0<m} {q:Fin (k+1)→Fin m}
    (hq:q∈flatGridLayer k m hm):(q 0).val=0:=by
  classical
  obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hq
  rfl

def flatGridRefFrequency (k m:ℕ):Ambient (k+2):=
  WithLp.toLp 2 (Fin.cases (-1/(2*(m:ℝ))) (fun i:Fin (k+1)=>if i=0 then 1 else 0))

theorem flatGridRefPhase (k m:ℕ) (z:Ambient (k+1)):
    flatPhase (flatGridRefFrequency k m) z=z 0-1/(2*(m:ℝ)):=by
  unfold flatPhase flatGridRefFrequency
  change -1/(2*(m:ℝ))+∑i:Fin (k+1),(if i=0 then 1 else 0)*z i=_
  simp [ite_mul,sub_eq_add_neg,add_comm]
  by_cases hm:m=0
  · simp [hm]
  · field_simp [show (m:ℝ)≠0 by exact_mod_cast hm] <;> ring

def flatGridLowPoint {k m:ℕ} (q:Fin (k+1)→Fin m):Ambient (k+1):=
  flatGridCenter q + (-(1/(4*(m:ℝ)))) • flatCoordinate 0

def flatGridHighPoint {k m:ℕ} (q:Fin (k+1)→Fin m):Ambient (k+1):=
  flatGridCenter q + (1/(4*(m:ℝ))) • flatCoordinate 0

theorem flatLayer_points {k m:ℕ} (hm:0<m) {q:Fin (k+1)→Fin m}
    (hq:q∈flatGridLayer k m hm):
    flatGridLowPoint q∈flatGridCell q ∧ flatGridHighPoint q∈flatGridCell q ∧
    flatPhase (flatGridRefFrequency k m) (flatGridLowPoint q)<0 ∧
    0<flatPhase (flatGridRefFrequency k m) (flatGridHighPoint q):=by
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hQ:=flatGridLayer_first hq
  have hC:flatGridCenter q 0=1/(2*(m:ℝ)):=by
    change (((q 0).val:ℝ)+1/2)/(m:ℝ)=_
    rw [hQ,Nat.cast_zero,zero_add]
    ring
  have hP:0<1/(4*(m:ℝ)):=by positivity
  have hN:0<1/(2*(m:ℝ)):=by positivity
  have hRel:1/(2*(m:ℝ))=2*(1/(4*(m:ℝ))):=by ring
  have hOne:1/(m:ℝ)=4*(1/(4*(m:ℝ))):=by ring
  refine ⟨?_,?_,?_,?_⟩
  · unfold flatGridLowPoint
    apply flatGridCell_shift q (flatGridCenter_mem hm q) 0
    · rw [hQ,Nat.cast_zero,zero_div,hC,hRel];linarith
    · rw [hQ,Nat.cast_zero,zero_add,hOne,hC,hRel];linarith
  · unfold flatGridHighPoint
    apply flatGridCell_shift q (flatGridCenter_mem hm q) 0
    · rw [hQ,Nat.cast_zero,zero_div,hC,hRel];linarith
    · rw [hQ,Nat.cast_zero,zero_add,hOne,hC,hRel];linarith
  · rw [flatGridRefPhase]
    simp [flatGridLowPoint,flatCoordinate,PiLp.add_apply,PiLp.smul_apply,hC]
    trace_state; positivity
  · rw [flatGridRefPhase]
    change 0<flatGridCenter q 0+(1/(4*(m:ℝ)))*1-1/(2*(m:ℝ))
    rw [hC];linarith

/-- Genuine common positive-measure frequency ball meeting every cell
of one horizontal layer of the exact polynomial partition. -/
theorem flatGrid_common_frequency_ball (k m:ℕ) (hm:0<m):
    ∃R:ℝ,0<R ∧ ∀q∈flatGridLayer k m hm,
       ball (flatGridRefFrequency k m) R⊆flatGridFrequency q:=by
  classical
  let J:=flatGridLayer k m hm
  let U:Set (Ambient (k+2)):=⋂q:{q:Fin (k+1)→Fin m//q∈J},
    {ξ|flatPhase ξ (flatGridLowPoint q.val)<0}∩{ξ|0<flatPhase ξ (flatGridHighPoint q.val)}
  have hU:IsOpen U:=isOpen_iInter_of_finite fun q=>
    (isOpen_lt (flatPhase_continuous_frequency _) continuous_const).inter (isOpen_lt continuous_const (flatPhase_continuous_frequency _))
  have hX:flatGridRefFrequency k m∈U:=by
    apply mem_iInter.mpr
    intro q
    exact (flatLayer_points hm q.property).2.2
  obtain ⟨R,hR,hRU⟩:=Metric.isOpen_iff.mp hU _ hX
  refine ⟨R,hR,?_⟩
  intro q hq ξ hξ
  have H:ξ∈U:=hRU hξ
  have H':ξ∈{ξ|flatPhase ξ (flatGridLowPoint q)<0}∩{ξ|0<flatPhase ξ (flatGridHighPoint q)}:=
    mem_iInter.mp H ⟨q,hq⟩
  have hs:=flatLayer_points hm hq
  exact flatGridFrequency_of_signs q hs.1 hs.2.1 H'.1 H'.2

/-- Complete actual flat-grid sharpness construction for the geometric
projection family from Section 9. Here parameter dimension is k+1,
wall degree at most (k+1)(m−1), and attained overlap m^k. -/
theorem actual_flat_grid_projection_sharp (k m:ℕ) (hm:0<m):
    (flatGridPolynomial (k+1) m).totalDegree≤(k+1)*(m-1) ∧
    (∀q:Fin (k+1)→Fin m,flatGridCell q=connectedComponentIn (flatGridComplement (k+1) m) (flatGridCenter q)) ∧
    ∃f:AmbientL2 (k+2),0<‖f‖ ∧
      (m:ℝ)^k*‖f‖^2≤∑q:Fin (k+1)→Fin m,
        ‖actualFrequencyProjection (k+2) (flatGridFrequency q) (flatGridFrequency_measurable hm q) f‖^2:=by
  obtain ⟨R,hR,hCommon⟩:=flatGrid_common_frequency_ball k m hm
  let U:=ball (flatGridRefFrequency k m) R
  have hU:MeasurableSet U:=measurableSet_ball
  have hU0:0<volume U:=measure_ball_pos _ _ hR
  have hUf:volume U≠⊤:=measure_ball_lt_top.ne
  obtain ⟨f,hf,H⟩:=actual_projection_common_patch (k+2) Finset.univ (flatGridLayer k m hm)
    (Finset.subset_univ _) flatGridFrequency (flatGridFrequency_measurable hm) hU hU0 hUf hCommon
  refine ⟨flatGridPolynomial_degree _ _,flatGridCell_component hm, f,hf,?_⟩
  rw [flatGridLayer_card k m hm,Nat.cast_pow] at H
  exact H

end
end R604
