module
public import Gap.Recovery.ActualPhaseP31FixedFamily
public import Gap.Recovery.ActualPhaseP31DynamicProjection
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {Bwide:∀i∈P.indices,Transport.Range (P.Q i) (1/256:ℝ) 64 T}
  {Pgrad Pang:ℝ}

def P31FixedMarkerM (c:ℕ→ℝ)(L:NNReal)(ℓ:ℕ):ℝ:=
  let a:=c ℓ*((coefficientOrderParameters L ℓ).θ)^4
  let B:=baseMaskPointwiseBound ℓ
  let ε:=(coefficientOrderParameters L ℓ).ε/2
  max (1+B+a⁻¹+B^2/a) (max 2 (max (2*B/ε) (max (2*commonBandLength (1/256) 64) (massConstant 64*residence (1/256) 64))))

def P31FixedProjectionBound (c:ℕ→ℝ)(L:NNReal)(ℓ:ℕ)(Ptens D Pgrad Pang Ctrace:ℝ):ℝ:=
  let M:=P31FixedMarkerM c L ℓ
  let ε:=(coefficientOrderParameters L ℓ).ε/2
  let H:=commonBandLength (1/256) 64
  4*M*Ptens+8*M*H^2*72+4*M*massConstant 64*residence (1/256) 64*H*72+
    (2*M*(2+2*ε⁻¹)+6*M+4*ε⁻¹*M+8*M*ε⁻¹^2)*(800*commonOrderCostBound L ℓ)+
    (8*M*H+M^2)*P31FisherBudget D Pgrad+M*ε⁻¹*Pang+4*ε⁻¹*M^2*Ctrace

set_option maxHeartbeats 4000000 in
theorem actual_P31_fixed_projection
    (Y:P31SelectedCosts P Bwide Pgrad Pang)
    (hT:T≤1)(hPg:0≤Pgrad)(hPa:0≤Pang)
    {h:ℝ}(hh:h∈Ioc 0 1)
    (Z:∀i(hi:i∈P.indices),CommonOrderSquareTensorData (T:=T) (h:=h) (P.Q i) phaseP31CommonProfile)
    {Ptens:ℝ}(hPt:0≤Ptens)
    (hZ:(∑i∈P.indices.attach,(amplitudeLevel i.val)^2*(Z i.val i.property).cost)≤r.s k*Ptens)
    {D Ctrace:ℝ}(hD:0≤D)(hDeriv:∀x,|deriv phaseP31CommonProfile x|≤D)(hTrace:0≤Ctrace)
    (hTr:(∑i∈P.indices.attach,P.list.weight i.val*(∫⁻x,ENNReal.ofReal (Y.W₀ i.val x*⟪(I k).A x
       (roundH2Gradient (∫t,actualP31CommonGraph (Y.J₀ i.val i.property) h t∂logTime T) x),
        roundH2Gradient (∫t,actualP31CommonGraph (Y.J₀ i.val i.property) h t∂logTime T) x⟫_ℝ)∂weighted (I k).ρ))≤ENNReal.ofReal Ctrace)
    {ℓ:ℕ}(hℓ:ℓ∈Finset.Icc 2 J)(hZero:∀l≥P.O.N ℓ,P.O.up ℓ l=0∧P.O.un ℓ l=0)
    (hNorm:(graphClipNorm (p k) (I k).pair (r.s k) (smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩))^2≤4)
    (hL:LipschitzWith L dyadicAmplitudeCutoff)(sgn:Bool):
    recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (directionCost (zero_lt_two.trans_le (I k).dim_ge) (h*t) (I k).ρ (I k).A
       (Y.W₀ i*commonScaleFactor (P.Q i) (phaseP31CommonProfile^2) t) x
       (roundH2Gradient (if sgn then P.O.signedDomain ℓ i else P.O.tailDomain ℓ i) x))∂round (I k).dim)≤
      ENNReal.ofReal (P31FixedProjectionBound c L ℓ Ptens D Pgrad Pang Ctrace):=by
  let n:=(I k).dim
  let ρ:=(I k).ρ
  let A:=(I k).A
  let s:=r.s k
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hs:=r.scale_pos k
  let a:=c ℓ*((coefficientOrderParameters L ℓ).θ)^4
  let B₀:=baseMaskPointwiseBound ℓ
  let ε:=(coefficientOrderParameters L ℓ).ε/2
  let M:=P31FixedMarkerM c L ℓ
  let H:=commonBandLength (1/256) 64
  have hM:2≤M:=by unfold M P31FixedMarkerM;exact (le_max_left _ _).trans (le_max_right _ _)
  have hM₀:0≤M:=by linarith
  have hB₀:0≤B₀:=baseMaskPointwiseBound_nonneg _
  have hε:0<ε:=half_pos (coefficientOrderParameters L ℓ).ε_pos
  have ha:0<a:=mul_pos (hc ℓ) (pow_pos (coefficientOrderParameters L ℓ).θ_pos _)
  have hOld:1+B₀+a⁻¹+B₀^2/a≤M:=le_max_left _ _
  have hB₁:B₀≤M:=by
    have hN:0≤a⁻¹+B₀^2/a:=by positivity
    linarith
  have hB₂:2*B₀/ε≤M:=by unfold M P31FixedMarkerM;exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hMW:2*H≤M:=by unfold M P31FixedMarkerM;exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hMC:massConstant 64*residence (1/256) 64≤M:=by unfold M P31FixedMarkerM;exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  let U i:=if sgn then P.O.signedInput ℓ i else P.O.tailInput ℓ i
  have hS:∀i∈P.indices,∀ᵐx∂round n,((U i).g x=0∧(U i).dg x=0)∨1≤M*(P.Q i).weight x:=by
    intro i hi
    filter_upwards [((actual_P31_fixed_marker_bounds hℓ hZero i hi sgn).2.1)] with x hx
    exact hx.2.imp_right fun h=>h.trans (mul_le_mul_of_nonneg_right hOld (((P.Q i).weight_bounded hs.le).1 x))
  have hG:∀i∈P.indices,∀ᵐx∂round n,((U i).g x)^2≤M*(P.Q i).weight x:=by
    intro i hi
    filter_upwards [((actual_P31_fixed_marker_bounds hℓ hZero i hi sgn).2.1)] with x hx
    exact hx.1.trans (mul_le_mul_of_nonneg_right hOld (((P.Q i).weight_bounded hs.le).1 x))
  have hP:=phaseP31CommonProfile_requirements
  have hR:=actual_P31_fixed_family P.indices P.list.weight P.Q Bwide Y.J₀
    (by norm_num) (by norm_num) hs hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 hD hDeriv hh hT Z Y.W₀
    (fun i _=>Y.hW₀ i) (fun i _=>Y.hW i) (fun i _=>Y.hLaw i) hε hB₀ hM hB₁ hB₂ hMW hMC Y.hUpper
    (fun i=>(U i).G) (fun i=>(U i).g) (fun i=>(U i).dg) (fun i _=>(U i).hG) (fun i _=>(U i).hJet)
    (fun i hi=>(actual_P31_fixed_marker_bounds hℓ hZero i hi sgn).1) hS hG
  have hDom(i:ℕ):(weightedGraphShift hn (p k) (I k).pair.1.continuous (mul_pos hε hs)).symm (U i).G=
    (if sgn then P.O.signedDomain ℓ i else P.O.tailDomain ℓ i):=by cases sgn <;> rfl
  simp_rw [hDom] at hR
  refine hR.trans ?_
  have hm(i:ℕ):P.list.weight i=ENNReal.ofReal (amplitudeLevel i)^2:=rfl
  have hTensor:(∑i∈P.indices.attach,P.list.weight i.val*ENNReal.ofReal (Z i.val i.property).cost)≤ENNReal.ofReal (s*Ptens):=by
    simp_rw [hm,←ENNReal.ofReal_pow (amplitudeLevel_pos _).le]
    rw [P31_real_sum_ofReal P.indices.attach (fun i=>amplitudeLevel i.val^2) (fun i=>(Z i.val i.property).cost)
      (fun _ _=>sq_nonneg _) (fun i _=>add_nonneg (integral_nonneg fun _=>sq_nonneg _) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hZ
  have hp:0<ℓ:=by have :=(Finset.mem_Icc.mp hℓ).1;omega
  have hNormCost:(∑i∈P.indices,(amplitudeLevel i)^2*((U i).norm (I k).pair hs.le)^2)≤800*commonOrderCostBound L ℓ:=by
    cases sgn
    · exact P.O.tail_norm_budget hp hZero hNorm hL P.indices
    · exact (P.O.signed_norm_budget hp hZero hNorm hL P.indices).trans (by linarith only [(commonOrderCostBound_pos L ℓ).le])
  have hE:(∑i∈P.indices.attach,P.list.weight i.val*ENNReal.ofReal
       (s*(∫x,‖(U i.val).dg x‖^2∂round n)+(∫x,weakStressEnergyDensity A (U i.val).dg x∂weighted ρ)))≤ENNReal.ofReal (800*commonOrderCostBound L ℓ):=by
    have he(i:ℕ):((U i).norm (I k).pair hs.le)^2=s*(∫x,‖(U i).dg x‖^2∂round n)+(∫x,weakStressEnergyDensity A (U i).dg x∂weighted ρ):=(U i).norm_sq (I k).pair hs.le
    simp_rw [←he,hm,←ENNReal.ofReal_pow (amplitudeLevel_pos _).le]
    rw [Finset.sum_attach P.indices (fun i=>ENNReal.ofReal (amplitudeLevel i^2)*ENNReal.ofReal (((U i).norm (I k).pair hs.le)^2))]
    rw [P31_real_sum_ofReal P.indices (fun i=>amplitudeLevel i^2) (fun i=>((U i).norm (I k).pair hs.le)^2)
       (fun _ _=>sq_nonneg _) (fun _ _=>sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hNormCost
  have hFB:0≤P31FisherBudget D Pgrad:=by unfold P31FisherBudget;have hH:=commonBandLength_nonneg (by norm_num : (0:ℝ)<1/256) (by norm_num : (1/256:ℝ)≤64);positivity
  have hCosts:=actual_P31_fixed_cost_sum P.indices P.list.weight P.Q Bwide Y.J₀
     (by norm_num) (by norm_num) hs hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 hh Z Y.W₀ (fun i=>(U i).dg) Y.hUpper
     (K₀:=s*Ptens) (K₁:=s*72) (K₂:=72) (K₃:=800*commonOrderCostBound L ℓ) (K₄:=P31FisherBudget D Pgrad) (K₅:=s*Pang) (K₆:=Ctrace)
     hTensor Y.defect (by simpa only [ENNReal.ofReal_ofNat] using Y.base) hE (Y.fisher_bound hPg hDeriv).1
     (by rw [mul_comm s];exact (Y.angle h hh).1) hTr
  refine (Finset.sum_le_sum fun i _=>mul_le_mul' le_rfl (hCosts i)).trans_eq ?_
  exact P31_fixed_coeff_normalize hs hε hM₀ (by norm_num) (by norm_num) hPt (by norm_num) (by norm_num)
    (mul_nonneg (by norm_num) (commonOrderCostBound_pos L ℓ).le) hFB hPa hTrace
end YauGap.Recovery
