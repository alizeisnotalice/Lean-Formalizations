module
public import Gap.Recovery.Section10.PhaseWedgeCoordinatesGram
public import Gap.Recovery.Section10.ActualPhaseP31WedgeComplete
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Mixed
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP32BaseData
variable {φ:ℝ→ℝ}{hφ:Measurable φ}{hφB:∀v,|φ v|≤1}{h:ℝ}
variable (Y:ActualPhaseP32BaseData P hφ hφB h)

set_option maxHeartbeats 2200000 in
theorem three_wedge_to_P32 (S:ActualPhaseP18Data P δ C hδ)(ℓ:ℕ)(hh:0≤h)
    {A₀ A₁ A₂:ℝ}(hA₀:0≤A₀)(hA₁:0≤A₁)(hA₂:0≤A₂)
    (h₀:recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (r.s k*‖bivector (S.second.G i (t,x)) (roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t) x)‖^2)∂round (I k).dim)≤ENNReal.ofReal A₀)
    (h₁:recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (r.s k*‖bivector (roundH2Gradient (P.O.signedDomain ℓ i) x) (roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t) x)‖^2)∂round (I k).dim)≤ENNReal.ofReal A₁)
    (h₂:recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (r.s k*‖bivector (roundH2Gradient (P.O.tailDomain ℓ i) x) (roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t) x)‖^2)∂round (I k).dim)≤ENNReal.ofReal A₂):
    recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (r.s k*Y.unweightedWedgeCost S ℓ i t x)∂round (I k).dim)≤ENNReal.ofReal (2*(A₀+A₁+A₂)):=by
  let n:=(I k).dim
  let s:=r.s k
  have hs:0<s:=r.scale_pos k
  let f₀ i (z:ℝ×Amb n):=phaseProductGradient S (z.2,i,z.1)
  let f₁ i (z:ℝ×Amb n):=roundH2Gradient (P.O.signedDomain ℓ i) z.2
  let f₂ i (z:ℝ×Amb n):=roundH2Gradient (P.O.tailDomain ℓ i) z.2
  have hf₀(i:ℕ):Measurable (f₀ i):=(phaseProductGradient_measurable S).comp
    (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  have hf₁(i:ℕ):Measurable (f₁ i):=(Lp.stronglyMeasurable (roundH2Gradient (P.O.signedDomain ℓ i))).measurable.comp measurable_snd
  have hf₂(i:ℕ):Measurable (f₂ i):=(Lp.stronglyMeasurable (roundH2Gradient (P.O.tailDomain ℓ i))).measurable.comp measurable_snd
  let D (f:ℕ→ℝ×Amb n→Amb n) i (z:ℝ×Amb n):=ENNReal.ofReal (s*‖bivector (f i z) (Y.grad i z)‖^2)
  have hD(f:ℕ→ℝ×Amb n→Amb n)(hf:∀i,Measurable (f i))(i:ℕ):Measurable (D f i):=by
    unfold D
    simp_rw [bivector_norm_sq_gram]
    exact (((((hf i).norm.pow_const 2).mul ((Y.grad_measurable i).norm.pow_const 2)).sub
      (((hf i).inner (Y.grad_measurable i)).pow_const 2)).const_mul s).ennreal_ofReal
  let G f i t:=∫⁻x,D f i (t,x)∂round n
  have hG(f:ℕ→ℝ×Amb n→Amb n)(hf:∀i,Measurable (f i))(i:ℕ)(hi:i∈P.indices):Measurable (G f i):=
    (hD f hf i).lintegral_prod_right'
  have hE:recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (s*Y.unweightedWedgeCost S ℓ i t x)∂round n)=
      2*(recoveryBracket P.indices P.list.weight T (G f₀)+recoveryBracket P.indices P.list.weight T (G f₁)+
         recoveryBracket P.indices P.list.weight T (G f₂)):=by
    have hEq(i:ℕ)(t:ℝ):(∫⁻x,ENNReal.ofReal (s*Y.unweightedWedgeCost S ℓ i t x)∂round n)=
        2*(G f₀ i t+G f₁ i t+G f₂ i t):=by
      have hM(f:ℕ→ℝ×Amb n→Amb n)(hf:∀i,Measurable (f i)):Measurable (fun x=>D f i (t,x)):=
        (hD f hf i).comp (measurable_const.prodMk measurable_id)
      unfold G
      have hm01:Measurable (fun x=>D f₀ i (t,x)+D f₁ i (t,x)):=(hM f₀ hf₀).add (hM f₁ hf₁)
      rw [←lintegral_add_left (hM f₀ hf₀),←lintegral_add_left hm01,
        ←lintegral_const_mul' _ _ (by norm_num:(2:ℝ≥0∞)≠⊤)]
      apply lintegral_congr
      intro x
      unfold unweightedWedgeCost D f₀ f₁ f₂
      simp_rw [phase_wedge_coordinates_gram]
      let a:=‖bivector (phaseProductGradient S (x,i,t)) (Y.grad i (t,x))‖^2
      let b:=‖bivector (roundH2Gradient (P.O.signedDomain ℓ i) x) (Y.grad i (t,x))‖^2
      let d:=‖bivector (roundH2Gradient (P.O.tailDomain ℓ i) x) (Y.grad i (t,x))‖^2
      have ha:0≤a:=sq_nonneg _
      have hb:0≤b:=sq_nonneg _
      have hd:0≤d:=sq_nonneg _
      change ENNReal.ofReal (s*(2*a+2*b+2*d))=2*(ENNReal.ofReal (s*a)+ENNReal.ofReal (s*b)+ENNReal.ofReal (s*d))
      rw [←ENNReal.ofReal_add (mul_nonneg hs.le ha) (mul_nonneg hs.le hb),
        ←ENNReal.ofReal_add (add_nonneg (mul_nonneg hs.le ha) (mul_nonneg hs.le hb)) (mul_nonneg hs.le hd)]
      calc
        _=ENNReal.ofReal (2*(s*a+s*b+s*d)):=by congr 1;ring
        _=_:=by rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat]
    simp_rw [hEq]
    have hG01:∀i∈P.indices,Measurable (fun t=>G f₀ i t+G f₁ i t):=fun i hi=>(hG f₀ hf₀ i hi).add (hG f₁ hf₁ i hi)
    have hG012:∀i∈P.indices,Measurable (fun t=>G f₀ i t+G f₁ i t+G f₂ i t):=fun i hi=>(hG01 i hi).add (hG f₂ hf₂ i hi)
    rw [recoveryBracket_const_mul _ _ _ hG012,
      recoveryBracket_add _ _ _ hG01,
      recoveryBracket_add _ _ _ (hG f₀ hf₀)]
  have hB(f:ℕ→ℝ×Amb n→Amb n)(V:ℕ→ℝ→Amb n→Amb n)
      (hF:∀i∈P.indices,∀t>0,∀x,f i (t,x)=V i t x):
      recoveryBracket P.indices P.list.weight T (G f)=recoveryBracket P.indices P.list.weight T
        (fun i t=>∫⁻x,ENNReal.ofReal (s*‖bivector (V i t x) (roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t) x)‖^2)∂round n):=by
    unfold recoveryBracket
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    apply lintegral_congr_ae
    filter_upwards [Comparison.ae_time T] with t ht
    apply lintegral_congr_ae
    filter_upwards [Y.grad_ae i t (mul_nonneg hh ht.1.le)] with x hx
    unfold D
    rw [hF i hi t ht.1,hx]
  rw [hE,
    hB f₀ (fun i t x=>S.second.G i (t,x)) (fun i hi t ht x=>by simp [f₀,phaseProductGradient,hi]),
    hB f₁ (fun i _ x=>roundH2Gradient (P.O.signedDomain ℓ i) x) (fun _ _ _ _ _=>rfl),
    hB f₂ (fun i _ x=>roundH2Gradient (P.O.tailDomain ℓ i) x) (fun _ _ _ _ _=>rfl)]
  refine (mul_le_mul' le_rfl (add_le_add (add_le_add h₀ h₁) h₂)).trans_eq ?_
  rw [←ENNReal.ofReal_add hA₀ hA₁,←ENNReal.ofReal_add (add_nonneg hA₀ hA₁) hA₂,
    ←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
end ActualPhaseP32BaseData
end YauGap.Recovery
