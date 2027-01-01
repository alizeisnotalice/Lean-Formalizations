module
public import Gap.Recovery.ActualPhaseP31SelectedTrace
public import Gap.Recovery.ActualPhaseP31MarkerDomains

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
  {δ C₁:ℝ}{hδ:0<δ}

theorem actual_P31_dynamic_energy (S:ActualPhaseP18Data P δ C₁ hδ):
    recoveryBracket P.indices P.list.weight T (fun i t=>ENNReal.ofReal
       ((∫x,r.s k*‖S.wJets.d i t x‖^2∂round (I k).dim)+(∫x,weakStressEnergyDensity (I k).A (S.wJets.d i t) x∂weighted (I k).ρ)))≤ENNReal.ofReal C₁:=by
  let μ:=round (I k).dim
  let τ:=weighted (I k).ρ
  have hs:=r.scale_pos k
  apply le_trans _ S.combinedBudget
  refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=S.wJets.formCost) ?_).trans ?_
  · intro i hi
    filter_upwards [ae_time T] with t ht
    have hD:MemLp (S.wJets.d i t) 2 μ:=(S.wJets.hJet i hi t ht).2.1
    have hDT:MemLp (S.wJets.d i t) 2 τ:=hD.of_measure_le_smul ENNReal.ofReal_ne_top (p k).weighted_le
    have hS:=weak_stress_energy_integrable (I k).pair hDT
    have hA:0≤ᵐ[τ] fun x=>weakStressEnergyDensity (I k).A (S.wJets.d i t) x:=
      ((I k).pair.2.2.1.2.2.2.1).mono fun x hx=>hx.2.2.1 _
    have hV:= (hD.integrable_norm_pow (p:=2) (by norm_num)).const_mul (r.s k)
    have hPos:0≤ᵐ[μ] fun x=>r.s k*‖S.wJets.d i t x‖^2:=ae_of_all _ fun _=>by positivity
    unfold weakStressEnergyDensity at *
    rw [ENNReal.ofReal_add (integral_nonneg_of_ae hPos) (integral_nonneg_of_ae hA),
      ofReal_integral_eq_lintegral_ofReal hV hPos,ofReal_integral_eq_lintegral_ofReal hS hA]
    unfold ActualPhaseWindowJets.formCost
    exact add_le_add (le_add_of_nonneg_left bot_le) le_rfl
  · exact (le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans
      ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le)))

set_option maxHeartbeats 3400000 in
theorem actual_P31_dynamic_projection
    (S:ActualPhaseP18Data P δ C₁ hδ)(Y:P31SelectedCosts P Bwide Pgrad Pang)
    (hj:j∈Finset.Icc 2 J)(hK:0<K)(hT:T≤1)
    (hPg:0≤Pgrad)(hPa:0≤Pang)(hC₁:0≤C₁)
    {h:ℝ}(hh:h∈Ioc 0 1)
    (Z:∀i(hi:i∈P.indices),CommonOrderSquareTensorData (T:=T) (h:=h) (P.Q i) phaseP31CommonProfile)
    {Ptens:ℝ}(hPt:0≤Ptens)
    (hZ:(∑i∈P.indices.attach,(amplitudeLevel i.val)^2*(Z i.val i.property).cost)≤r.s k*Ptens)
    {D Ctrace:ℝ}(hDeriv:∀x,|deriv phaseP31CommonProfile x|≤D)(hTrace:0≤Ctrace)
    (hTr:recoveryBracket P.indices P.list.weight T (fun i t=>if hi:i∈P.indices then
      ∫⁻x,ENNReal.ofReal (Y.W₀ i x*⟪(I k).A x (roundH2Gradient (actualP31CommonGraph (Y.J₀ i hi) h t) x),
        roundH2Gradient (actualP31CommonGraph (Y.J₀ i hi) h t) x⟫_ℝ)∂weighted (I k).ρ else 0)≤ENNReal.ofReal Ctrace):
    let a:=c j*(3/16:ℝ)^4
    let M:=max (1+1+a⁻¹+1/a) (max 2 (max (2/δ) (massConstant 64)))
    let H:=commonBandLength (1/256) 64
    recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (directionCost (zero_lt_two.trans_le (I k).dim_ge) (h*t) (I k).ρ (I k).A
       (Y.W₀ i*commonScaleFactor (P.Q i) (phaseP31CommonProfile^2) t) x (S.second.G i (t,x)))∂round (I k).dim)≤
     ENNReal.ofReal (4*M*Ptens+8*M*H*72+4*M*massConstant 64*H*72+
        (2*M*(2+2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2)*C₁+
        (8*M+M^2)*P31FisherBudget D Pgrad+M*δ⁻¹*Pang+4*δ⁻¹*M^2*Ctrace):=by
  intro a M H
  let n:=(I k).dim
  let ρ:=(I k).ρ
  let A:=(I k).A
  let s:=r.s k
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hs:0<s:=r.scale_pos k
  have hP:=phaseP31CommonProfile_requirements
  have hM₂:2≤M:=(le_max_left _ _).trans (le_max_right _ _) 
  have hM:0≤M:=by linarith
  have hLM:1+1+a⁻¹+1/a≤M:=le_max_left _ _
  have hMδ:2*(1:ℝ)/δ≤M:=by
    unfold M;rw [mul_one];exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hMC:massConstant 64≤M:=by
    unfold M;exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  let G₀:=S.second.W
  let G:=P.phaseWeight
  let dG:=S.wJets.d
  have hJet:∀i∈P.indices,∀t∈Ioc 0 T,VolumeHOne (G i t) (dG i t):=
    fun i hi t ht=>(actual_P31_dynamic_marker_bounds S hj hK i hi ht).1
  have hRep:∀i∈P.indices,∀t∈Ioc 0 T,G₀ i t=ᵐ[weighted ρ]G i t:=
    fun i hi t ht=>(actual_P31_dynamic_marker_bounds S hj hK i hi ht).2.1
  have hB:∀i∈P.indices,∀t∈Ioc 0 T,∀ᵐx∂round n,|G i t x|≤1:=
    fun i hi t ht=>(actual_P31_dynamic_marker_bounds S hj hK i hi ht).2.2.1
  have hS:∀i∈P.indices,∀t∈Ioc 0 T,∀ᵐx∂round n,(G i t x=0∧dG i t x=0)∨1≤M*(P.Q i).weight x:=by
    intro i hi t ht
    filter_upwards [(actual_P31_dynamic_marker_bounds S hj hK i hi ht).2.2.2.1] with x hx
    exact hx.2.imp_right fun h=>h.trans (mul_le_mul_of_nonneg_right hLM (((P.Q i).weight_bounded hs.le).1 x))
  have hG:∀i∈P.indices,∀t∈Ioc 0 T,∀ᵐx∂round n,(G i t x)^2≤M*(P.Q i).weight x:=by
    intro i hi t ht
    filter_upwards [(actual_P31_dynamic_marker_bounds S hj hK i hi ht).2.2.2.1] with x hx
    exact hx.1.trans (mul_le_mul_of_nonneg_right hLM (((P.Q i).weight_bounded hs.le).1 x))
  have hR:=actual_P31_M22_family_bound P.indices P.list.weight P.Q Bwide Y.J₀
    (by norm_num) (by norm_num) hs hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 hh hT Z Y.W₀
    (fun i _=>Y.hW₀ i) (fun i _=>Y.hW i) hδ zero_le_one hM₂ (by linarith) hMδ hMC Y.hUpper
    G₀ G dG (fun i hi=>S.wJets.hdm i hi) hRep hJet hB hS hG
  let F i t:=(weightedGraphShift hn (p k) (I k).pair.1.continuous (mul_pos hδ hs)).symm (G₀ i t)
  have hEq:recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
    (directionCost hn (h*t) ρ A (Y.W₀ i*commonScaleFactor (P.Q i) (phaseP31CommonProfile^2) t) x (S.second.G i (t,x)))∂round n)=
    recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
    (directionCost hn (h*t) ρ A (Y.W₀ i*commonScaleFactor (P.Q i) (phaseP31CommonProfile^2) t) x (roundH2Gradient (F i t) x))∂round n):=by
    unfold recoveryBracket
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    apply lintegral_congr_ae
    filter_upwards [] with t
    apply lintegral_congr_ae
    filter_upwards [(S.second.fields i hi).2.2.2.2.2.2.2 t |>.2.1] with x hx
    rw [←hx]
  rw [hEq]
  refine hR.trans ?_
  have hTensor:(∑i∈P.indices.attach,P.list.weight i.val*ENNReal.ofReal (Z i.val i.property).cost)≤ENNReal.ofReal (s*Ptens):=by
    have hm(i:ℕ):P.list.weight i=ENNReal.ofReal (amplitudeLevel i)^2:=rfl
    simp_rw [hm,←ENNReal.ofReal_pow (amplitudeLevel_pos _).le]
    rw [P31_real_sum_ofReal P.indices.attach (fun i=>amplitudeLevel i.val^2) (fun i=>(Z i.val i.property).cost)
      (fun _ _=>sq_nonneg _) (fun i _=>add_nonneg (integral_nonneg fun _=>sq_nonneg _) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hZ
  have hFisher:=(Y.fisher_bound hPg hDeriv).1
  have hFB:0≤P31FisherBudget D Pgrad:=by unfold P31FisherBudget;have hH:=commonBandLength_nonneg (by norm_num : (0:ℝ)<1/256) (by norm_num : (1/256:ℝ)≤64);positivity
  have hCosts:=actual_P31_M22_cost_sum_bounds P.indices P.list.weight P.Q Bwide Y.J₀
    (by norm_num) (by norm_num) hs hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 hh Z Y.W₀
    (fun i _=>Y.hW₀ i) (fun i _=>Y.hW i) dG Y.hUpper (K₀:=s*Ptens) (K₁:=s*72) (K₂:=72) (K₃:=C₁)
    (K₄:=P31FisherBudget D Pgrad) (K₅:=s*Pang) (K₆:=Ctrace) hTensor Y.defect (by simpa only [ENNReal.ofReal_ofNat] using Y.base)
    (actual_P31_dynamic_energy S) hFisher (by rw [mul_comm s];exact (Y.angle h hh).1) hTr
  refine (Finset.sum_le_sum fun i _=>mul_le_mul' le_rfl (hCosts i)).trans_eq ?_
  exact actual_P31_M22_coeff_normalized hs hδ hM (by norm_num) (by norm_num) hPt (by norm_num) (by norm_num) hC₁ hFB hPa hTrace
end YauGap.Recovery
