module
public import Gap.Recovery.ActualPhaseOscillatingRatio
public import Gap.Recovery.ActualPhaseOscillatingScalarMultiplier
public import Gap.Recovery.ActualPhaseOscillatingCurlSquare
public import Gap.Recovery.Section10.ActualPhaseNonoscillatoryCurl
public import Gap.Recovery.Section10.ActualPhaseP27Costs

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
set_option maxHeartbeats 4000000

/-- Actual P26 oscillating curl row, with its frequency-dependent
P25 remainder explicitly separated. R depends on the original activation
only; frequency enters Q and the vanishing P25 cost, not the leading Fisher term. -/
theorem selected_phase_oscillating_curl_row_uniform
    (L : NNReal) (j : ℕ) (hj : 2≤j) (c : ℕ→ℝ) (hc : ∀ j,0<c j) {K : ℝ} (hK : 0<K) :
    ∃ R≥0,∀ {φ ψ : ℝ→ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
      (hφB : ∀ v,|φ v|≤1)
      (hψv : ∀ v,1/4≤v→|v|≤3→ψ v=1/v)
      (hψd : ∀ v,1/4<v→|v|≤3→deriv ψ v=-(v^2)⁻¹)
      {N M A₀ : ℝ} (hN : 0≤N) (hM : 0≤M) (hA₀ : 0≤A₀)
      (hξB : ∀ v,|(φ*ψ) v|≤N) (hξD : ∀ v,|deriv (φ*ψ) v|≤M)
      (hθB : ∀ v,|(deriv φ-φ*ψ) v|≤A₀),
    ∃ Q≥0,∀ (I : ℕ→Input) {B : ℝ} (r : CommonTestResponses I B)
      (p : ∀ k,RoundDensityBounds (I k).ρ) (Nmin : ℕ→ℕ) {J k : ℕ} {T α : ℝ}
      (hJ : j≤J) (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (IW : ∀ i∈P.indices,Transport.Range (P.Q i) (1/256) 64 T)
      (IN : ∀ i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
      (i : ℕ) (hi : i∈P.indices) {t b : ℝ} (ht : t∈Ioc 0 T) (ht₁ : t≤1) (hb : b∈Ioc 0 1)
      (N₀ : PhaseNormalSampling (I k).A),
      let n := (I k).dim; let hn : 0<n := zero_lt_two.trans_le (I k).dim_ge
      let s := r.s k; let τ := weighted (I k).ρ
      let Z := p27Z (P:=P) i t; let V := p27Y (P:=P) i t
      let F := ∫ x,⟪(I k).A x (S.wJets.d i t x),S.wJets.d i t x⟫_ℝ ∂τ
      let m := phaseOscillating (P:=P) φ i t
      let dm := S.phaseOscillatingD φ i t
      let d := gradS (P.list.f i)
      let θ := phaseOscillating (P:=P) (deriv φ-φ*ψ) i t
      let U := phaseProjectedDualNorm t (phaseProjectedCharge (I k).ρ N₀ θ d)
      let J₁ := 60*((3*N+2*Real.sqrt (2*Q))^2*Z+4*N^2*s^2*t*V+
        2*Components.traceConstant 16*s*b^(49/100:ℝ)*(R*F))+8*U^2
      ∃ hm : VolumeHOne m dm,∀ Y : Amb n→RankThree n,ContDiff ℝ ∞ Y→TangentRankThree Y→
      (roundRankThreePair n (weakAnnulusNormalCurl hn (I k).pair (hm.1.toLp m) (hm.2.1.toLp dm)) Y)^2≤
        J₁*(∫ x,(b*t)⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n) := by
  obtain ⟨R₀,hR₀,hRamp⟩ := risingCutoff_deriv_bound (by norm_num : (1/3:ℝ)<2/3)
  let v := c j*(1/4:ℝ)^4
  have hv : 0<v := mul_pos (hc j) (by norm_num)
  let R := R₀^2/v
  have hR : 0≤R := by unfold R;positivity
  refine ⟨R,hR,?_⟩
  intro φ ψ hφ hψ hφB hψv hψd N M A₀ hN hM hA₀ hξB hξD hθB
  obtain ⟨Q,hQ,hMul⟩ := selected_phase_oscillating_scalar_multiplier L j hj c hc hK
    (hφ.mul hψ) hN hM hξB hξD
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (show ContDiff ℝ ((∞:ℕ∞ω)+1) φ by simpa using hφ).deriv'
  have hθ := hφ'.sub (hφ.mul hψ)
  refine ⟨Q,hQ,?_⟩
  intro I B r p Nmin J k T α hJ P IW IN δ C hδ S i hi t b ht ht₁ hb N₀ n hn s τ Z V F m dm d θ U J₁
  let f := P.list.f i
  let ξ := phaseOscillating (P:=P) (φ*ψ) i t
  let dξ := S.phaseOscillatingD (φ*ψ) i t
  let d₀ := S.phaseCutoffD φ i t
  let d₁ x := θ x • d x
  let E := P.phaseSupportBand i t
  let l := b*t
  have hs : 0<s := r.scale_pos k
  have hl : 0<l := mul_pos hb.1 ht.1
  have hlt : l≤t := mul_le_of_le_one_left ht.1.le hb.2
  have hsmall := hlt.trans ht₁
  have hm := S.phaseOscillating_jet hφ i hi ht
  have hξ := S.phaseOscillating_jet (hφ.mul hψ) i hi ht
  have hξB' : ∀ᵐ x ∂round n,|ξ x|≤N := Eventually.of_forall fun x=>phaseOscillating_bound hξB i t x
  have hξSupp : ∀ᵐ x ∂round n,x∉E→ξ x=0∧dξ x=0 := by
    filter_upwards [S.phaseOscillating_support (hφ.mul hψ) i hi ht] with x hx hOut
    apply hx
    by_contra! hW
    have hW' : activationWeight K (P.ctx i t x)≠0 := (lt_trans (by norm_num : 0<(1/4:ℝ)) hW).ne'
    obtain ⟨h₀,_,_,_,h₄⟩ := activationWeight_support hK hW'
    apply hOut
    have he : (P.ctx i t x) 0=r.a k x/amplitudeLevel i := rfl
    refine ⟨by rw [←he];exact ⟨by linarith only [h₀.1],by linarith only [h₀.2]⟩,?_⟩
    exact ⟨(le_div_iff₀ hs).mp (by change (1/8:ℝ)≤(P.ctx i t x) 4;linarith only [h₄.1]),
      (div_le_iff₀ hs).mp (by change (P.ctx i t x) 4≤(16:ℝ);linarith only [h₄.2])⟩
  have hAlg := S.phase_oscillating_ratio_exact hK hφ hψ hψv hψd i hi ht
  have hMul' : ∀ {η : Amb n→ℝ},ContDiff ℝ ∞ η→
      (∫ x,η x^2*‖dξ x‖^2 ∂round n)≤Q*(∫ x,l⁻¹*η x^2+‖gradS η x‖^2 ∂round n) := by
    apply shorter_scalar_multiplier hn hl hlt hQ
    intro η hη
    have h := hMul I r p Nmin hJ P IW IN S i hi ht ht₁ η hη
    change (∫ x,‖dξ x‖^2*η x^2 ∂round n)≤Q*(∫ x,t⁻¹*η x^2+‖gradS η x‖^2 ∂round n) at h
    rw [show (fun x=>‖dξ x‖^2*η x^2)=(fun x=>η x^2*‖dξ x‖^2) from funext fun x=>mul_comm _ _] at h
    exact h
  obtain ⟨hd₀τ,hBand,hZero,hFisher,hFbound⟩ := S.phaseCutoff_fisher_row
    (Finset.mem_Icc.mpr ⟨hj,hJ⟩) hK hφ.continuous hφB hR₀ hRamp i hi ht
  let hf := P.list.f_smooth i
  have hd₀ : MemLp d₀ 2 (round n) := memLp_round_bdd_smul
    (hφ.continuous.comp hf.continuous).aestronglyMeasurable (S.phaseActivation_jet i hi ht).2.1
    (Eventually.of_forall fun _=>hφB _)
  have hdTan : ∀ᵐ x ∂round n,⟪d₀ x,x⟫_ℝ=0 := by
    filter_upwards [volumeHOne_gradient_tangent hn (S.phaseActivation_jet i hi ht)] with x hx
    change ⟪φ (f x) • S.phaseActivationD i t x,x⟫_ℝ=0
    rw [real_inner_smul_left,hx,mul_zero]
  have hθB' : ∀ᵐ x ∂round n,|θ x|≤A₀ := Eventually.of_forall fun x=>phaseOscillating_bound hθB i t x
  have hθm : Measurable θ := phaseOscillating_measurable hθ.continuous.measurable i t
  have hdC : Continuous d := (contDiff_gradS hf).continuous
  have hd₁ : MemLp d₁ 2 (round n) := memLp_round_bdd_smul hθm.aestronglyMeasurable
    (memLp_roundSupport (round_support n) hdC) hθB'
  have hU := phase_projected_charge_memLp hn (p k) (I k).pair N₀ hθm hA₀ hθB' hdC
    (fun x hx=>proj_tangent hn hx _)
  refine ⟨hm,?_⟩
  intro Y hY hTan
  rw [weakAnnulusNormalCurl_pair hn (I k).pair hm Y]
  let Y₀ : SmoothRankThreeFields n := ⟨Y,hY⟩
  let Y₁ : SmoothTangentRankThree n := ⟨Y,hY,hTan⟩
  have ha := phase_leading_curl_split_budget (I k).dim_ge (IN i hi) ht hb hsmall hf hm hξ hN hQ
    hξB' (P.phasePredecessor i) (P.phasePredecessor_charge i) hAlg.1 hAlg.2.1 E
    (P.phaseSupportBand_measurable i t) hξSupp hAlg.2.2 hd₀ hd₁ hdTan hBand hZero hFisher
    (fun {η} hη=>hMul' hη) Y₀ hTan
  have hW := phase_projected_wedge_dual_bound hn hl hlt N₀ hU Y₁
  let JF := ∫ x,currentFisher (I k).A d₀ (P.Q i).weight x ∂τ
  have hZ : 0≤Z := integral_nonneg fun _=>sq_nonneg _
  have hV : 0≤V := integral_nonneg fun _=>sq_nonneg _
  have hPSD : ∀ᵐ x ∂τ,∀ d : Amb n,0≤⟪(I k).A x d,d⟫_ℝ := (I k).pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1
  have hF : 0≤F := integral_nonneg_of_ae (hPSD.mono fun x hx=>hx _)
  have hJF : 0≤JF := integral_nonneg_of_ae (hPSD.mono fun x hx=>div_nonneg (hx _) (((P.Q i).weight_bounded hs.le).1 x))
  have hTr : 0≤Components.traceConstant 16 := Components.traceConstant_nonneg (by norm_num)
  have hbpos : 0<b := hb.1
  have hFbound' : Real.sqrt (2*Components.traceConstant 16*s*b^(49/100:ℝ)*JF)≤
      Real.sqrt (2*Components.traceConstant 16*s*b^(49/100:ℝ)*(R*F)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hFbound (by positivity))
  let Cost := ∫ x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n
  have hCost : 0≤Cost := integral_nonneg fun _=>add_nonneg
    (mul_nonneg (inv_nonneg.mpr hl.le) (sq_nonneg _)) (Finset.sum_nonneg fun _ _=>sq_nonneg _)
  have hJ := rankThree_tangent_jet_upper hn hl hsmall Y₀ hTan
  have hJ' : ‖rankThreeSobolevJet n l Y₀‖^2≤10*Cost := by
    simpa only [Cost,Y₀,add_comm] using hJ
  have hH : rankThreeCovariantHOne l Y₁.val=Real.sqrt Cost := by
    unfold rankThreeCovariantHOne Cost
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun _=>add_comm _ _
  rw [hH] at hW
  apply phase_oscillating_curl_squared_budget hN hQ hs.le ht.1.le hb hZ hV (mul_nonneg hR hF) hCost
    (norm_nonneg _) hJ' (phaseProjectedDualNorm_nonneg _ _)
  change _≤((3*N+2*Real.sqrt (2*Q))*Real.sqrt Z+2*s*N*Real.sqrt l*Real.sqrt V+
    Real.sqrt (2*Components.traceConstant 16*s*b^(49/100:ℝ)*JF))*‖rankThreeSobolevJet n l Y₀‖+
    |∫ x, (I k).ρ x*⟪Y₁.val x,Geometry.wedgeRankThree (θ x • d x) (complement ((I k).A) x)⟫_ℝ ∂round n| at ha
  exact ha.trans (add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl hFbound') (norm_nonneg _)) hW)

end YauGap.Recovery
