module
public import Gap.Recovery.ActualPhaseOscillatingCurlRow
public import Gap.Recovery.ActualPhaseOscillatingCutoffBounds
public import Gap.Recovery.ActualPhaseP26ProjectedTail
public import Gap.Recovery.Section10.ActualPhaseP27CostMeasurable
public import Gap.Recovery.Section10.ActualPhasePredecessorTail

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace Limit
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
set_option maxHeartbeats 4500000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j : ℕ} {K : ℝ}
  {c T₀ α₀ : ℕ→ℝ} {hc : ∀ j,0<c j}
  {f : ℝ→ℝ} {Pgrad Ptens Pvol V D B₀ E : ℝ}

theorem actual_phase_P26_oscillating_curl_tail
    (Q : RecoverySelectedTail I r p L Nmin j K c T₀ α₀ hc f Pgrad Ptens Pvol V D B₀ E)
    (hZero : ∀ k j l,(Q.row k).O.N j≤l → (Q.row k).O.up j l=0 ∧ (Q.row k).O.un j l=0)
    (hj : 2≤j) (hK : 0<K) (hV : 0≤V) (hPg : 0≤Pgrad) (hPv : 0≤Pvol)
    (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {Pang : ℝ} (hPa : 0≤Pang)
    (hAngle : ∀ k,∀ ε∈Ioc (0:ℝ) (1/2),
      ∀ W : ℕ→Amb (I (k+Q.offset)).dim→ℝ,
        (∀ i,Charge (W i))→
        (∀ i,W i=ᵐ[weighted (I (k+Q.offset)).ρ] ((Q.row k).Q i).weight)→
        (∀ i,raw ((I (k+Q.offset)).ρ*W i)=((Q.row k).Q i).law)→
        phaseP25MixedAngleCost (Q.row k) W ε≤ENNReal.ofReal (Pang*r.s (k+Q.offset)))

    {C : ℝ} (hC : 0≤C)
    (N₀ : ∀ k,PhaseNormalSampling (I (k+Q.offset)).A) :
    ∃ G≥0,∀ {φ : ℝ→ℝ} (hφ : ContDiff ℝ ∞ φ) (hφB : ∀v,|φ v|≤1)
      {N M : ℝ} (hN : 0≤N) (hM : 0≤M)
      (hφD : ∀v,|deriv φ v|≤N) (hφDD : ∀v,|deriv (deriv φ) v|≤M),
      ∀ ε>0,∀ᶠ k in atTop,∀ {δ : ℝ} (hδ : 0<δ) (S : ActualPhaseP18Data (Q.row k) δ C hδ)
      {b : ℝ} (hb : b∈Ioc 0 1),
      let l := k+Q.offset;let P := Q.row k;let n := (I l).dim;let s := r.s l
      let hn : 0<n := zero_lt_two.trans_le (I l).dim_ge
      ∃ J₁ : ℕ→ℝ→ℝ,
      (∀ i∈P.indices,∀ t∈Ioc 0 (T₀ l),0≤J₁ i t ∧
        let m := phaseOscillating (P:=P) φ i t
        let dm := S.phaseOscillatingD φ i t
        ∃ hm : VolumeHOne m dm,∀ Y : Amb n→RankThree n,ContDiff ℝ ∞ Y→TangentRankThree Y→
        (roundRankThreePair n (weakAnnulusNormalCurl hn (I l).pair (hm.1.toLp m) (hm.2.1.toLp dm)) Y)^2≤
          J₁ i t*(∫ x,(b*t)⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n)) ∧
      ENNReal.ofReal (s⁻¹)*recoveryBracket P.indices P.list.weight (T₀ l) (fun i t=>ENNReal.ofReal (J₁ i t))≤
        ENNReal.ofReal (G*b^(49/100:ℝ))+ENNReal.ofReal ε := by
  obtain ⟨R,hR,hRow⟩ := selected_phase_oscillating_curl_row_uniform L j hj c hc hK
  let G := 120*Components.traceConstant 16*R*C
  have htc : 0≤Components.traceConstant 16 := Components.traceConstant_nonneg (by norm_num)
  have hG : 0≤G := by unfold G;positivity
  refine ⟨G,hG,?_⟩
  intro φ hφ hφB N M hN hM hφD hφDD
  obtain ⟨ψ,hψ,hψv,hψd,A,B,hA,hB,hξB,hξD,hθ,hθB,hθD⟩ :=
    phase_oscillating_reciprocal_bounds hφ hφB hN hM hφD hφDD
  obtain ⟨U,hU,hD⟩ := hRow hφ hψ hφB hψv hψd hA hB (add_nonneg hN hA) hξB hξD hθB
  intro ε hε
  let Z k := let l:=k+Q.offset;let P:=Q.row k
    ENNReal.ofReal ((r.s l)⁻¹)*recoveryBracket P.indices P.list.weight (T₀ l) (p27ZL (P:=P))
  let Y k := let l:=k+Q.offset;let P:=Q.row k
    ENNReal.ofReal (r.s l*T₀ l)*recoveryBracket P.indices P.list.weight (T₀ l) (p27YL (P:=P))
  let V₀ k i t := ENNReal.ofReal ((phaseProjectedDualNorm t (phaseProjectedCharge
    (I (k+Q.offset)).ρ (N₀ k) (phaseOscillating (P:=Q.row k) (deriv φ-φ*ψ) i t)
      (gradS ((Q.row k).list.f i))))^2)
  let VC k := ENNReal.ofReal ((r.s (k+Q.offset))⁻¹)*recoveryBracket (Q.row k).indices
    (Q.row k).list.weight (T₀ (k+Q.offset)) (V₀ k)
  have hZY := selected_phase_predecessor_occupied_vanish Q
  have hZ : Tendsto Z atTop (𝓝 0) := hZY.1
  have hY : Tendsto Y atTop (𝓝 0) := hZY.2.2
  have hVC : Tendsto VC atTop (𝓝 0) := actual_phase_P26_oscillating_projected_tail Q hZero hj hK hV hPg hPv hL hPa hAngle
    hθ (add_nonneg hN hA) (add_nonneg hM hB) hθB hθD N₀
  let C₁ := 60*(3*A+2*Real.sqrt (2*U))^2
  let C₂ := 60*4*A^2
  let C₃ := 120*Components.traceConstant 16*R
  let W k := ENNReal.ofReal C₁*Z k+ENNReal.ofReal C₂*Y k+8*VC k
  have hLim : Tendsto W atTop (𝓝 0) := by
    simpa only [W,mul_zero,add_zero] using ((ENNReal.Tendsto.const_mul hZ (Or.inr ENNReal.ofReal_ne_top)).add
      (ENNReal.Tendsto.const_mul hY (Or.inr ENNReal.ofReal_ne_top))).add
      (ENNReal.Tendsto.const_mul (a:=8) hVC (Or.inr (by norm_num)))
  have hNear : ∀ᶠ k in atTop,W k<ENNReal.ofReal ε := (tendsto_order.1 hLim).2 _ (ENNReal.ofReal_pos.mpr hε)
  filter_upwards [hNear] with k hk
  intro δ hδ S b hb l P n s hn
  let τ := weighted (I l).ρ
  let _ : IsProbabilityMeasure τ := (I l).pair.2.2.1.1
  let F i t := ∫ x,⟪(I l).A x (S.wJets.d i t x),S.wJets.d i t x⟫_ℝ ∂τ
  let J₁ i t := 60*((3*A+2*Real.sqrt (2*U))^2*p27Z (P:=P) i t+4*A^2*s^2*t*p27Y (P:=P) i t+
    2*Components.traceConstant 16*s*b^(49/100:ℝ)*(R*F i t))+8*
    (phaseProjectedDualNorm t (phaseProjectedCharge (I l).ρ (N₀ k)
      (phaseOscillating (P:=P) (deriv φ-φ*ψ) i t) (gradS (P.list.f i))))^2
  have hs : 0<s := r.scale_pos l
  have ht₀ : 0≤T₀ l := (Q.hT k).1.le
  have hPow : 0≤b^(49/100:ℝ) := Real.rpow_nonneg hb.1.le _
  have hJpos (i : ℕ) {t : ℝ} (ht : 0≤t) : 0≤J₁ i t := by
    have hZ : 0≤p27Z (P:=P) i t := integral_nonneg fun _=>sq_nonneg _
    have hY : 0≤p27Y (P:=P) i t := integral_nonneg fun _=>sq_nonneg _
    have hF : 0≤F i t := integral_nonneg_of_ae ((I l).pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1 _)
    unfold J₁;positivity
  refine ⟨J₁,?_,?_⟩
  · intro i hi t ht
    exact ⟨hJpos i ht.1.le,hD I r p Nmin (Q.hJ k) P (Q.wide k) (Q.normal k) S i hi ht
      (ht.2.trans ((Q.hT k).2.trans (by norm_num))) hb (N₀ k)⟩
  · let a := ENNReal.ofReal (s⁻¹)
    let X i t := ∫⁻ x,ENNReal.ofReal ⟪(I l).A x (S.wJets.d i t x),S.wJets.d i t x⟫_ℝ ∂τ
    let g i t := ENNReal.ofReal C₁*(a*p27ZL (P:=P) i t)+
      ENNReal.ofReal C₂*(ENNReal.ofReal (s*T₀ l)*p27YL (P:=P) i t)+
      ENNReal.ofReal (C₃*b^(49/100:ℝ))*X i t+8*(a*V₀ k i t)
    have hC₁ : 0≤C₁ := by unfold C₁;positivity
    have hC₂ : 0≤C₂ := by unfold C₂;positivity
    have hC₃ : 0≤C₃ := by unfold C₃;positivity
    have hScale : a*recoveryBracket P.indices P.list.weight (T₀ l) (fun i t=>ENNReal.ofReal (J₁ i t))=
        recoveryBracket P.indices P.list.weight (T₀ l) (fun i t=>a*ENNReal.ofReal (J₁ i t)) :=
      (phase_recoveryBracket_mul_finite _ _ _ _ ENNReal.ofReal_ne_top).symm
    rw [hScale]
    refine (recoveryBracket_mono_ae P.indices P.list.weight (T₀ l) (G:=g) ?_).trans ?_
    · intro i hi
      filter_upwards [Comparison.ae_time (T₀ l)] with t ht
      have h := S.p27_cost_ofReal hK (Finset.mem_Icc.mpr ⟨hj,Q.hJ k⟩) i hi ht
      have hZ : 0≤p27Z (P:=P) i t := integral_nonneg fun _=>sq_nonneg _
      have hY : 0≤p27Y (P:=P) i t := integral_nonneg fun _=>sq_nonneg _
      have hPSD : ∀ᵐ x ∂τ,0≤⟪(I l).A x (S.wJets.d i t x),S.wJets.d i t x⟫_ℝ :=
        (I l).pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1 _
      have hF : 0≤F i t := integral_nonneg_of_ae hPSD
      have hFI : Integrable (fun x=>⟪(I l).A x (S.wJets.d i t x),S.wJets.d i t x⟫_ℝ) τ :=
        weak_stress_energy_integrable (I l).pair (((S.wJets.hJet i hi t ht).2.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure (p l).weighted_le)
      have hX : ENNReal.ofReal (F i t)=X i t := ofReal_integral_eq_lintegral_ofReal hFI hPSD
      let U₀ := (phaseProjectedDualNorm t (phaseProjectedCharge (I l).ρ (N₀ k)
        (phaseOscillating (P:=P) (deriv φ-φ*ψ) i t) (gradS (P.list.f i))))^2
      have hU₀ : 0≤U₀ := sq_nonneg _
      have he : s⁻¹*J₁ i t=C₁*(s⁻¹*p27Z (P:=P) i t)+C₂*(s*t*p27Y (P:=P) i t)+
        C₃*b^(49/100:ℝ)*F i t+8*(s⁻¹*U₀) := by
        unfold J₁ C₁ C₂ C₃ U₀
        field_simp [hs.ne'] <;> ring
      change a*ENNReal.ofReal (J₁ i t)≤g i t
      unfold a g
      rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),he,
        ENNReal.ofReal_add (add_nonneg (add_nonneg (mul_nonneg hC₁ (mul_nonneg (inv_nonneg.mpr hs.le) hZ))
          (mul_nonneg hC₂ (mul_nonneg (mul_nonneg hs.le ht.1.le) hY))) (mul_nonneg (mul_nonneg hC₃ hPow) hF))
          (mul_nonneg (by norm_num) (mul_nonneg (inv_nonneg.mpr hs.le) hU₀)),
        ENNReal.ofReal_add (add_nonneg (mul_nonneg hC₁ (mul_nonneg (inv_nonneg.mpr hs.le) hZ))
          (mul_nonneg hC₂ (mul_nonneg (mul_nonneg hs.le ht.1.le) hY))) (mul_nonneg (mul_nonneg hC₃ hPow) hF),
        ENNReal.ofReal_add (mul_nonneg hC₁ (mul_nonneg (inv_nonneg.mpr hs.le) hZ)) (mul_nonneg hC₂ (mul_nonneg (mul_nonneg hs.le ht.1.le) hY)),
        ENNReal.ofReal_mul hC₁,ENNReal.ofReal_mul hC₂,ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),
        ENNReal.ofReal_mul (mul_nonneg hs.le ht.1.le),ENNReal.ofReal_mul (mul_nonneg hC₃ hPow),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8),ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),h.1,h.2.1,hX]
      rw [show ENNReal.ofReal (8:ℝ)=(8:ℝ≥0∞) by norm_num]
      exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht.2 hs.le)) le_rfl))) le_rfl) le_rfl
    · have hZm (i : ℕ) (hi : i∈P.indices) : Measurable (p27ZL (P:=P) i) := (S.p27_cost_measurable i hi).1
      have hYm (i : ℕ) (hi : i∈P.indices) : Measurable (p27YL (P:=P) i) := (S.p27_cost_measurable i hi).2.1
      have hXm (i : ℕ) (hi : i∈P.indices) : Measurable (X i) :=
        (((continuous_fst.clm_apply continuous_snd).measurable.comp
          (((I l).pair.2.1.continuous.measurable.comp measurable_snd).prodMk (S.wJets.hdm i hi))).inner
          (S.wJets.hdm i hi)).ennreal_ofReal.lintegral_prod_right'
      have hX : recoveryBracket P.indices P.list.weight (T₀ l) X≤ENNReal.ofReal C := by
        apply le_trans _ S.combinedBudget
        refine (recoveryBracket_mono_ae P.indices P.list.weight (T₀ l) (F:=X) (G:=S.wJets.formCost) ?_).trans ?_
        · intro i hi
          filter_upwards [] with t
          exact le_add_of_nonneg_left bot_le
        · exact (le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans
            ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le)))
      unfold g
      rw [recoveryBracket_add _ _ _ (F:=fun i t=>ENNReal.ofReal C₁*(a*p27ZL (P:=P) i t)+
          ENNReal.ofReal C₂*(ENNReal.ofReal (s*T₀ l)*p27YL (P:=P) i t)+ENNReal.ofReal (C₃*b^(49/100:ℝ))*X i t)
          (fun i hi=>((((hZm i hi).const_mul a).const_mul _).add (((hYm i hi).const_mul _).const_mul _)).add ((hXm i hi).const_mul _)),
        recoveryBracket_add _ _ _ (F:=fun i t=>ENNReal.ofReal C₁*(a*p27ZL (P:=P) i t)+
          ENNReal.ofReal C₂*(ENNReal.ofReal (s*T₀ l)*p27YL (P:=P) i t))
          (fun i hi=>(((hZm i hi).const_mul a).const_mul _).add (((hYm i hi).const_mul _).const_mul _)),
        recoveryBracket_add _ _ _ (F:=fun i t=>ENNReal.ofReal C₁*(a*p27ZL (P:=P) i t)) (fun i hi=>((hZm i hi).const_mul a).const_mul _),
        recoveryBracket_const_mul _ _ _ (F:=fun i t=>a*p27ZL (P:=P) i t) (fun i hi=>(hZm i hi).const_mul _),
        recoveryBracket_const_mul _ _ _ hZm,
        recoveryBracket_const_mul _ _ _ (F:=fun i t=>ENNReal.ofReal (s*T₀ l)*p27YL (P:=P) i t) (fun i hi=>(hYm i hi).const_mul _),
        recoveryBracket_const_mul _ _ _ hYm,recoveryBracket_const_mul _ _ _ hXm,
        phase_recoveryBracket_mul_finite _ _ _ _ (show (8:ℝ≥0∞)≠⊤ by norm_num),
        phase_recoveryBracket_mul_finite _ _ _ _ (show a≠⊤ from ENNReal.ofReal_ne_top)]
      change ENNReal.ofReal C₁*Z k+ENNReal.ofReal C₂*Y k+
        ENNReal.ofReal (C₃*b^(49/100:ℝ))*recoveryBracket P.indices P.list.weight (T₀ l) X+8*VC k≤_
      rw [add_right_comm]
      change W k+ENNReal.ofReal (C₃*b^(49/100:ℝ))*recoveryBracket P.indices P.list.weight (T₀ l) X≤_
      refine (add_le_add hk.le (mul_le_mul' le_rfl hX)).trans_eq ?_
      rw [←ENNReal.ofReal_mul (mul_nonneg hC₃ hPow),add_comm]
      congr 1
      unfold C₃ G
      ring

end YauGap.Recovery
