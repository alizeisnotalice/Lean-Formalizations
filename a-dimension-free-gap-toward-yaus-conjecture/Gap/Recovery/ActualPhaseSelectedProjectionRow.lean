module
public import Gap.Recovery.ActualPhaseCenterAreaReceiver
public import Gap.Recovery.ActualPhaseP25Coefficients
public import Gap.Recovery.ActualPhaseProjectedRow
public import Gap.Recovery.ActualPhaseProjectionSupport
public import Gap.Recovery.ActualPhaseProjectionScalarReadout
public import Gap.Recovery.ActualPhaseSmoothingCost
public import Gap.Recovery.ActualPhaseCenterMassBound
public import Gap.Recovery.ActualPhaseP25Trace

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

/-- Entire true row P25 squared dual estimate after extracting the
original bounded weak multiplier representative. The scalar bad cost is
the exact P23 amplitude-band cost; no new energy measure is introduced. -/
theorem actual_phase_selected_projection_borel_row_bound
    (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (hK : 0<K) (hj : j∈Finset.Icc 2 J)
    {W : ℕ→Amb (I k).dim→ℝ} (hW : ∀ i,Charge (W i))
    (hWrep : ∀ i,W i=ᵐ[weighted (I k).ρ] (P.Q i).weight)
    (hLaw : ∀ i,raw ((I k).ρ*W i)=(P.Q i).law)
    {i : ℕ} (hi : i∈P.indices)
    (hWide : Transport.Range (P.Q i) (1/256) 64 T)
    (hNormal : Transport.Range (P.Q i) (1/8) 16 T)
    {t ε η δ C : ℝ} (ht : t∈Ioc 0 T) (ht₁ : t≤1) (hε : ε∈Ioc 0 1)
    (hη : 0<η) {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    {a M H : ℝ} (ha : 0<a) (hM : 0≤M) (hH : 0≤H)
    (hRes : ∀ᵐ x ∂round (I k).dim,positiveHeatPrimitive (I k).dim t
      (fun y=>(I k).ρ y*(S.second.F i (t,y)-P.phaseWeight i t y)^2/r.s k) x≤ENNReal.ofReal (H*δ))
    (N : PhaseNormalSampling (I k).A)
    {u : Amb (I k).dim→ℝ} (hu : Measurable u)
    (huB : ∀ x,|u x|≤M)
    (huS : ∀ x,u x≠0→a<P.phaseWeight i t x ∧
      c j*(3/16:ℝ)^4≤actualPhaseRestrictedWeight (P.Q i) (W i) t x) :
    let d := gradS ((amplitudeLevel i)⁻¹ • r.a k)
    phaseProjectedDualNorm t (phaseProjectedCharge (I k).ρ N u d)^2≤
      5*(phaseP25SmallCoefficient c j a M H ε η δ*r.s k*phaseOriginalSupportEnergy P a i t+
         phaseP25BadCoefficient c j M ε*r.s k*
          (phaseOriginalBandCost S ε (phaseSelectedCenterSet P W ε η) (phaseP25Cutoff a) (1/4) 6 i t).toReal+
          phaseP25FirstCoefficient ε*(roundTangentDualNorm (I k).dim t
            (fun x=>((amplitudeLevel i)⁻¹*((I k).ρ x*u x)) • (I k).A x (gradS (r.a k) x)))^2) := by
  intro d
  let n := (I k).dim
  let ρ := (I k).ρ
  let A := (I k).A
  let s := r.s k
  let hn : 0<n := zero_lt_two.trans_le (I k).dim_ge
  let pair := (I k).pair
  let G := actualPhaseRestrictedWeight (P.Q i) (W i) t
  let b := c j*(3/16:ℝ)^4
  let E := phaseOriginalSupportEnergy P a i t
  let H₀ := phaseP25EnergyCoefficient c j M
  let R := phaseOriginalSupport P a i t
  let Dall := phaseSelectedCenterSet P W ε η
  let D := exceptionalSection (Dall i) t
  let χ x := phaseP25Cutoff a (S.second.F i (t,x))
  let e x := S.second.F i (t,x)-P.phaseWeight i t x
  let Pheat := exceptionalHeat ε (Dall i) t
  let Band : Set (Amb n) := {x|r.a k x/amplitudeLevel i∈Icc (1/4:ℝ) 6}
  let Ebad := (phaseOriginalBandCost S ε Dall (phaseP25Cutoff a) (1/4) 6 i t).toReal
  let u₁ := u*χ
  let u₂ := u*(1-χ)
  have huEqSum : u=u₁+u₂ := by unfold u₁ u₂;ring
  have hχ : ∀ x,χ x∈Icc 0 1 := fun x=>phaseP25Cutoff_between a _
  have hχm : Measurable χ := (phaseP25Cutoff_smooth a).continuous.measurable.comp
    ((S.second.fields i hi).1.comp (measurable_const.prodMk measurable_id))
  have he : Measurable e := ((S.second.fields i hi).1.comp (measurable_const.prodMk measurable_id)).sub
    ((activationWeight_smooth K).continuous.measurable.comp ((P.ctx_measurable i).comp (measurable_const.prodMk measurable_id)))
  have heu : ∀ᵐ x ∂round n,|e x|≤1 := ae_of_all _ fun x=>by
    have hF := (S.second.fields i hi).2.2.2.2.1 (t,x)
    have hw := activationWeight_le_one K (P.ctx i t x)
    apply abs_le.mpr
    change -1≤S.second.F i (t,x)-activationWeight K (P.ctx i t x) ∧ S.second.F i (t,x)-activationWeight K (P.ctx i t x)≤1
    exact ⟨by linarith only [hF.1,hw.2],by linarith only [hF.2,hw.1]⟩
  have hu₁m : Measurable u₁ := hu.mul hχm
  have hu₂m : Measurable u₂ := hu.mul (measurable_const.sub hχm)
  have hu₁B (x : Amb n) (_ : ‖x‖=Real.sqrt n) : |u₁ x|≤M := by
    change |u x*χ x|≤M
    rw [abs_mul,abs_of_nonneg (hχ x).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hχ x).2).trans (huB x)
  have hu₂B (x : Amb n) (_ : ‖x‖=Real.sqrt n) : |u₂ x|≤M := by
    change |u x*(1-χ x)|≤M
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hχ x).2)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (hχ x).1)).trans (huB x)
  have hu₁G (x : Amb n) (_ : ‖x‖=Real.sqrt n) (hx : u₁ x≠0) : b≤G x :=
    (huS x (fun h=>hx (by simp [u₁,Pi.mul_apply,h]))).2
  have hu₂S : ∀ᵐ x ∂round n,u₂ x≠0→x∈R :=
    ae_of_all _ fun x hx=>(huS x (fun h=>hx (by simp [u₂,Pi.mul_apply,h]))).1
  have hu₂e : ∀ᵐ x ∂round n,|u₂ x|≤(2*M/a)*|e x| :=
    ae_of_all _ fun x=>phaseP25_residual_bound ha hM (huB x) (fun hx=>(huS x hx).1)
      ((S.second.fields i hi).2.2.2.2.1 (t,x))
  have hb : 0<b := mul_pos (hc j) (by norm_num)
  have hH₀ : 0≤H₀ := div_nonneg (sq_nonneg _) hb.le
  have hs := r.scale_pos k
  have hl := mul_pos hε.1 ht.1
  have hd : Continuous d := (contDiff_gradS ((r.smooth k).2.1.const_smul (amplitudeLevel i)⁻¹)).continuous
  have hdT (x : Amb n) (hx : ‖x‖=Real.sqrt n) : ⟪d x,x⟫_ℝ=0 := proj_tangent hn hx _
  have hR : MeasurableSet R := phaseOriginalSupport_measurable (P:=P) a i t
  have hDall : ∀ i,MeasurableSet (Dall i) := fun i=>phaseSelectedCenterSet_measurable P hW ε η i
  have hD : MeasurableSet D := exceptionalSection_measurable (hDall i) t
  have hBand : MeasurableSet Band := measurableSet_Icc.preimage ((r.smooth k).2.1.continuous.measurable.div_const _)
  have hG : Charge G := (hW i).mul ((actualPhaseCenterBump_mask (P.Q i) hWide).mask t ht).charge
  have hw : Charge (ρ*G) := (rho_charge (p k) pair).mul hG
  have hE : 0≤E := phaseOriginalSupportEnergy_nonneg (P:=P) a i t
  have hSup := P.phase_window_support (recoveryWWindow K) (recovery_phase_windows_bounds hK).1 hj
  have hRB : R⊆Band := by
    intro x hx
    have hp : 0<(recoveryWWindow K).value (P.ctx i t x) := by
      simpa only [recoveryWWindow_eq,RecoveryRetainedSelection.phaseWeight] using ha.trans (show a<P.phaseWeight i t x from hx)
    exact (hSup.1 i hi t x hp).1
  have hEgd := phase_center_energy_integral_le (p k) pair (m:=u) (G:=G) (χ:=fun _=>1) (V:=fun _=>1) d
    hb hM hu hG measurable_const continuous_const (ae_of_all _ fun _=>zero_le_one) (fun x _=>huB x)
    (fun _=>by norm_num) hR (fun x _ hx=>huS x hx) hd
  simp only [mul_one,show u*(fun _=>1)=u by funext x;simp [Pi.mul_apply]] at hEgd
  have hPheat : Continuous Pheat := (exceptionalHeat_smooth hn hε.1 (hDall i) t).continuous
  have hPheat0 : ∀ᵐ x ∂round n,0≤Pheat x := (round_support n).mono fun x hx=>
    (exceptionalHeat_bound hn hε.1 (hDall i) t hx).1
  have hEbd := phase_center_energy_integral_le (p k) pair (m:=u) (G:=G) (χ:=χ) (V:=Pheat) d hb hM
    hu hG hχm hPheat hPheat0 (fun x _=>huB x) hχ hBand (fun x _ hx=>⟨hRB (huS x hx).1,(huS x hx).2⟩) hd
  have hBandEq := phaseOriginalBandCost_real_readout S hε.1 hDall (phaseP25Cutoff_smooth a).continuous
    (phaseP25Cutoff_between a) hi ht.1 (1/4) 6
  dsimp only at hBandEq
  have hBandNonneg : 0≤∫ x in Band,ρ x*χ x*⟪A x (d x),d x⟫_ℝ*Pheat x ∂round n := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae (round_support n),ae_restrict_of_ae hPheat0] with x hx hp
    exact mul_nonneg (mul_nonneg (mul_nonneg (pair.2.2.2 x hx).1.le (hχ x).1) ((pair.2.2.2 x hx).2.1.2.2.1 _)) hp
  have hEbadEq : Ebad=∫ x in Band,ρ x*χ x*⟪A x (d x),d x⟫_ℝ*Pheat x ∂round n := by
    unfold Ebad
    rw [hBandEq,ENNReal.toReal_ofReal]
    · apply integral_congr_ae
      exact ae_of_all _ fun x=>by unfold χ Pheat;ring
    · exact integral_nonneg_of_ae (ae_restrict_of_ae ((round_support n).mono fun x hx=>
        mul_nonneg (pair.2.2.2 x hx).1.le (mul_nonneg (mul_nonneg (hχ x).1
          (exceptionalHeat_bound hn hε.1 (hDall i) t hx).1) ((pair.2.2.2 x hx).2.1.2.2.1 _))))
  have hEbd' : (∫ x,phaseCenterEnergyDensity ρ A u₁ G d x*
        heatApply (kernel n) (ε*t) (D.indicator (fun _=>1)) x ∂round n)≤H₀*Ebad := by
    have hPH : Pheat=heatApply (kernel n) (ε*t) (D.indicator (fun _=>1)) := by
      funext x
      simp [Pheat,exceptionalHeat,ht.1,D,n]
    rw [← hPH,hEbadEq]
    exact hEbd
  have hMass x (hx : ‖x‖=Real.sqrt n) : centerNormalMass hn (ε*t) (ρ*G) x≤actualPhaseCenterMassConstant ε*(s/t) :=
    actual_phase_center_mass_bound (P.Q i) hWide (hW i) (hLaw i) hε.1 ht hx
  have hGood x (_hx : ‖x‖=Real.sqrt n) (hDx : x∉D) :
      centerNormalMass hn (ε*t) (ρ*G) x-
      ‖centerNormalMoment hn (ε*t) (ρ*G) (complement A) x‖^2/
        centerNormalMass hn (ε*t) (ρ*G) x≤η*s/t := le_of_not_gt hDx
  let K₀ := 60*Components.traceConstant 16*H₀*s*ε^(49/100:ℝ)*E
  have hK₀ : 0≤K₀ := by unfold K₀; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (by norm_num) (Components.traceConstant_nonneg (by norm_num))) hH₀) hs.le) (Real.rpow_nonneg hε.1.le _)) hE
  have hSmall : ε*t≤1 := (mul_le_of_le_one_left ht.1.le hε.2).trans ht₁
  have hSmoothCost (Y : SmoothTangentRankThree n) (hY : rankThreeCovariantHOne t Y.val≤1) :
      |roundRankThreePair n (phaseProjectedCharge ρ N u d)
        (Y.val-rankThreeRotationHeat hn (ε*t).toNNReal Y.val)|^2≤K₀ :=
    actual_phase_projection_smoothing_cost P hK hj hW hWrep hi hNormal ht ht₁ hε hSmall N ha hM hu huB
      (fun x hx=>(huS x hx).1) Y hY
  have hRow := actual_phase_projected_row_dual hn (p k) pair ht.1 ht₁ hl hs N hu hu₁m hu₂m huEqSum hG hw hM hb
    (fun x _=>huB x) hu₁B hu₂B (fun x _ hx=>(huS x hx).2) hu₁G hd hdT hD hR hu₂S
    (by positivity : 0≤2*M/a) (mul_nonneg hH hδ.le)
    (mul_nonneg (actualPhaseCenterMassConstant_nonneg ε) (div_nonneg hs.le ht.1.le))
    (div_nonneg (mul_nonneg hη.le hs.le) ht.1.le) (mul_nonneg hH₀ hE) (mul_nonneg hH₀ ENNReal.toReal_nonneg)
    hE hK₀ he.aestronglyMeasurable zero_le_one heu hu₂e hRes hMass hGood hEgd hEbd'
    (le_refl E) hSmoothCost
  have hXa : (fun x=>(ρ x*u x) • A x (d x))=ᵐ[round n]
    (fun x=>((amplitudeLevel i)⁻¹*(ρ x*u x)) • A x (gradS (r.a k) x)) :=
    ae_of_all _ fun x=>by
      dsimp only
      unfold d
      rw [gradS_const_smul,map_smul,smul_smul,mul_comm (ρ x*u x)]
  rw [phase_first_dual_congr_ae t hXa] at hRow
  refine hRow.trans_eq ?_
  unfold phaseP25SmallCoefficient phaseP25BadCoefficient phaseP25FirstCoefficient K₀ H₀
  field_simp [ht.1.ne',hε.1.ne',ha.ne']
  <;> ring

end YauGap.Recovery
