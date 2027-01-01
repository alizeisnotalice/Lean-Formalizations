module
public import Gap.Recovery.ActualPhaseWindowMass

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit RecoveryGradientList
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}

structure ActualPhaseWindowJets
    (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (w : RecoveryWindow) (Cm Cv Ce Cr : ℝ) where
  d : ℕ→ℝ→Amb (I k).dim→Amb (I k).dim
  droot : ℕ→ℝ→Amb (I k).dim→Amb (I k).dim
  hdm : ∀ i∈P.indices,Measurable (Function.uncurry (d i))
  hdrm : ∀ i∈P.indices,Measurable (Function.uncurry (droot i))
  hJet : ∀ i∈P.indices,∀ t∈Ioc 0 T,VolumeHOne (fun x=>w.value (P.ctx i t x)) (d i t)
  hRoot : ∀ i∈P.indices,∀ t∈Ioc 0 T,VolumeHOne (fun x=>w.rootValue (P.ctx i t x)) (droot i t)
  mass : recoveryBracket P.indices P.list.weight T
    (fun i t=>∫⁻ x,ENNReal.ofReal (w.value (P.ctx i t x)) ∂weighted (I k).ρ)≤ENNReal.ofReal Cm
  volume : recoveryBracket P.indices P.list.weight T
    (fun i t=>∫⁻ x,ENNReal.ofReal (r.s k*‖d i t x‖^2) ∂round (I k).dim)≤ENNReal.ofReal Cv
  energy : recoveryBracket P.indices P.list.weight T
    (fun i t=>∫⁻ x,ENNReal.ofReal ⟪(I k).A x (d i t x),d i t x⟫_ℝ ∂weighted (I k).ρ)≤ENNReal.ofReal Ce
  rootEnergy : recoveryBracket P.indices P.list.weight T
    (fun i t=>∫⁻ x,ENNReal.ofReal ⟪(I k).A x (droot i t x),droot i t x⟫_ℝ ∂weighted (I k).ρ)≤ENNReal.ofReal Cr

set_option maxHeartbeats 8500000 in
/-- Uniform actual mass, volume derivative, intrinsic derivative, and
intrinsic square-root derivative for either original P18 square marker.
The uniform constants depend only on the fixed earlier coefficients and
profile; not on the input, dimension, retained list or regularizer. -/
theorem actual_phase_window_energy_uniform
    (L : NNReal) (j : ℕ) (hj : 2≤j) (c : ℕ→ℝ) (hc : ∀ j,0<c j)
    (w : RecoveryWindow) (hw : w.PhaseBounds)
    {V Pgrad Pvol : ℝ} (hV : 0≤V) (hPg : 0≤Pgrad) (hPv : 0≤Pvol)
    (hL : LipschitzWith L dyadicAmplitudeCutoff) :
    ∃ Cm≥0,∃ Cv≥0,∃ Ce≥0,∃ Cr≥0,
      ∀ (I : ℕ→Input) {B : ℝ} (r : CommonTestResponses I B) (p : ∀ k,RoundDensityBounds (I k).ρ)
      (Nmin : ℕ→ℕ) {J k : ℕ} {K T α : ℝ} (hJ : j≤J)
      (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (hT : 0<T) (hT₁ : T≤1) (hTU : ∀ i∈P.indices,2*T≤(P.Q i).U)
      (hTail : ∀ i∈P.indices,(2/3:ℝ)*(T^96/(P.Q i).U^144)≤(1/8)/2)
      (hNorm : (graphClipNorm (p k) (I k).pair (r.s k)
        (smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩))^2≤4)
      (hM : (graphClipNorm (p k) (I k).pair (r.s k) (recoverySelectedMajorant I r p k))^2≤V)
      (hVolume : (∑ i∈P.indices,ENNReal.ofReal (amplitudeLevel i)^2*
        ENNReal.ofReal (bandRoundVolumeConstant (1/8) 16*(P.Q i).volumeBandBudget))≤ENNReal.ofReal Pvol)
      (hBand : (∑ i∈P.indices,ENNReal.ofReal (amplitudeLevel i)^2*
        (∫⁻ t,∫⁻ x in centralBand (1/8) 16 (r.s k) (P.Q i).scale t,
          ENNReal.ofReal (commonNormalizedScaleStressEnergy (P.Q i) t x) ∂(P.Q i).law ∂logTime T))≤ENNReal.ofReal Pgrad),
      Nonempty (ActualPhaseWindowJets P w Cm Cv Ce Cr) := by
  have hwSupp (z : Fin 5→ℝ) (hz : w.value z≠0) := (w.phase_support hw z hz).1
  have hwBand (z : Fin 5→ℝ) (hz : w.value z≠0) := (w.phase_support hw z hz).2.1
  have hrSupp (z : Fin 5→ℝ) (hz : w.rootValue z≠0) := (w.phase_root_support hw z hz).1
  have hrBand (z : Fin 5→ℝ) (hz : w.rootValue z≠0) := (w.phase_root_support hw z hz).2.1
  obtain ⟨Dv,hDv,hVol⟩ := actual_recovery_window_M25_gradient w hw.1 (fun z h=>⟨hwSupp z h,hwBand z h⟩)
  obtain ⟨De,hDe,hEnergy⟩ := actual_recovery_window_intrinsic_gradient w hw.1 (fun z h=>⟨hwSupp z h,hwBand z h⟩)
  obtain ⟨Dr,hDr,hRoots⟩ := actual_phase_root_intrinsic_gradient w hw.1 (fun z h=>⟨hrSupp z h,hrBand z h⟩)
  let H : ℝ := 8*Real.log 128+Real.log ((2^52:ℝ)*128)/48
  have hH : 0≤H := by unfold H; exact add_nonneg (mul_nonneg (by norm_num)
      (Real.log_nonneg (by norm_num))) (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
  let vmin := c j*(3/16:ℝ)^4
  have hv : 0<vmin := mul_pos (hc j) (by norm_num)
  let Z := 50*commonOrderCostBound L j
  have hZ : 0≤Z := mul_nonneg (by norm_num) (commonOrderCostBound_pos L j).le
  let Cvol : ℝ≥0∞ := (5:ℝ≥0∞)*ENNReal.ofReal H*ENNReal.ofReal 4+
      ENNReal.ofReal H*ENNReal.ofReal Z+ENNReal.ofReal H*ENNReal.ofReal Z+
      (5:ℝ≥0∞)*ENNReal.ofReal H*ENNReal.ofReal V+ENNReal.ofReal (4608*16^2:ℝ)*ENNReal.ofReal Pvol
  let Cint : ℝ≥0∞ := (5:ℝ≥0∞)*ENNReal.ofReal H*ENNReal.ofReal 4+
      ENNReal.ofReal H*ENNReal.ofReal Z+ENNReal.ofReal H*ENNReal.ofReal Z+
      (5:ℝ≥0∞)*ENNReal.ofReal H*ENNReal.ofReal V+ENNReal.ofReal vmin⁻¹*ENNReal.ofReal Pgrad
  let M₁ : ℝ≥0∞ := 5*ENNReal.ofReal H*ENNReal.ofReal 16
  let M₂ : ℝ≥0∞ := ENNReal.ofReal Dv*Cvol
  let M₃ : ℝ≥0∞ := ENNReal.ofReal De*Cint
  let M₄ : ℝ≥0∞ := ENNReal.ofReal Dr*Cint
  have hM₁ : M₁≠⊤ := by unfold M₁; finiteness
  have hM₂ : M₂≠⊤ := by unfold M₂ Cvol; finiteness
  have hM₃ : M₃≠⊤ := by unfold M₃ Cint; finiteness
  have hM₄ : M₄≠⊤ := by unfold M₄ Cint; finiteness
  refine ⟨M₁.toReal,ENNReal.toReal_nonneg,M₂.toReal,ENNReal.toReal_nonneg,M₃.toReal,ENNReal.toReal_nonneg,M₄.toReal,ENNReal.toReal_nonneg,?_⟩
  intro I B r p Nmin J k K T α hJ P hT hT₁ hTU hTail hNorm hM hVolume hBand
  let hn : 0<(I k).dim := zero_lt_two.trans_le (I k).dim_ge
  let s := r.s k
  let ρ := (I k).ρ
  let A := (I k).A
  let τ := weighted ρ
  let pair := (I k).pair
  let M := recoverySelectedMajorant I r p k
  let a := r.a k
  let η i t x := w.value (P.ctx i t x)
  let ζ i t x := w.rootValue (P.ctx i t x)
  have hj' : j∈Finset.Icc 2 J := Finset.mem_Icc.mpr ⟨hj,hJ⟩
  have hSupp := P.phase_window_support w hw hj'
  have hRootSupp := P.phase_window_root_support w hw hj'
  obtain ⟨dv,hdvm,hdv,hvCost⟩ := hVol hn (p k) pair (r.scale_pos k) (r.smooth k).2.1 P.O
    (zero_lt_two.trans_le hj) P.indices P.hN M P.Q hT hT₁ hTU hTail hNorm hL
  obtain ⟨de,hdem,hde,heCost⟩ := hEnergy hn (p k) pair (r.scale_pos k) (r.smooth k).2.1 P.O
    (zero_lt_two.trans_le hj) P.indices P.hN M P.Q hT hT₁ hTU hTail hNorm hL hv
      (fun i hi t=>ae_of_all _ (hSupp.2 i hi t))
  obtain ⟨dr,hdrm,hdr,hrCost⟩ := hRoots hn (p k) pair (r.scale_pos k) (r.smooth k).2.1 P.O
    (zero_lt_two.trans_le hj) P.indices P.hN M P.Q hT hT₁ hTU hTail hNorm hL hv
      (fun i hi t=>ae_of_all _ (hRootSupp.2 i hi t))
  have hAvol := (recovery_smooth_graph_volume_cost (p:=p k) (pair:=pair) hn (r.scale_pos k) a (r.smooth k).2.1).trans
    (ENNReal.ofReal_le_ofReal hNorm)
  have hMvol := (recovery_graph_volume_cost (p:=p k) (pair:=pair) hn (r.scale_pos k) M).trans
    (ENNReal.ofReal_le_ofReal hM)
  have hAint := (recovery_smooth_graph_intrinsic_cost (p:=p k) (pair:=pair) hn (r.scale_pos k) a (r.smooth k).2.1).trans
    (ENNReal.ofReal_le_ofReal hNorm)
  have hMint := (recovery_graph_intrinsic_cost (p:=p k) (pair:=pair) hn (r.scale_pos k) M).trans
    (ENNReal.ofReal_le_ofReal hM)
  have hVcost : recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻ x,ENNReal.ofReal (s*‖dv i t x‖^2) ∂round (I k).dim)≤M₂ := by
    refine hvCost.trans ?_
    exact mul_le_mul' le_rfl (add_le_add (add_le_add (add_le_add (add_le_add
      (mul_le_mul' le_rfl hAvol) le_rfl) le_rfl) (mul_le_mul' le_rfl hMvol)) (mul_le_mul' le_rfl hVolume))
  have hIcost : recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻ x,ENNReal.ofReal ⟪A x (de i t x),de i t x⟫_ℝ ∂τ)≤M₃ := by
    refine heCost.trans ?_
    exact mul_le_mul' le_rfl (add_le_add (add_le_add (add_le_add (add_le_add
      (mul_le_mul' le_rfl hAint) le_rfl) le_rfl) (mul_le_mul' le_rfl hMint)) (mul_le_mul' le_rfl hBand))
  have hRcost : recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻ x,ENNReal.ofReal ⟪A x (dr i t x),dr i t x⟫_ℝ ∂τ)≤M₄ := by
    refine hrCost.trans ?_
    exact mul_le_mul' le_rfl (add_le_add (add_le_add (add_le_add (add_le_add
      (mul_le_mul' le_rfl hAint) le_rfl) le_rfl) (mul_le_mul' le_rfl hMint)) (mul_le_mul' le_rfl hBand))
  have hMassCost : recoveryBracket P.indices P.list.weight T
    (fun i t=>∫⁻ x,ENNReal.ofReal (η i t x) ∂τ)≤M₁ :=
    actual_phase_window_mass_bound P w hw hj' hTU
  have hGradEq (i : ℕ) (hi : i∈P.indices) (t : ℝ) (ht : t∈Ioc 0 T) :
      dv i t=ᵐ[τ] de i t :=
    (Measure.absolutelyContinuous_of_le_smul (p k).weighted_le) (recovery_volumeHOne_gradient_unique hn (hdv i hi t ht) (hde i hi t ht))
  have hVcost' : recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻ x,ENNReal.ofReal ⟪A x (dv i t x),dv i t x⟫_ℝ ∂τ)≤M₃ := by
    refine (recoveryBracket_mono_ae P.indices P.list.weight T ?_).trans hIcost
    intro i hi
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) T)))] with t ht
    exact (lintegral_congr_ae ((hGradEq i hi t ht).mono fun x hx=>congrArg (fun z=>ENNReal.ofReal ⟪A x z,z⟫_ℝ) hx)).le
  rw [← ENNReal.ofReal_toReal hM₁] at hMassCost
  rw [← ENNReal.ofReal_toReal hM₂] at hVcost
  rw [← ENNReal.ofReal_toReal hM₃] at hVcost'
  rw [← ENNReal.ofReal_toReal hM₄] at hRcost
  exact ⟨⟨dv,dr,hdvm,hdrm,hdv,hdr,hMassCost,hVcost,hVcost',hRcost⟩⟩

end YauGap.Recovery
