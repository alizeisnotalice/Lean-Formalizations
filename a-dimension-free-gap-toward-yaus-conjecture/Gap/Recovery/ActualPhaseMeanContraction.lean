module
public import Gap.Recovery.ActualPhaseCenterPairBounds
public import Gap.Recovery.ActualPhaseBorelHeatDual
public import Gap.Recovery.ActualPhaseFirstDualReceiver

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Comparison InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff Topology
set_option maxHeartbeats 2500000
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

def phaseTensorInFirstLinear (n : ℕ) : TensorCoordinates n→ₗ[ℝ] (Amb n→L[ℝ] RankThree n) where
  toFun := phaseTensorInFirst
  map_add' J K := by
    ext u a
    change u.ofLp a.1*(J+K).ofLp a.2=_
    simp [phaseTensorInFirst,phaseTensorProduct,mul_add]
  map_smul' c J := by
    ext u a
    change u.ofLp a.1*(c • J).ofLp a.2=_
    simp [phaseTensorInFirst,phaseTensorProduct,mul_left_comm]

theorem phaseContractTest_continuous :
    Continuous (fun z : TensorCoordinates n×RankThree n=>phaseContractTest z.1 z.2) := by
  let L := phaseTensorInFirstLinear n
  have hL : Continuous L := LinearMap.continuous_of_finiteDimensional _
  exact ((ContinuousLinearMap.adjoint : (Amb n→L[ℝ] RankThree n)≃ₗᵢ[ℝ] RankThree n→L[ℝ] Amb n).continuous.comp
    (hL.comp continuous_fst)).clm_apply continuous_snd

theorem phaseActualCenterMean_measurable (hn : 0<n) (h : SmoothPair ρ A)
    {l : ℝ} (hl : 0<l) {w : Amb n→ℝ} (hw : Measurable w) :
    Measurable (phaseActualCenterMean hn l w A) := by
  have hm := centerNormalMass_measurable hn hl hw
  have hN := centerNormalMoment_measurable hn hl hw (continuous_complement h.2.1.continuous)
  exact hm.inv.smul hN

/-- After the center replacement the actual test is the contraction
with the actual normalized mean projector, restricted to good centers. -/
def phaseCenterMeanTest (hn : 0<n) (l : ℝ) (w : Amb n→ℝ) (A : Amb n→End n)
    (D : Set (Amb n)) (Y : Amb n→RankThree n) : Amb n→Amb n :=
  Dᶜ.indicator (fun x=>phaseContractTest (phaseActualCenterMean hn l w A x) (Y x))

theorem phaseCenterMeanTest_measurable (hn : 0<n) (h : SmoothPair ρ A)
    {l : ℝ} (hl : 0<l) {w : Amb n→ℝ} (hw : Measurable w)
    {D : Set (Amb n)} (hD : MeasurableSet D)
    {Y : Amb n→RankThree n} (hY : Measurable Y) :
    Measurable (phaseCenterMeanTest hn l w A D Y) :=
  (phaseContractTest_continuous.measurable.comp
    ((phaseActualCenterMean_measurable hn h hl hw).prodMk hY)).indicator hD.compl

theorem phaseCenterMeanTest_norm (hn : 0<n) (h : SmoothPair ρ A)
    {l : ℝ} (hl : 0<l) (N : PhaseNormalSampling A) {w : Amb n→ℝ} (hw : Charge w)
    (D : Set (Amb n)) (Y : Amb n→RankThree n) {x : Amb n} (hx : ‖x‖=Real.sqrt n) :
    ‖phaseCenterMeanTest hn l w A D Y x‖≤‖Y x‖ := by
  by_cases hxD : x∈D
  · simp [phaseCenterMeanTest,hxD]
  · unfold phaseCenterMeanTest
    rw [Set.indicator_of_mem (show x∈Dᶜ from hxD)]
    obtain ⟨M,hM⟩ := hw.bdd
    obtain ⟨C⟩ := exists_phase_physical_center_law hn h hl N hw.meas
      (M:=max 0 M) (le_max_left _ _)
      (fun y hy=>⟨hw.pos y hy,((le_abs_self _).trans (hM y hy)).trans (le_max_right _ _)⟩)
      (⟨x,hx⟩ : PhaseSphere n)
    have hC := @phaseActualCenterMean_norm n A hn l N w (⟨x,hx⟩ : PhaseSphere n) C
    change ‖phaseActualCenterMean hn l w A x‖≤1 at hC
    have h1 := phaseContractTest_norm (phaseActualCenterMean hn l w A x) (Y x)
    exact h1.trans (mul_le_of_le_one_left (norm_nonneg (Y x)) hC)

/-- Exact first-dual control over the remaining mean contraction
pairing with a true arbitrary Borel test. The regularization cost is
the volume heat gain, by lifting to the actual Hilbert tensor heat
and dense L² instead of assuming smoothness of the center sets. -/
theorem actual_phase_mean_pair_bound (hn : 0<n) (h : SmoothPair ρ A)
    {t l : ℝ} (ht : 0<t) (hl : 0<l) (N : PhaseNormalSampling A)
    {w : Amb n→ℝ} (hw : Charge w) {D : Set (Amb n)} (hD : MeasurableSet D)
    (Y : SmoothRankThreeFields n)
    {X : Amb n→Amb n} (hX : Measurable X) (hXT : RankOne.Tangent X)
    {M : ℝ} (hM : 0≤M) (hXb : ∀ x,‖x‖=Real.sqrt n→‖X x‖≤M) :
    |roundVectorPair n (vectorRotationHeat hn l.toNNReal X)
      (phaseCenterMeanTest hn l w A D Y.val)|≤
      Real.sqrt 2 * roundTangentDualNorm n t X * Real.sqrt ((1/2+l/t)/l) *
      Real.sqrt (∫ x,‖Y.val x‖^2 ∂round n) := by
  let U := phaseCenterMeanTest hn l w A D Y.val
  have hU : Measurable U := phaseCenterMeanTest_measurable hn h hl hw.meas hD (smoothRankThree Y).continuous.measurable
  have hUp (x : Amb n) (hx : ‖x‖=Real.sqrt n) : ‖U x‖≤‖Y.val x‖ :=
    phaseCenterMeanTest_norm hn h hl N hw D Y.val hx
  obtain ⟨B,hB⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    (smoothRankThree Y).continuous.continuousOn
  have hUb (x : Amb n) (hx : ‖x‖=Real.sqrt n) : ‖U x‖≤max 0 B :=
    (hUp x hx).trans ((hB x (mem_sphere_zero_iff_norm.mpr hx)).trans (le_max_right _ _))
  have hE := (RankOne.embed n).continuous.measurable
  have hX2 : MemLp X 2 (round n) := MemLp.of_bound hX.aestronglyMeasurable M
    ((round_support n).mono hXb)
  have hD₀ := phase_roundTangentDualNorm_dualBound ht hX2
  have hDT := RankOne.DualBound.lift hn ht (roundTangentDualNorm_nonneg n t X) hXT hD₀
  have hT := phase_rankThree_heat_dual_borel_pair hn ht hl
    (mul_nonneg (roundTangentDualNorm_nonneg n t X) (Real.sqrt_nonneg 2))
    (hE.comp hX) (hE.comp hU) hM (le_max_left _ _)
    (fun x hx=>by simpa only [Function.comp_apply,LinearIsometry.norm_map] using hXb x hx)
    (fun x hx=>by simpa only [Function.comp_apply,LinearIsometry.norm_map] using hUb x hx) hDT
  have hEq : roundRankThreePair n (rankThreeRotationHeat hn l.toNNReal (RankOne.embed n ∘ X))
    (RankOne.embed n ∘ U)=roundVectorPair n (vectorRotationHeat hn l.toNNReal X) U := by
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      change ⟪rankThreeRotationHeat hn l.toNNReal (RankOne.embed n ∘ X) x,RankOne.embed n (U x)⟫_ℝ=_
      rw [RankOne.heat_embed hn l.toNNReal X x,LinearIsometry.inner_map_map]
  rw [hEq] at hT
  simp only [Function.comp_apply,LinearIsometry.norm_map] at hT
  have hUi : Integrable (fun x=>‖U x‖^2) (round n) :=
    (MemLp.of_bound hU.aestronglyMeasurable (max 0 B) ((round_support n).mono hUb) :
      MemLp U 2 (round n)).integrable_norm_pow (p:=2) (by decide)
  have hVol : (∫ x,‖U x‖^2 ∂round n)≤∫ x,‖Y.val x‖^2 ∂round n :=
    integral_mono_ae hUi (round_integrable_of_continuous ((smoothRankThree Y).continuous.norm.pow 2))
      ((round_support n).mono fun x hx=>pow_le_pow_left₀ (norm_nonneg _) (hUp x hx) 2)
  refine hT.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVol) ?_).trans_eq (by ring))
  exact mul_nonneg (mul_nonneg (roundTangentDualNorm_nonneg n t X) (Real.sqrt_nonneg 2)) (Real.sqrt_nonneg _)

end YauGap.Recovery
