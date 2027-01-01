module
public import Gap.Recovery.ActualPhaseRankThreeHeatSmoothing
public import Gap.Recovery.ActualPhaseBorelRotationAdjoint
public import Gap.Geometry.SmoothVolumeDensity
public import Gap.Core.Transfer.Borel
public import Gap.Selection.RankThreeDualHeat

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Transfer InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff Topology
set_option maxHeartbeats 2800000
variable {n : ℕ}

theorem phase_rankThree_heat_borel (hn : 0<n) (l : NNReal)
    {V : Amb n→RankThree n} (hV : Measurable V) :
    Measurable (rankThreeRotationHeat hn l V) := by
  have h := rotation_integral_measurable hn
    (measurable_const : Measurable (fun _ : Amb n=>(l:ℝ))) (phase_rotateRankThree_borel hV).stronglyMeasurable
  unfold rankThreeRotationHeat
  simpa only [Real.toNNReal_coe] using h.measurable

theorem phase_rankThree_heat_bound (hn : 0<n) (l : NNReal)
    {V : Amb n→RankThree n} {M : ℝ}
    (hV : Measurable V) (hM : ∀ x,‖x‖=Real.sqrt n→‖V x‖≤M)
    {x : Amb n} (hx : ‖x‖=Real.sqrt n) :
    ‖rankThreeRotationHeat hn l V x‖≤M := by
  let μ := tensorHeatLaw n hn l
  let _ : IsProbabilityMeasure μ := tensorHeatLaw_probability hn l
  let Z := fun g : TensorRotationGroup n=>rotateRankThree g V x
  have hZ : Measurable Z :=
    Measurable.of_uncurry_left (f:=fun (x : Amb n) (g : TensorRotationGroup n)=>rotateRankThree g V x)
      (phase_rotateRankThree_borel hV)
  have hI : Integrable Z μ := Integrable.of_bound hZ.aestronglyMeasurable M
    (ae_of_all _ fun g=>phase_rotateRankThree_bound hM hx g)
  unfold rankThreeRotationHeat
  refine (norm_integral_le_integral_norm _).trans ?_
  exact (integral_mono hI.norm (integrable_const _) fun g=>phase_rotateRankThree_bound hM hx g).trans_eq (by simp)

/-- Real Borel heat-pair bound tested against arbitrary L² volume
fields. Obtained from the actual smooth heat smoothing bound via the
genuine dense L² embedding, not assumed weak regularity. -/
theorem phase_rankThree_heat_dual_borel_pair (hn : 0<n)
    {t l N : ℝ} (ht : 0<t) (hl : 0<l) (hN : 0≤N)
    {X Y : Amb n→RankThree n} (hX : Measurable X) (hY : Measurable Y)
    {M B : ℝ} (hM : 0≤M) (hB : 0≤B)
    (hXb : ∀ x,‖x‖=Real.sqrt n→‖X x‖≤M)
    (hYb : ∀ x,‖x‖=Real.sqrt n→‖Y x‖≤B)
    (hDual : RankThreeDualBound t X N) :
    |roundRankThreePair n (rankThreeRotationHeat hn l.toNNReal X) Y|≤
      N*Real.sqrt ((1/2+l/t)/l)*Real.sqrt (∫ x,‖Y x‖^2 ∂round n) := by
  let Xh := rankThreeRotationHeat hn l.toNNReal X
  have hXh : Measurable Xh := phase_rankThree_heat_borel hn _ hX
  have hXp : MemLp Xh 2 (round n) := MemLp.of_bound hXh.aestronglyMeasurable M
    ((round_support n).mono fun x hx=>phase_rankThree_heat_bound hn _ hX hXb hx)
  have hYp : MemLp Y 2 (round n) := MemLp.of_bound hY.aestronglyMeasurable B
    ((round_support n).mono hYb)
  let Z := hXp.toLp Xh
  let W := hYp.toLp Y
  let K := N*Real.sqrt ((1/2+l/t)/l)
  have hK : 0≤K := by positivity
  have hClosed : IsClosed {V : Lp (RankThree n) 2 (round n)| |⟪Z,V⟫_ℝ|≤K*‖V‖} :=
    isClosed_le (continuous_const.inner continuous_id).abs (continuous_norm.const_mul K)
  have hMain : W∈{V : Lp (RankThree n) 2 (round n)| |⟪Z,V⟫_ℝ|≤K*‖V‖} := by
    refine (smoothVolumeL2_denseRange (n:=n) (E:=RankThree n)).induction_on W hClosed ?_
    intro F
    change |⟪Z,smoothVolumeL2 F⟫_ℝ|≤K*‖smoothVolumeL2 F‖
    have hPair : ⟪Z,smoothVolumeL2 F⟫_ℝ=roundRankThreePair n Xh F.val := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hXp.coeFn_toLp,smoothVolumeL2_ae F] with x hx hy
      rw [hx,hy]
    obtain ⟨C,hC⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
      F.property.continuous.continuousOn
    have hCF (x : Amb n) (hx : ‖x‖=Real.sqrt n) : ‖F.val x‖≤max 0 C :=
      (hC x (mem_sphere_zero_iff_norm.mpr hx)).trans (le_max_right _ _)
    rw [hPair,← phase_roundRankThreePair_heat_selfAdjoint_borel hn l.toNNReal hX
       F.property.continuous.measurable hM (le_max_left _ _) hXb hCF]
    have hHeat := phase_rankThree_heat_smoothing_hOne hn F.property ht hl
    have hHeat' : rankThreeRoundH1 t (rankThreeRotationHeat hn l.toNNReal F.val)≤
        Real.sqrt ((1/2+l/t)/l)*Real.sqrt (∫ x,‖F.val x‖^2 ∂round n) := by
      apply (sq_le_sq₀ (rankThreeRoundH1_nonneg t _) (by positivity)).mp
      rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _)]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hl).2
      rw [mul_comm]
      exact hHeat
    have hNrm : ‖smoothVolumeL2 F‖=Real.sqrt (∫ x,‖F.val x‖^2 ∂round n) := by
      rw [← Real.sqrt_sq (norm_nonneg (smoothVolumeL2 F))]
      congr 1
      exact norm_sq_toLp _
    rw [hNrm]
    exact (hDual _ (rankThreeRotationHeat_contDiff hn _ F.property)).trans
      ((mul_le_mul_of_nonneg_left hHeat' hN).trans_eq (by unfold K;ring))
  have hP : ⟪Z,W⟫_ℝ=roundRankThreePair n Xh Y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hXp.coeFn_toLp,hYp.coeFn_toLp] with x hx hy
    rw [hx,hy]
  have hWn : ‖W‖=Real.sqrt (∫ x,‖Y x‖^2 ∂round n) := by
    rw [← Real.sqrt_sq (norm_nonneg W),norm_sq_toLp]
  change |⟪Z,W⟫_ℝ|≤K*‖W‖ at hMain
  rwa [hP,hWn] at hMain

end YauGap.Recovery
