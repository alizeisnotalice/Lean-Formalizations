module

public import Gap.Endpoint.CommonMovingScore
public import Gap.Endpoint.CommonScaleGrowth
public import Gap.Endpoint.ActualTemporalActivation
public import Gap.Recovery.CommonWeight

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Moving Selection Heat Recovery Geometry
open scoped Topology ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- A physical Bellman obstacle and its bounded input for a common source.
The finite family may use different smoothing parameters and thresholds. -/
structure CommonObstacle (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) (s : ℝ) where
  ε : ℝ
  b : ℝ
  M : ℝ
  ε_pos : 0 < ε
  b_nonneg : 0 ≤ b
  M_nonneg : 0 ≤ M
  u : RoundDomain n
  q : RoundDomain n
  source_bound : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M
  obstacle_eq : ∀ᵐ y ∂weighted ρ, max
    (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
    (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0

variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ}

/-- The fixed positive scalar weight on the stationary law. -/
def CommonObstacle.weight (O : CommonObstacle hn p h s) :=
  obstacleWeight O.b (weightedH2Value p O.u)

/-- The physical intrinsic auxiliary profile in the positive correction. -/
def CommonObstacle.auxiliary (O : CommonObstacle hn p h s) (r : ℝ) :=
  intrinsicAuxiliaryGraph hn p h (pow_pos O.ε_pos 2) |weightedH2Value p O.q| r

/-- The corrected moving scalar heat density with the common-weight coefficient. -/
def CommonObstacle.density (O : CommonObstacle hn p h s) :=
  commonComponentMovingDensity hn p h O.ε_pos O.b O.u O.q

/-- Dominating both constituent sources, the increased correction also
preserves positivity when the auxiliary source is nonzero. -/
theorem CommonObstacle.density_bounds (O : CommonObstacle hn p h s) (hs : 0 ≤ s)
    {r : ℝ} (hr : 0 < r) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    0 ≤ stressHeatApply (weighted ρ) O.weight r x ∧
      stressHeatApply (weighted ρ) O.weight r x ≤ O.density r x ∧
      (weightedH2Value p O.q ≠ 0 → 0 < O.density r x) := by
  let τ := weighted ρ
  let W := O.weight
  let G := O.auxiliary r
  let a := auxiliaryCorrectionCoeff O.ε
  let c := commonAuxiliaryCorrectionCoeff O.ε
  let R₀ := auxiliaryQuartic a r p G
  let R := auxiliaryQuartic c r p G
  have hW : ∀ᵐ y ∂τ, weightedH2Value p O.u y ≤ O.M := by
    filter_upwards [obstacle_solution_below hn p h hs O.ε_pos.le O.obstacle_eq,O.source_bound] with y hu hq
    exact hu.trans ((le_abs_self _).trans hq)
  have hG : ∀ᵐ y ∂τ, weightedH2Value p G y ≤ O.M := by
    apply intrinsicAuxiliaryGraph_le_const
    filter_upwards [O.source_bound,Lp.coeFn_abs (weightedH2Value p O.q)] with y hy hx
    exact hx.trans_le hy
  have hWi : Integrable W τ := obstacleWeight_integrable p h O.u O.b O.M hW
  have hGi := obstacleWeight_integrable p h G 0 O.M hG
  have hRi : Integrable R τ := hGi.const_mul (c*r^4)
  have hR₀i : Integrable R₀ τ := hGi.const_mul (a*r^4)
  have hC : 0 ≤ c := by dsimp [c,commonAuxiliaryCorrectionCoeff]; positivity
  have hC0 : a ≤ c := by
    dsimp [a,c,commonAuxiliaryCorrectionCoeff,auxiliaryCorrectionCoeff]
    gcongr
    norm_num
  refine ⟨stressHeatApply_nonneg hn hr hx h.2.2.1.2.1 (Eventually.of_forall fun y =>
    obstacleWeight_nonneg _ _ _), ?_, ?_⟩
  · exact stressHeatApply_mono hn hr hx h.2.2.1.2.1 hWi (hWi.add hRi)
      (Eventually.of_forall fun y => le_add_of_nonneg_right
        (mul_nonneg (by positivity : 0 ≤ c*r^4) (obstacleWeight_nonneg _ _ _)))
  · intro hq
    have hP := actualMovingDensity_positive hn p h (b := O.b) hs O.ε_pos O.M_nonneg O.u O.q O.source_bound
      hq O.obstacle_eq hr hx
    refine hP.trans_le <| stressHeatApply_mono hn hr hx h.2.2.1.2.1 (hWi.add hR₀i) (hWi.add hRi) ?_
    apply Eventually.of_forall
    intro y
    change W y + a*r^4 * obstacleWeight 0 (weightedH2Value p G) y ≤
      W y + c*r^4 * obstacleWeight 0 (weightedH2Value p G) y
    exact add_le_add_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0 (pow_nonneg hr.le 4))
        (obstacleWeight_nonneg 0 (weightedH2Value p G) y)) _

/-- Bound the corrected density at a fixed input. The bound is used to
obtain the `O(t)` start of activation. -/
theorem common_component_density_bounded (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0) :
    ∃ B ≥ 0, ∀ r ∈ Ioc 0 (ε^2/32), ∀ x, ‖x‖ = Real.sqrt n →
      commonComponentMovingDensity hn p h hε b u q r x ≤ B := by
  let U := ε^2/32
  let C := commonAuxiliaryCorrectionCoeff ε
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value p u)
  let R r := auxiliaryQuartic C r p
    (intrinsicAuxiliaryGraph hn p h (pow_pos hε 2) |weightedH2Value p q| r)
  have hC : 0 ≤ C := by unfold C commonAuxiliaryCorrectionCoeff; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  let B := max p.upper 0 * (M^4+C*U^4*M^4)
  have hB : 0 ≤ B := mul_nonneg (le_max_right _ _) (by positivity)
  refine ⟨B,hB,fun r hr x hx => ?_⟩
  have hVu : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs.le hε.le hu,hq] with y huy hqy
    exact huy.trans ((le_abs_self _).trans hqy)
  let G := intrinsicAuxiliaryGraph hn p h (pow_pos hε 2) |weightedH2Value p q| r
  have hGV : ∀ᵐ y ∂τ, weightedH2Value p G y ≤ M := by
    apply intrinsicAuxiliaryGraph_le_const
    filter_upwards [hq,Lp.coeFn_abs (weightedH2Value p q)] with y hqy hy
    exact hy.trans_le hqy
  have hBound : ∀ᵐ y ∂round n, ρ y * (W y + R r y) ≤ B := by
    have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
    filter_upwards [hAC hVu,hAC hGV,round_support n] with y hy hu' hrad
    have hW : W y ≤ M^4 := by
      change (max (weightedH2Value p u y-b) 0)^4 ≤ M^4
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith only [hy,hb]) hM) _
    have hR : R r y ≤ C*U^4*M^4 := by
      change C*r^4*(max (weightedH2Value p G y-0) 0)^4 ≤ _
      rw [sub_zero]
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2 4) hC
      · exact pow_le_pow_left₀ (le_max_right _ _) (max_le hu' hM) _
      · exact pow_nonneg (le_max_right _ _) _
      · positivity
    have hR₀ : 0 ≤ R r y := by unfold R auxiliaryQuartic obstacleWeight; positivity
    have hW₀ : 0 ≤ W y := obstacleWeight_nonneg _ _ _
    exact mul_le_mul ((p.le_upper y hrad).trans (le_max_left _ _))
      (add_le_add hW hR) (add_nonneg hW₀ hR₀) (le_max_right _ _)
  have hSrc : Integrable (fun y => ρ y*(W y+R r y)) (round n) := by
    apply Integrable.of_bound
    · have hc (a : ℝ) : Continuous (fun z : ℝ => (max (z-a) 0)^4) :=
        (((continuous_id.sub continuous_const).max continuous_const).pow 4)
      have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
      have hWm := (hc b).comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (weightedH2Value p u)).mono_ac hAC)
      have hRm := ((hc 0).comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (weightedH2Value p G)).mono_ac hAC)).const_mul (C*r^4)
      exact h.1.continuous.aestronglyMeasurable.mul (hWm.add hRm)
    · filter_upwards [hBound,round_support n] with y hy hrad
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact hy
      · exact mul_nonneg (h.2.2.2 y hrad).1.le
          (add_nonneg (obstacleWeight_nonneg _ _ _) (by unfold R auxiliaryQuartic obstacleWeight; positivity))
  have he : commonComponentMovingDensity hn p h hε b u q r x =
      heatApply (Heat.kernel n) r (fun y => ρ y*(W y+R r y)) x := by
    unfold commonComponentMovingDensity stressHeatApply
    rw [weighted_integral_eq_mul h,heatApply,ite_eq_right hr.1.ne']
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => by
      dsimp only [Pi.add_apply]
      ring
  rw [he]
  exact (round_heat_apply_mono_ae hn hr.1 hx hSrc (integrable_const B) hBound).trans_eq
    (round_heat_apply_const hn hr.1.le hx B)

/-- Positive corrected sources of (M:5), with a common upper time and a
finite weight list that may vary with the input geometry. -/
structure CommonPhysicalSources (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (s : ℝ) (ι : Type*) where
  indices : Finset ι
  c : ι → ℝ
  positive : ∀ i ∈ indices, 0 < c i
  component : ι → CommonObstacle hn p h s
  U : ℝ
  U_pos : 0 < U
  within_times : ∀ i ∈ indices, U ≤ (component i).ε^2/32
  nontrivial : ∃ i ∈ indices, weightedH2Value p (component i).q ≠ 0

variable {ι : Type*}

def CommonPhysicalSources.weight (S : CommonPhysicalSources hn p h s ι) :=
  commonWeight S.indices S.c (fun i => (S.component i).b)
    (fun i => weightedH2Value p (S.component i).u)

def CommonPhysicalSources.correction (S : CommonPhysicalSources hn p h s ι) (r : ℝ) (y : Amb n) : ℝ :=
  ∑ i ∈ S.indices, S.c i*auxiliaryQuartic (commonAuxiliaryCorrectionCoeff (S.component i).ε)
    r p ((S.component i).auxiliary r) y

def CommonPhysicalSources.density (S : CommonPhysicalSources hn p h s ι) (r : ℝ) (x : Amb n) : ℝ :=
  if r ∈ Ioc 0 S.U then ∑ i ∈ S.indices, S.c i*(S.component i).density r x else 0

/-- The defining finite sum is exactly the single scalar heat of the
common weight plus its evolving positive correction. -/
theorem CommonPhysicalSources.density_eq_stressHeat (S : CommonPhysicalSources hn p h s ι) (hs : 0 ≤ s)
    {r : ℝ} (hr : r ∈ Ioc 0 S.U) (x : Amb n) :
    S.density r x = stressHeatApply (weighted ρ) (S.weight+S.correction r) r x := by
  let τ := weighted ρ
  let K := fun y => kernel n r x y
  let Z i := fun y => (S.component i).weight y + auxiliaryQuartic
    (commonAuxiliaryCorrectionCoeff (S.component i).ε) r p ((S.component i).auxiliary r) y
  have hZ (i : ι) (hi : i ∈ S.indices) : Integrable (Z i) τ := by
    let O := S.component i
    have hU : ∀ᵐ y ∂τ, weightedH2Value p O.u y ≤ O.M := by
      filter_upwards [obstacle_solution_below hn p h hs O.ε_pos.le O.obstacle_eq,O.source_bound] with y hy hz
      exact hy.trans ((le_abs_self _).trans hz)
    have hG : ∀ᵐ y ∂τ, weightedH2Value p (O.auxiliary r) y ≤ O.M := by
      apply intrinsicAuxiliaryGraph_le_const
      filter_upwards [O.source_bound,Lp.coeFn_abs (weightedH2Value p O.q)] with y hy hz
      exact hz.trans_le hy
    exact (obstacleWeight_integrable p h O.u O.b O.M hU).add
      ((obstacleWeight_integrable p h (O.auxiliary r) 0 O.M hG).const_mul _)
  have hEq (y : Amb n) : K y * ((S.weight+S.correction r) y) =
      ∑ i ∈ S.indices, S.c i*(K y*Z i y) := by
    change K y * ((∑ i ∈ S.indices, S.c i*(S.component i).weight y) +
      (∑ i ∈ S.indices, S.c i*auxiliaryQuartic (commonAuxiliaryCorrectionCoeff (S.component i).ε)
        r p ((S.component i).auxiliary r) y)) = _
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [Z]; ring
  rw [CommonPhysicalSources.density,ite_eq_left hr]
  change (∑ i ∈ S.indices, S.c i*(S.component i).density r x) =
    ∫ y, K y * ((S.weight+S.correction r) y) ∂τ
  simp_rw [hEq]
  rw [integral_finsetSum S.indices (fun i hi =>
    (integrable_stressHeatApply hn hr.1 h.2.2.1.2.1 (hZ i hi)).const_mul _)]
  exact Finset.sum_congr rfl fun i _ => (integral_const_mul (S.c i) (fun y => K y * Z i y)).symm

/-- The finite physical sum keeps the exact improved differential lower
bound. The coefficient is independent of the size of the list. -/
theorem CommonPhysicalSources.density_derivative (S : CommonPhysicalSources hn p h s ι) (hs : 0 ≤ s)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {r : ℝ} (hr : r ∈ Ioc 0 S.U) :
    let H := fun t => ∑ i ∈ S.indices, S.c i*(S.component i).density t x
    DifferentiableAt ℝ H r ∧ -(201/400)*H r/r ≤ deriv H r := by
  let f i := fun t => (S.component i).density t x
  let H := fun t => ∑ i ∈ S.indices, S.c i*f i t
  have hDeriv (i : ι) (hi : i ∈ S.indices) :=
    let O := S.component i
    (common_component_moving_normal_score hn p h hs O.ε_pos O.b_nonneg O.M_nonneg O.u O.q
      O.source_bound O.obstacle_eq hr.1 (hr.2.trans (S.within_times i hi)) hx).1
  have hD : HasDerivAt H (∑ i ∈ S.indices, S.c i*deriv (f i) r) r :=
    HasDerivAt.fun_sum fun i hi => (hDeriv i hi).1.hasDerivAt.const_mul _
  refine ⟨hD.differentiableAt,?_⟩
  change -(201/400)*H r/r ≤ deriv H r
  rw [hD.deriv]
  have hSum := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hDeriv i hi).2 (S.positive i hi).le)
  change (∑ i ∈ S.indices, S.c i*(-(201/400)*f i r/r)) ≤ _ at hSum
  unfold H
  rw [Finset.mul_sum,Finset.sum_div]
  exact (Finset.sum_congr rfl fun i _ => by ring).le.trans hSum

/-- Measurability and the pointwise cap on the common raw input. -/
theorem CommonPhysicalSources.density_measurable_bounded (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) : Measurable (fun r => S.density r x) ∧
    (∀ r > 0, 0 ≤ S.density r x) ∧ (∀ r ∈ Ioc 0 S.U, 0 < S.density r x) ∧
      ∃ B ≥ 0, ∀ r ∈ Ioc 0 S.U, S.density r x ≤ B := by
  let H := fun r => ∑ i ∈ S.indices, S.c i*(S.component i).density r x
  have hH : ContinuousOn H (Ioc 0 S.U) := fun _ hr =>
    (S.density_derivative hs.le hx hr).1.continuousAt.continuousWithinAt
  have hnonneg (i : ι) (r : ℝ) (hr : 0 < r) :=
    ((S.component i).density_bounds hs.le hr hx).1.trans ((S.component i).density_bounds hs.le hr hx).2.1
  obtain ⟨i₀,hi₀,hq₀⟩ := S.nontrivial
  refine ⟨hH.measurable_piecewise continuous_const.continuousOn measurableSet_Ioc,?_,?_,?_⟩
  · intro r hr
    by_cases hI : r ∈ Ioc 0 S.U
    · rw [CommonPhysicalSources.density,ite_eq_left hI]
      exact Finset.sum_nonneg fun i hi => mul_nonneg (S.positive i hi).le (hnonneg i r hr)
    · rw [CommonPhysicalSources.density,ite_eq_right hI]
  · intro r hr
    rw [CommonPhysicalSources.density,ite_eq_left hr]
    exact (mul_pos (S.positive i₀ hi₀) (((S.component i₀).density_bounds hs.le hr.1 hx).2.2 hq₀)).trans_le
      (Finset.single_le_sum (fun i hi => mul_nonneg (S.positive i hi).le (hnonneg i r hr.1)) hi₀)
  · have hB (i : ι) (hi : i ∈ S.indices) : ∃ B ≥ 0, ∀ r ∈ Ioc 0 S.U,
        (S.component i).density r x ≤ B := by
      let O := S.component i
      obtain ⟨B,hB,hBd⟩ := common_component_density_bounded hn p h hs O.ε_pos O.b_nonneg O.M_nonneg
        O.u O.q O.source_bound O.obstacle_eq
      exact ⟨B,hB,fun r hr => hBd r ⟨hr.1,hr.2.trans (S.within_times i hi)⟩ x hx⟩
    choose B hB₀ hB₁ using hB
    classical
    let b i := if hi : i ∈ S.indices then B i hi else 0
    refine ⟨∑ i ∈ S.indices, S.c i*b i,Finset.sum_nonneg (fun i hi => ?_),fun r hr => ?_⟩
    · exact mul_nonneg (S.positive i hi).le (by simpa [b,hi] using hB₀ i hi)
    · rw [CommonPhysicalSources.density,ite_eq_left hr]
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (by simpa [b,hi] using hB₁ i hi r hr) (S.positive i hi).le

end YauGap.Endpoint
