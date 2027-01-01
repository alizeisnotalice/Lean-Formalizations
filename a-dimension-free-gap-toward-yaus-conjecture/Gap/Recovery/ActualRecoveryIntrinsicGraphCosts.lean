module

public import Gap.Recovery.ActualRecoveryIntrinsicStationary
public import Gap.Endpoint.WeakExteriorTermwise
public import Gap.Moving.ObstacleLinkedBudget

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}
  {hn : 0<n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A}
  {s : ℝ} {hs : 0<s} {a : Amb n→ℝ} {ha : ContDiff ℝ ∞ a} {L : NNReal}

theorem recovery_graph_intrinsic_cost (hn : 0<n) (hs : 0<s) (u : RoundDomain n) :
    (∫⁻ x,ENNReal.ofReal ⟪A x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ ∂weighted ρ)≤
      ENNReal.ofReal ((graphClipNorm p pair s u)^2) := by
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  have hM : MemLp (roundH2Gradient u) 2 (weighted ρ) :=
    ((Lp.memLp (roundH2Gradient u)).smul_measure ENNReal.coe_lt_top.ne).mono_measure p.weighted_le
  have hI := weak_stress_energy_integrable pair hM
  have hPos : ∀ᵐ x ∂weighted ρ,0≤⟪A x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ :=
    pair.2.2.1.2.1.mono fun x hx => (pair.2.2.2 x hx).2.1.2.2.1 _
  rw [← ofReal_integral_eq_lintegral_ofReal hI hPos,← graph_stress_energy_identity hn p pair,
    graphClipNorm_square hn p pair hs.le]
  apply ENNReal.ofReal_le_ofReal
  change physicalGraphEnergy p pair u ≤ _
  linarith only [sq_nonneg ‖weightedH2Value p u‖,mul_nonneg hs.le (sq_nonneg ‖roundH2Gradient u‖)]

theorem recovery_smooth_graph_intrinsic_cost (hn : 0<n) (hs : 0<s) (a : Amb n→ℝ)
    (ha : ContDiff ℝ ∞ a) :
    (∫⁻ x,ENNReal.ofReal ⟪A x (gradS a x),gradS a x⟫_ℝ ∂weighted ρ)≤
      ENNReal.ofReal ((graphClipNorm p pair s (smoothGraphMap n ⟨a,ha⟩))^2) := by
  have hG : roundH2Gradient (smoothGraphMap n ⟨a,ha⟩) =ᵐ[round n] gradS a :=
    (memLp_roundSupport (round_support n) (contDiff_gradS ha).continuous).coeFn_toLp
  have hGw : roundH2Gradient (smoothGraphMap n ⟨a,ha⟩) =ᵐ[weighted ρ] gradS a :=
    (Measure.absolutelyContinuous_of_le_smul p.weighted_le) hG
  refine le_trans ?_ (recovery_graph_intrinsic_cost (p:=p) (pair:=pair) hn hs (smoothGraphMap n ⟨a,ha⟩))
  exact le_of_eq (lintegral_congr_ae (hGw.mono fun x hx => congrArg (fun v => ENNReal.ofReal ⟪A x v,v⟫_ℝ) hx.symm))

theorem actual_recovery_base_intrinsic_costs
    (O : CommonOrderObstacleFamily hn p pair hs ha L) {j : ℕ} (hj : 0<j)
    (I : Finset ℕ) (hI : ∀ i∈I, i<O.N j)
    (hNorm : (graphClipNorm p pair s (smoothGraphMap n ⟨a,ha⟩))^2≤4)
    (hL : LipschitzWith L dyadicAmplitudeCutoff) :
    (∑ i∈I,ENNReal.ofReal (amplitudeLevel i)^2*
      (∫⁻ x,ENNReal.ofReal ⟪A x (roundH2Gradient (recoveryBaseMarkerDomain O j i) x),
        roundH2Gradient (recoveryBaseMarkerDomain O j i) x⟫_ℝ ∂weighted ρ))≤
      ENNReal.ofReal (50*commonOrderCostBound L j) ∧
    (∑ i∈I,ENNReal.ofReal (amplitudeLevel i)^2*
      (∫⁻ x,ENNReal.ofReal ⟪A x (roundH2Gradient (O.up j i) x),
        roundH2Gradient (O.up j i) x⟫_ℝ ∂weighted ρ))≤
      ENNReal.ofReal (50*commonOrderCostBound L j) := by
  let K i := commonOrderPhysicalCost (hn:=hn) (p:=p) (pair:=pair) hs ha j i
  have hK := common_order_physical_cost_sum (hn:=hn) (p:=p) (pair:=pair) hs ha hNorm hL hj I
  have hOne (i : ℕ) (hi : i∈I) (V : RoundDomain n)
      (hV : graphClipNorm p pair s V≤graphClipNorm p pair s (O.up j i)) :
      ENNReal.ofReal (amplitudeLevel i)^2*
      (∫⁻ x,ENNReal.ofReal ⟪A x (roundH2Gradient V x),roundH2Gradient V x⟫_ℝ ∂weighted ρ)≤
        ENNReal.ofReal (50*((amplitudeLevel i)^2*K i)) := by
    have hNN : 0≤graphClipNorm p pair s V := Real.sqrt_nonneg _
    have hSq := (pow_le_pow_left₀ hNN hV 2).trans (actual_recovery_obstacle_form_budget O hj (hI i hi))
    refine (mul_le_mul' le_rfl ((recovery_graph_intrinsic_cost (p:=p) (pair:=pair) hn hs V).trans
      (ENNReal.ofReal_le_ofReal hSq))).trans_eq ?_
    rw [← ENNReal.ofReal_pow (amplitudeLevel_pos i).le,← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  have hSum (V : ℕ→RoundDomain n) (hV : ∀ i∈I,graphClipNorm p pair s (V i)≤graphClipNorm p pair s (O.up j i)) :
      (∑ i∈I,ENNReal.ofReal (amplitudeLevel i)^2*
        (∫⁻ x,ENNReal.ofReal ⟪A x (roundH2Gradient (V i) x),roundH2Gradient (V i) x⟫_ℝ ∂weighted ρ))≤
        ENNReal.ofReal (50*commonOrderCostBound L j) := by
    refine (Finset.sum_le_sum fun i hi=>hOne i hi (V i) (hV i hi)).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (by norm_num)
      (mul_nonneg (sq_nonneg _) (common_order_physical_cost_nonneg (hn:=hn) (p:=p) (pair:=pair) hs ha j i))),
      ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hK (by norm_num))
  exact ⟨hSum (recoveryBaseMarkerDomain O j) (fun i _=>actual_recovery_base_marker_norm_le O j i),
    hSum (O.up j) (fun _ _ => le_rfl)⟩

end YauGap.Recovery
