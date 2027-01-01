module

public import Gap.Recovery.ActualRecoveryM25CutoffData
public import Gap.Endpoint.CommonPhysicalOrderForm
public import Gap.Endpoint.CommonPhysicalOrderSum
public import Gap.Geometry.CommonM6ComponentBudgets

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection RecoveryGradientList
open scoped ENNReal ContDiff NNReal Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A}
  {s : ℝ} {hs : 0 < s} {a : Amb n → ℝ} {ha : ContDiff ℝ ∞ a} {L : NNReal}

def recoveryVolumeShape (ε θ M : ℝ) : ℝ := (1+commonAuxiliaryCorrectionCoeff ε)*M^2

theorem recoveryVolumeShape_nonneg (ε θ M : ℝ) : 0≤recoveryVolumeShape ε θ M := by
  unfold recoveryVolumeShape commonAuxiliaryCorrectionCoeff
  positivity

/-- In the actual existing M:6 shape, the same time-cost summand already
pays the new M:25 volume-band cost. -/
theorem recoveryVolumeShape_le_M6 (a b M₀ : ℝ) (D : NNReal) (D₃ D₀ ε θ M : ℝ) :
    recoveryVolumeShape ε θ M ≤ commonM6ComponentCoeff a b M₀ D D₃ D₀ ε θ M := by
  have hε : 0≤commonAuxiliaryCorrectionCoeff ε := by unfold commonAuxiliaryCorrectionCoeff; positivity
  have hCurl : 0≤commonM6CurlCoeff θ M := by unfold commonM6CurlCoeff; positivity
  have hTime : recoveryVolumeShape ε θ M ≤ |commonM6TimeCoeff ε M| := by
    refine le_trans ?_ (le_abs_self _)
    unfold recoveryVolumeShape commonM6TimeCoeff
    exact mul_le_mul_of_nonneg_right (by linarith only [hε]) (sq_nonneg _)
  unfold commonM6ComponentCoeff
  have h1 : 0≤|commonM6LinearCoeff a b M₀ D ε M| := abs_nonneg _
  have h2 : 0≤|commonBandLength 1 64*145+1| *M^2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have h3 : 0≤Real.sqrt D₃*Real.sqrt (commonM6CurlCoeff θ M) := by positivity
  have h4 : 0≤|D₀| *Real.sqrt (commonBandLength 1 64*commonM6CurlCoeff θ M+M^2) := by positivity
  linarith only [hTime,h1,h2,h3,h4,sq_nonneg M]

theorem recovery_bandRoundVolumeConstant_nonneg : 0≤bandRoundVolumeConstant (1/8) 16 := by
  unfold bandRoundVolumeConstant
  have h₁ : 0≤Real.log (16/(1/8:ℝ)) := Real.log_nonneg (by norm_num)
  have h₂ : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  positivity

theorem actual_recovery_row_volume_shape
    (O : CommonOrderObstacleFamily hn p pair hs ha L) (J i : ℕ) (c : ℕ→ℝ)
    (hc : ∀ j,0<c j) (hq : ∃ z∈commonOrderIndices J i O.N,weightedH2Value p (O.source z).q≠0)
    (D : ℝ→ℝ→ℝ→ℝ) (hD : ∀ ε θ M,recoveryVolumeShape ε θ M≤D ε θ M)
    {K : ℝ} :
    let X := (O.physicalSources J i c hc hq).pruneZero
    (∑ z∈X.indices,X.c z*(D (X.component z).ε (X.component z).b (X.component z).M*
      commonOrderPhysicalCost (hn:=hn) (p:=p) (pair:=pair) hs ha z.1 z.2.1))≤K →
    X.volumeBandBudget ≤ K := by
  intro X hK
  refine (Finset.sum_le_sum fun z hz => ?_).trans hK
  apply mul_le_mul_of_nonneg_left _ (X.positive z hz).le
  have hmem := mem_commonOrderIndices.mp (((O.physicalSources J i c hc hq).mem_pruneZero z).mp hz).1
  have hp : 0<z.1 := by have := (Finset.mem_Icc.mp hmem.1).1; omega
  have hq := (O.source_form hp (Finset.mem_Ico.mp hmem.2).2 z.2.2).2.1
  change ‖weightedH2Value p (X.component z).q‖^2 ≤
    commonOrderPhysicalCost (hn:=hn) (p:=p) (pair:=pair) hs ha z.1 z.2.1 at hq
  change recoveryVolumeShape (X.component z).ε (X.component z).b (X.component z).M *
    ‖weightedH2Value p (X.component z).q‖^2 ≤ _
  exact (mul_le_mul_of_nonneg_left hq (recoveryVolumeShape_nonneg ..)).trans
    (mul_le_mul_of_nonneg_right (hD ..) (common_order_physical_cost_nonneg hs ha _ _))

theorem actual_recovery_M25_volume_sum
    (O : CommonOrderObstacleFamily hn p pair hs ha L) (J : ℕ) (I : Finset ℕ) (c : ℕ→ℝ)
    (hc : ∀ j,0<c j) (hq : ∀ i∈I,∃ z∈commonOrderIndices J i O.N,weightedH2Value p (O.source z).q≠0)
    (Q : ℕ→CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))
    (hQ : ∀ i (hi : i∈I),Q i=(O.physicalSources J i c hc (hq i hi)).pruneZero)
    (D : ℝ→ℝ→ℝ→ℝ) (hD : ∀ ε θ M,recoveryVolumeShape ε θ M≤D ε θ M)
    (K : ℕ→ℝ) (hK : ∀ i∈I,0≤K i)
    (hCost : ∀ i∈I, (∑ z∈(Q i).indices,(Q i).c z*
      (D ((Q i).component z).ε ((Q i).component z).b ((Q i).component z).M*
      commonOrderPhysicalCost (hn:=hn) (p:=p) (pair:=pair) hs ha z.1 z.2.1))≤K i)
    {B : ℝ} (hB : (∑ i∈I, (amplitudeLevel i)^2*K i)≤B) :
    (∑ i∈I,ENNReal.ofReal (amplitudeLevel i)^2*
      ENNReal.ofReal (bandRoundVolumeConstant (1/8) 16*(Q i).volumeBandBudget))≤
      ENNReal.ofReal (bandRoundVolumeConstant (1/8) 16*B) := by
  let C := bandRoundVolumeConstant (1/8) 16
  have hC : 0≤C := recovery_bandRoundVolumeConstant_nonneg
  apply le_trans (b := ∑ i∈I,ENNReal.ofReal (amplitudeLevel i)^2*ENNReal.ofReal (C*K i))
  · apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hC
    have h := hCost i hi
    rw [hQ i hi] at h ⊢
    exact actual_recovery_row_volume_shape O J i c hc (hq i hi) D hD h
  · change (∑ i∈I,ENNReal.ofReal (amplitudeLevel i)^2*ENNReal.ofReal (C*K i))≤_
    -- combine the nonnegative terms without making any finite-measure approximation
    calc
      _ = ∑ i∈I,ENNReal.ofReal (C*((amplitudeLevel i)^2*K i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← ENNReal.ofReal_pow (amplitudeLevel_pos i).le,← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        ring
      _ = ENNReal.ofReal (C*∑ i∈I,(amplitudeLevel i)^2*K i) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg hC (mul_nonneg (sq_nonneg _) (hK i hi))),
          ← Finset.mul_sum]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hB hC)

theorem recovery_smooth_graph_volume_cost (hn : 0<n) (hs : 0<s)
    (a : Amb n→ℝ) (ha : ContDiff ℝ ∞ a) :
    (∫⁻ x,ENNReal.ofReal (s*‖gradS a x‖^2) ∂round n)≤
      ENNReal.ofReal ((graphClipNorm p pair s (smoothGraphMap n ⟨a,ha⟩))^2) := by
  have hG : roundH2Gradient (smoothGraphMap n ⟨a,ha⟩) =ᵐ[round n] gradS a :=
    (memLp_roundSupport (round_support n) (contDiff_gradS ha).continuous).coeFn_toLp
  have he : (∫⁻ x,ENNReal.ofReal (s*‖gradS a x‖^2) ∂round n) =
      ∫⁻ x,ENNReal.ofReal (s*‖roundH2Gradient (smoothGraphMap n ⟨a,ha⟩) x‖^2) ∂round n := by
    apply lintegral_congr_ae
    filter_upwards [hG] with x hx
    rw [hx]
  rw [he]
  exact recovery_graph_volume_cost (p:=p) (pair:=pair) hn hs _

end YauGap.Recovery
