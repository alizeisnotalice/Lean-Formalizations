module

public import Gap.Angular.ActualSingleBandVector
public import Gap.Angular.CentralDerivativeVector
public import Gap.Angular.WeakSobolevProduct

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

private theorem weighted_stress_vector_pair_integrable (h : SmoothPair ρ A)
    {d : Amb n → Amb n} (hd : MemLp d 2 (weighted ρ))
    {Y : Amb n → Amb n} (hY : Continuous Y) :
    Integrable (fun x ↦ ⟪A x (d x),Y x⟫_ℝ) (weighted ρ) := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := h.2.2.1.1
  let D x := A x (d x)
  have hD₀ : AEStronglyMeasurable D τ :=
    (ContinuousLinearMap.apply ℝ (Amb n)).aestronglyMeasurable_comp₂
      hd.aestronglyMeasurable h.2.1.continuous.aestronglyMeasurable
  have hD : MemLp D 2 τ := hd.norm.mono' hD₀ (by
    filter_upwards [h.2.2.1.2.1] with x hx
    change ‖A x (d x)‖ ≤ ‖d x‖
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hS := (h.2.2.2 x hx).2.1
    exact (potential_stress_apply_sq_le hS (d x)).trans (hS.2.2.2.1 _))
  have hY₂ := memLp_roundSupport h.2.2.1.2.1 hY
  have hI : Integrable (fun x ↦ ⟪(hD.toLp D) x,(hY₂.toLp Y) x⟫_ℝ) τ := L2.integrable_inner _ _
  refine hI.congr ?_
  filter_upwards [hD.coeFn_toLp,hY₂.coeFn_toLp] with x hx hy
  rw [hx,hy]

/-- For the weak product of the single obstacle and a central cutoff, the
true rank-one source splits into the local obstacle and the derivative
of the cutoff with the full positive weight in front of it. -/
theorem actual_single_central_vector_product_dual
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ z ∂weighted ρ, |weightedH2Value p q z| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ z ∂weighted ρ, max
      (obstacleY p h ε u z - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) z)
      (obstacleZ p h s ε u z - obstacleZ p h s ε q z) = 0)
    {t c C : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32)
    (hc : 0 < c) (hcC : c ≤ C)
    (hsmall : C*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1)
    {H : Amb n → ℝ} {dH : Amb n → Amb n} (hH : VolumeHOne H dH)
    (hHm : AEStronglyMeasurable H (weighted ρ)) (hHB : ∀ x, |H x| ≤ 1) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    let S := centralBand c C s v t
    let W := obstacleWeight b (weightedH2Value p u)
    let dW := obstacleWeightedGrad b p u
    let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(24*Real.exp 1935000)
    (∀ᵐ x ∂weighted ρ, x ∉ S → H x = 0 ∧ dH x = 0) →
    RankOne.DualBound t (fun x ↦ ρ x • A x (H x • dW x+W x • dH x))
      (Real.sqrt (K*C*s)*
        (Real.sqrt (∫ x in S,obstacleRelativeEnergy b p A u x ∂weighted ρ)+
          Real.sqrt (∫ x in S,W x*⟪A x (dH x),dH x⟫_ℝ ∂weighted ρ))) := by
  let τ := weighted ρ
  let μ := round n
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let S := centralBand c C s v t
  let W := obstacleWeight b (weightedH2Value p u)
  let dW := obstacleWeightedGrad b p u
  let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(24*Real.exp 1935000)
  let D := K*C*s
  let J₁ := ∫ x in S,obstacleRelativeEnergy b p A u x ∂τ
  let J₂ := ∫ x in S,W x*⟪A x (dH x),dH x⟫_ℝ ∂τ
  have hC : 0 ≤ C := hc.le.trans hcC
  have hD : 0 ≤ D := by unfold D K; positivity
  have huB : ∀ᵐ x ∂τ, weightedH2Value p u x ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs.le hε.le hu,hq] with x hx hy
    exact hx.trans ((le_abs_self _).trans hy)
  have hW : VolumeHOne W dW := obstacle_volumeHOne_actual p u b M huB
  have hWm : AEStronglyMeasurable W τ := by
    exact (continuous_posPow 4).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (weightedH2Value p u)).sub aestronglyMeasurable_const)
  have hWB : ∀ᵐ x ∂τ, 0 ≤ W x ∧ W x ≤ M^4 := huB.mono fun x hx ↦
    ⟨obstacleWeight_nonneg _ _ _,pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith only [hb,hx]) hM) _⟩
  have hdW : MemLp dW 2 τ := (hW.2.1.smul_measure (c := ENNReal.ofReal p.upper)
    ENNReal.ofReal_lt_top.ne).mono_measure p.weighted_le
  have hdH : MemLp dH 2 τ := (hH.2.1.smul_measure (c := ENNReal.ofReal p.upper)
    ENNReal.ofReal_lt_top.ne).mono_measure p.weighted_le
  have hd₁ : MemLp (fun x ↦ H x • dW x) 2 τ :=
    hdW.norm.mono' (hHm.smul hdW.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
      change ‖H x • dW x‖ ≤ ‖dW x‖
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hHB x))
  have hd₂ : MemLp (fun x ↦ W x • dH x) 2 τ :=
    (hdH.const_smul (M^4)).norm.mono' (hWm.smul hdH.aestronglyMeasurable) (hWB.mono fun x hx ↦ by
      change ‖W x • dH x‖ ≤ ‖M^4 • dH x‖
      rw [norm_smul,norm_smul,Real.norm_of_nonneg hx.1,Real.norm_of_nonneg (pow_nonneg hM 4)]
      exact mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _))
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
  have hv : Continuous (v t) := (actual_spatial_moving_scale hn p h hs hε hb hM u q hq hq₀ hu ht
    (by linarith only [ht,htU]) (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
  have hS : MeasurableSet S := (measurableSet_le measurable_const hv.measurable).inter
    (measurableSet_le hv.measurable measurable_const)
  change (∀ᵐ x ∂τ, x ∉ S → H x = 0 ∧ dH x = 0) → _
  intro hSupp Y hY hTY
  let I₁ x := H x*⟪A x (dW x),Y x⟫_ℝ
  let I₂ x := W x*⟪A x (dH x),Y x⟫_ℝ
  have hi₁ : Integrable I₁ τ := by
    have hi := weighted_stress_vector_pair_integrable h hd₁ hY.continuous
    simpa only [map_smul,real_inner_smul_left] using hi
  have hi₂ : Integrable I₂ τ := by
    have hi := weighted_stress_vector_pair_integrable h hd₂ hY.continuous
    simpa only [map_smul,real_inner_smul_left] using hi
  have hInt {F : Amb n → ℝ} (hF : ∀ᵐ x ∂τ, x ∉ S → F x = 0) :
      (∫ x,F x ∂τ) = ∫ x in S,F x ∂τ := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [hF] with x hx
    by_cases hxs : x ∈ S
    · rw [indicator_of_mem hxs]
    · rw [indicator_of_notMem hxs,hx hxs]
  have hI₁ := hInt (F := I₁) (hSupp.mono fun x hx hxS ↦ by unfold I₁; rw [(hx hxS).1,zero_mul])
  have hI₂ := hInt (F := I₂) (hSupp.mono fun x hx hxS ↦ by unfold I₂; rw [(hx hxS).2,map_zero,inner_zero_left,mul_zero])
  have hPair : (∫ x,⟪ρ x • A x (H x • dW x+W x • dH x),Y x⟫_ℝ ∂μ) =
      (∫ x in S,I₁ x ∂τ)+(∫ x in S,I₂ x ∂τ) := by
    rw [← hI₁,← hI₂,← integral_add hi₁ hi₂,weighted_integral_eq_mul h]
    apply integral_congr_ae
    exact ae_of_all _ fun _ ↦ by
      dsimp only [I₁,I₂]
      rw [map_add,map_smul,map_smul,real_inner_smul_left,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  have hT := actual_single_central_vector_trace hn p h hs hε hb hM u q hq hq₀ hu ht htU hc hcC hsmall hY hTY
  change (∫ x in S,W x*‖Y x‖^2 ∂τ) ≤ D*RankOne.hOne t Y^2 at hT
  have hTr := Real.sqrt_le_sqrt hT
  rw [Real.sqrt_mul hD,Real.sqrt_sq (show 0 ≤ RankOne.hOne t Y from Real.sqrt_nonneg _)] at hTr
  have h₁ := obstacle_vector_source_weighted_local_cost p h u b M huB hY.continuous S
    (hHm.mono_measure Measure.restrict_le_self) (ae_of_all _ hHB)
  have h₂ := (actual_central_cutoff_vector_cost p h hH (pow_nonneg hM 4) hWm hWB hY.continuous S).2
  change |∫ x,I₁ x ∂τ.restrict S| ≤ _ at h₁
  change |∫ x,I₂ x ∂τ.restrict S| ≤ _ at h₂
  change |∫ x,⟪ρ x • A x (H x • dW x+W x • dH x),Y x⟫_ℝ ∂μ| ≤
    Real.sqrt D*(Real.sqrt J₁+Real.sqrt J₂)*RankOne.hOne t Y
  rw [hPair]
  exact (abs_add_le _ _).trans ((add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hTr (Real.sqrt_nonneg _)))
    (h₂.trans (mul_le_mul_of_nonneg_left hTr (Real.sqrt_nonneg _)))).trans_eq (by unfold D; ring))

end YauGap.Geometry
