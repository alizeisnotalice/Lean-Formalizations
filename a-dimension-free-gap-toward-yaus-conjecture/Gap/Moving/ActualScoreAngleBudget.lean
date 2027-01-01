module

public import Gap.Moving.WeakScoreContinuity
public import Gap.Moving.ActualActiveScoreBudget
public import Gap.Moving.MovingScoreCS

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric InnerProductSpace TensorProduct
open scoped ContDiff ENNReal TensorProduct RealInnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual truncated heat-time density obtained from the Pareto
average by the change of variables (l=zt). -/
def movingHeatTimeDensity (t l : ℝ) : ℝ := 96*t^96/l^97

def weakMovingHeatedAngle (n : ℕ) (τ : Measure (Amb n)) (A : Amb n → End n)
    (W : Amb n → ℝ) (l : ℝ) (x : Amb n) (e : Amb n ⊗[ℝ] Amb n) : ℝ :=
  ∫ y, kernel n l x y*W y*projectedLineGap n A e y ∂τ

def averagedWeakNormal (n : ℕ) (τ : Measure (Amb n)) (A : Amb n → End n)
    (W : Amb n → ℝ) (t L : ℝ) (x : Amb n) (e : Amb n ⊗[ℝ] Amb n) :
    Amb n ⊗[ℝ] Amb n :=
  ∫ l in Ioc t L, (movingHeatTimeDensity t l*l) • lineComplement e (normalScoreVector n τ A W l x)

set_option maxHeartbeats 850000 in
/-- The actual weighted squared normal score fits the moving log derivative.
This uses the same source as the weak angular score. -/
theorem actual_normal_angle_average (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {t L C₀ : ℝ} (ht : 0 < t) (hC : 0 < C₀) (htL : t ≤ L) (hL : L ≤ 2*cutoffTime t)
    (htU : 2*t ≤ ε^2/32) (hCut : 4*cutoffTime t ≤ ε^2/32)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {e : Amb n ⊗[ℝ] Amb n} (he : ‖e‖ = 1) :
    let τ := weighted ρ
    let W := obstacleWeight b (weightedH2Value p u)
    let v := fun l => movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q) l x
    let J := ∫ l in Ioc t L, movingHeatTimeDensity t l*weakMovingHeatedAngle n τ A W l x e
    v t ≤ C₀*s →
      0 ≤ J ∧ 0 ≤ t*deriv v t-v t/4 ∧
        ‖averagedWeakNormal n τ A W t L x e‖^2 ≤ J*(t*deriv v t-v t/4) := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let W := obstacleWeight b (weightedH2Value p u)
  let v := fun l => movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q) l x
  let C := auxiliaryCorrectionCoeff ε
  let G := fun l => intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q| l
  let R := fun l => auxiliaryQuartic C l p (G l)
  let α := fun l => weakMovingHeatedAngle n τ A W l x e
  let N := fun l => ∫ y, normalHeatScore A l x y * W y ∂τ
  let Ñ := fun l => ∫ y, normalHeatScore A l x y * (W+R l) y ∂τ
  let w := movingHeatTimeDensity t
  let J := Ioc t L
  let Z := fun l => (w l*l) • lineComplement e (normalScoreVector n τ A W l x)
  let F := fun l => w l*α l
  let B := fun l => w l*(l^2*N l)
  let β := t*deriv v t-v t/4
  change v t ≤ C₀*s → 0 ≤ (∫ l in J, F l) ∧ 0 ≤ β ∧
    ‖∫ l in J, Z l‖^2 ≤ (∫ l in J, F l)*β
  intro hv
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with y hu₁ hq₁
    exact hu₁.trans ((le_abs_self _).trans hq₁)
  have hW := obstacleWeight_memLp p pair u b M huM
  have hWi := hW.integrable (by norm_num)
  have hW₀ : 0 ≤ᵐ[τ] W := ae_of_all _ (fun y => obstacleWeight_nonneg _ _ y)
  have hPos (l : ℝ) (hl : 0 < l) : ∀ᵐ y ∂τ, 0 ≤ normalHeatScore A l x y := by
    filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1] with y hy hA
    exact div_nonneg (complement_pos hn hy hA _) (kernel_positive hn hl hx hy).le
  have hN₀ (l : ℝ) (hl : 0 < l) : 0 ≤ N l :=
    integral_nonneg_of_ae ((hPos l hl).mono fun y hy => mul_nonneg hy (obstacleWeight_nonneg _ _ y))
  have hα₀ (l : ℝ) (hl : 0 < l) : 0 ≤ α l := by
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1] with y hy
    exact mul_nonneg (mul_nonneg (kernel_positive hn hl hx hy).le (obstacleWeight_nonneg _ _ _))
      (projectedLineGap_and_normal_CS hn pair hy he (gradS (kernel n l x) y)).1
  have hN_le (l : ℝ) (hl : 0 < l) : N l ≤ Ñ l := by
    have hqψ : ∀ᵐ y ∂τ, (|weightedH2Value p q| : Lp ℝ 2 τ) y ≤ M := by
      filter_upwards [Lp.coeFn_abs (weightedH2Value p q),hq] with y hq₁ hq₂
      exact hq₁.trans_le hq₂
    have hG := intrinsicAuxiliaryGraph_le_const hn p pair (pow_pos hε 2) l M hqψ
    have hRi : Integrable (R l) τ := (obstacleWeight_integrable p pair (G l) 0 M hG).const_mul (C*l^4)
    apply integral_mono_ae (normalHeatScore_integrable_mul hn pair hl hx hWi)
      (normalHeatScore_integrable_mul hn pair hl hx (hWi.add hRi))
    filter_upwards [hPos l hl] with y hy
    have hC₀ : 0 ≤ C := by unfold C auxiliaryCorrectionCoeff; positivity
    have hR₀ : 0 ≤ R l y := mul_nonneg (mul_nonneg hC₀ (pow_nonneg hl.le _))
      (obstacleWeight_nonneg _ _ _)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hR₀) hy
  have hc := weak_score_time_continuous hn pair (L := L) ht hx hW e
  have hw : ContinuousOn w (Icc t L) := by
    exact continuousOn_const.div (continuous_id.pow _).continuousOn
      (fun l hl => pow_ne_zero _ (ht.trans_le hl.1).ne')
  have hω (l : ℝ) (hl : 0 < l) : 0 ≤ w l := by unfold w movingHeatTimeDensity; positivity
  have hFi : IntegrableOn F J := (hw.mul hc.1).integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  have hBi : IntegrableOn B J :=
    (hw.mul (continuous_id.pow 2 |>.continuousOn.mul hc.2.1)).integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  have hZi : IntegrableOn Z J :=
    ((hw.mul continuousOn_id).smul ((lineComplement e).continuous.comp_continuousOn hc.2.2)).integrableOn_compact
      isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  have hae := ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioc
  have hF₀ : 0 ≤ᵐ[volume.restrict J] F :=
    hae.mono fun l hl => mul_nonneg (hω l (ht.trans hl.1)) (hα₀ l (ht.trans hl.1))
  have hB₀ : 0 ≤ᵐ[volume.restrict J] B :=
    hae.mono fun l hl => mul_nonneg (hω l (ht.trans hl.1)) (mul_nonneg (sq_nonneg _) (hN₀ l (ht.trans hl.1)))
  have hPt : ∀ᵐ l ∂volume.restrict J, ‖Z l‖^2 ≤ F l*B l := by
    filter_upwards [hae] with l hl
    have hL₀ := ht.trans hl.1
    have hWL := weak_projected_normal_score hn pair hL₀ hx hWi hW₀ he
    change ‖(w l*l) • _‖^2 ≤ (w l*α l)*(w l*(l^2*N l))
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    refine (mul_le_mul_of_nonneg_left hWL (sq_nonneg (w l*l))).trans_eq ?_
    change (w l*l)^2*(α l * N l) = _
    ring
  have hV := actual_central_early_linear hn p pair hs hε hb hM u q hq hq₀ hu
    ht hC htU hCut htSmall hSmall hx hv
  have hLvl := (hV t ⟨ht,htL.trans hL⟩).1
  have hT := actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx
  have hv₀ : 0 < v t := hT.1
  have hf := actual_moving_scale_hasDerivAt hn p pair hs hε hb hM u q hq hu ht
    (by linarith only [ht,htU]) hx
  change HasDerivAt v _ t at hf
  have hLog := (hT.2.2 hLvl).1
  change (1/4 : ℝ) ≤ t*deriv (fun l => Real.log (v l)) t at hLog
  rw [(hf.log hv₀.ne').deriv,← hf.deriv] at hLog
  have hβ : 0 ≤ β := by
    have h := (le_div_iff₀ hv₀).mp (show (1/4 : ℝ) ≤ (t*deriv v t)/v t by
      convert hLog using 1
      ring)
    dsimp only [β]
    linarith only [h]
  have hbnd := actual_central_early_score_budget hn p pair hs hε hb hM u q hq hq₀ hu
    ht hC htL hL htU hCut htSmall hSmall hx hv
  change (∫⁻ l in J, ENNReal.ofReal (96*t^96*(l^2*Ñ l/l^97))) ≤
    ENNReal.ofReal (t*deriv v t-(1/4)*v t) at hbnd
  rw [show t*deriv v t-(1/4)*v t = β by dsimp only [β]; ring] at hbnd
  have hBB : (∫ l in J, B l) ≤ β := by
    apply (ENNReal.ofReal_le_ofReal_iff hβ).mp
    rw [ofReal_integral_eq_lintegral_ofReal hBi hB₀]
    refine le_trans ?_ hbnd
    apply lintegral_mono_ae
    filter_upwards [hae] with l hl
    apply ENNReal.ofReal_le_ofReal
    change w l*(l^2*N l) ≤ 96*t^96*(l^2*Ñ l/l^97)
    rw [show 96*t^96*(l^2*Ñ l/l^97)=w l*(l^2*Ñ l) by unfold w movingHeatTimeDensity; ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hN_le l (ht.trans hl.1)) (sq_nonneg _))
      (hω l (ht.trans hl.1))
  have hFF := integral_nonneg_of_ae hF₀
  exact ⟨hFF,hβ,(integral_norm_sq_le_score_product hZi hFi hBi hF₀ hB₀ hPt).trans
    (mul_le_mul_of_nonneg_left hBB hFF)⟩

end YauGap.Moving
