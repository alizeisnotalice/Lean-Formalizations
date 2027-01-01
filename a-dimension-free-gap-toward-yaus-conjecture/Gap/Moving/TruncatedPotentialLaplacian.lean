module

public import Gap.Moving.AuxiliaryOnlyScore
public import Gap.Moving.ActualCentralLinear
public import Gap.Moving.ActualMovingJets

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff Topology

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Recovery

/-- The short-time portion of the physical potential has the required
local Laplacian bound with an explicit heat convolution at the lower endpoint. -/
theorem actual_truncated_early_potential_laplacian {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (htU : 2*t ≤ ε^2/32)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let H := actualMovingDensity hn p pair hε b u q
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    v t x ≤ scaleCeiling s t/(2^52 : ℝ) →
      -(∫ l in a..t, lapS (H l) x) ≤ H a x+(3/2)*v t x/t := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let C := auxiliaryCorrectionCoeff ε
  let U := ε^2/32
  let θ := ε^2
  have hθ : 0 < θ := pow_pos hε 2
  let H := actualMovingDensity hn p pair hε b u q
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let f := |weightedH2Value p q|
  let G := intrinsicAuxiliaryGraph hn p pair hθ f
  let R := fun l => auxiliaryQuartic C l p (G l)
  let HR := fun l => stressHeatApply τ (R l) l x
  let P := fun l => lapS (H l) x
  change v t x ≤ scaleCeiling s t/(2^52 : ℝ) → -(∫ l in a..t, P l) ≤ H a x+(3/2)*v t x/t
  intro hv
  have ht := ha.trans_le hat
  have htU' : t ≤ U := by dsimp only [U]; linarith only [ht,htU]
  have hC : 0 ≤ C := by unfold C auxiliaryCorrectionCoeff; positivity
  have hfM : ∀ᵐ y ∂τ, f y ≤ M := by
    filter_upwards [Lp.coeFn_abs (weightedH2Value p q),hq] with y hq₁ hq₂
    exact hq₁.trans_le hq₂
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with y hy hz
    exact hy.trans ((le_abs_self _).trans hz)
  have hWi := obstacleWeight_integrable p pair u b M huM
  have hI (l : ℝ) (hl : l ∈ Icc a t) : 0 < l ∧ l ≤ U :=
    ⟨ha.trans_le hl.1,hl.2.trans htU'⟩
  have hL (l : ℝ) (hl : l ∈ Icc a t) :
      let Rt := auxiliaryQuartic_dot C l p pair (G l)
      HasDerivAt (fun l => H l x) (stressHeatApply τ Rt l x+P l) l ∧
      DifferentiableAt ℝ HR l ∧ 0 ≤ HR l ∧ stressHeatApply τ Rt l x ≤ 2*deriv HR l := by
    have hh := (actual_moving_density_evolution hn p pair hs.le hε hb hM u q hq hu
      (hI l hl).1 (hI l hl).2 hx).1
    have hhR := auxiliary_only_heat_score hn p pair hθ hC hM (abs_nonneg (weightedH2Value p q)) hfM
      (hI l hl).1 (hI l hl).2 hx
    let Rt := auxiliaryQuartic_dot C l p pair (G l)
    change HasDerivAt (fun l => H l x) (stressHeatApply τ Rt l x+P l) l ∧
      DifferentiableAt ℝ HR l ∧ 0 ≤ HR l ∧ stressHeatApply τ Rt l x ≤ 2*deriv HR l
    change HasDerivAt HR _ l ∧ 0 ≤ HR l ∧ _ at hhR
    have hn₀ : 0 ≤ ∫ y, normalHeatScore A l x y*R l y ∂τ := by
      apply integral_nonneg_of_ae
      filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1] with y hy hA
      exact mul_nonneg (div_nonneg (complement_pos hn hy hA _) (kernel_positive hn (hI l hl).1 hx hy).le)
        (mul_nonneg (mul_nonneg hC (pow_nonneg (hI l hl).1.le _)) (obstacleWeight_nonneg _ _ _))
    have hR₀ := div_nonneg hhR.2.1 (hI l hl).1.le
    have hIneq := hhR.2.2.1
    change (∫ y, normalHeatScore A l x y*R l y ∂τ)+(1/2)*stressHeatApply τ Rt l x+
      (3/2)*HR l/l ≤ deriv HR l at hIneq
    rw [show (3/2)*HR l/l=(3/2)*(HR l/l) by ring] at hIneq
    exact ⟨hh,hhR.1.differentiableAt,hhR.2.1,by linarith only [hIneq,hR₀,hn₀]⟩
  have hJets := (actual_moving_heat_jets hn p pair (b := b) hs.le hε hM u q hq hu ha).2.2
  have hP : ContinuousOn P (Icc a t) := by
    let j : ℝ → Amb n × ℝ := fun l => (x,l)
    have hj : Continuous j := continuous_const.prodMk continuous_id
    have h := hJets.comp hj.continuousOn (fun l (hl : l ∈ Icc a t) => ⟨mem_univ _,hl.1,(hI l hl).2⟩)
    exact (roundLapPost x).continuous.comp_continuousOn h
  let P₀ := IccExtend hat (fun l : Icc a t => P l)
  have hP₀ : Continuous P₀ := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hP)
  have hPP (l : ℝ) (hl : l ∈ Icc a t) : P₀ l = P l := IccExtend_of_mem _ _ hl
  let Ψ := fun l => H l x-2*HR l-∫ r in a..l, P₀ r
  have hΨ (l : ℝ) (hl : l ∈ Icc a t) : HasDerivAt Ψ
      (stressHeatApply τ (auxiliaryQuartic_dot C l p pair (G l)) l x-2*deriv HR l) l := by
    have h := hL l hl
    have hg := ((h.1.sub (h.2.1.hasDerivAt.const_mul 2)).sub
      (hP₀.integral_hasStrictDerivAt a l).hasDerivAt)
    rw [hPP l hl] at hg
    convert hg using 1 <;> ring
  have hAnti : AntitoneOn Ψ (Icc a t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun l hl => (hΨ l hl).continuousAt.continuousWithinAt)
      (fun l hl => (hΨ l (interior_subset hl)).differentiableAt.differentiableWithinAt)
    intro l hl
    have hl' := interior_subset hl
    rw [(hΨ l hl').deriv]
    exact sub_nonpos.mpr (hL l hl').2.2.2
  have hΨat := hAnti (left_mem_Icc.mpr hat) (right_mem_Icc.mpr hat) hat
  change H t x-2*HR t-(∫ r in a..t, P₀ r) ≤ H a x-2*HR a-(∫ r in a..a, P₀ r) at hΨat
  rw [intervalIntegral.integral_same,sub_zero,intervalIntegral.integral_congr
    (fun l hl => hPP l (uIcc_of_le hat ▸ hl))] at hΨat
  have hHR : HR t ≤ H t x := by
    let W := obstacleWeight b (weightedH2Value p u)
    have hGM := intrinsicAuxiliaryGraph_le_const hn p pair hθ t M hfM
    have hRi : Integrable (R t) τ := (obstacleWeight_integrable p pair (G t) 0 M hGM).const_mul (C*t^4)
    apply stressHeatApply_mono hn ht hx pair.2.2.1.2.1 hRi (hWi.add hRi)
    exact ae_of_all _ fun y => le_add_of_nonneg_left (obstacleWeight_nonneg _ _ _)
  have hRaw : t*H t x ≤ (3/2)*v t x := by
    exact (actual_raw_scale_small_ceiling_with_budget hn p pair hs hε hb hM u q hq hq₀ hu ht htU' hx hv).2
  have hHt : H t x ≤ (3/2)*v t x/t :=
    (le_div_iff₀ ht).mpr (by rwa [mul_comm (H t x) t])
  linarith only [hΨat,hHR,hHt,(hL a (left_mem_Icc.mpr hat)).2.2.1]

end YauGap.Moving
