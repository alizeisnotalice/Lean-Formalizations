module

public import Gap.Moving.ActualAuxiliaryTimeBudget
public import Gap.Moving.MovingHeatJets
public import Gap.Moving.MovingScoreCS

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff Topology

namespace YauGap.Moving

open YauGap.Heat

/-- Spatial gradient continuity for the actual evolving positive
auxiliary heat in every compact positive-time interval. -/
theorem auxiliary_heat_gradient_time_continuous {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {θ C M : ℝ} (hθ : 0 < θ) (hM : 0 ≤ M)
    {f : Lp ℝ 2 (weighted ρ)} (hf : 0 ≤ f) (hfM : ∀ᵐ y ∂weighted ρ, f y ≤ M)
    {t L : ℝ} (ht : 0 < t) (hL : 0 < θ-2*L) (x : Amb n) :
    let τ := weighted ρ
    let G := intrinsicAuxiliaryGraph hn p pair hθ f
    let R := fun l => auxiliaryQuartic C l p (G l)
    let H := fun l => stressHeatApply τ (R l) l
    ContinuousOn (fun l => gradS (H l) x) (Icc t L) := by
  let τ := weighted ρ
  let G := intrinsicAuxiliaryGraph hn p pair hθ f
  let R := fun l => auxiliaryQuartic C l p (G l)
  let F := auxiliaryQuarticLp hn p pair hθ hf hfM C
  let H := fun l => stressHeatApply τ (R l) l
  let J := Icc t L
  have hF : ContinuousOn F J := by
    intro l hl
    obtain ⟨a,ha,_⟩ := auxiliaryQuarticLp_hasDerivAt hn p pair hθ hM hf hfM C
      (ht.trans_le hl.1) (by linarith only [hL,hl.2])
    exact ha.continuousAt.continuousWithinAt
  have hRF (l : ℝ) : stressHeatApply τ (F l : Amb n → ℝ) l = H l := by
    funext y
    exact integral_congr_ae ((auxiliaryQuarticLp_ae hn p pair hθ hf hfM C l).mono fun z hz =>
      congrArg (kernel n l y z * ·) hz)
  have hJets := (moving_heat_spatial_jets hn pair ht hF).2.1
  let K := fun r : Amb n × ℝ => fderiv ℝ (H r.2) r.1
  have hJ : ContinuousOn K (univ ×ˢ J) := by
    change ContinuousOn (fun r : Amb n × ℝ => fderiv ℝ (stressHeatApply τ (F r.2 : Amb n → ℝ) r.2) r.1)
      (univ ×ˢ J) at hJets
    simpa only [K,hRF] using hJets
  let j := fun l : ℝ => (x,l)
  have hj : Continuous j := continuous_const.prodMk continuous_id
  have hm : MapsTo j J (univ ×ˢ J) := fun l hl => ⟨mem_univ x,hl⟩
  let D := (proj x).comp ((toDual ℝ (Amb n)).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  change ContinuousOn (D ∘ (K ∘ j)) J
  exact D.continuous.comp_continuousOn (hJ.comp hj.continuousOn hm)

set_option maxHeartbeats 800000 in
/-- The auxiliary contribution to the early gradient, squared. The
leading factor is the original moving level and the only source still
to integrate is the positive auxiliary heat density. -/
theorem actual_early_auxiliary_gradient_budget {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {t L C₀ : ℝ} (ht : 0 < t) (hC : 0 < C₀) (htL : t ≤ L) (hL : L ≤ 2*cutoffTime t)
    (htU : 2*t ≤ ε^2/32) (hCut : 4*cutoffTime t ≤ ε^2/32)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let τ := weighted ρ
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let C := auxiliaryCorrectionCoeff ε
    let G := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q|
    let H := fun l => stressHeatApply τ (auxiliaryQuartic C l p (G l)) l
    v t x ≤ C₀*s →
      ‖∫ l in Ioc t L, ((t/l)^96) • gradS (H l) x‖^2 ≤
        10*v t x*(∫ l in Ioc t L, ((t/l)^96)*H l x/l) := by
  let τ := weighted ρ
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let C := auxiliaryCorrectionCoeff ε
  let θ := ε^2
  let hθ : 0 < θ := pow_pos hε 2
  let f := |weightedH2Value p q|
  let G := intrinsicAuxiliaryGraph hn p pair hθ f
  let R := fun l => auxiliaryQuartic C l p (G l)
  let H := fun l => stressHeatApply τ (R l) l
  let P := fun l => H l x
  let Q := fun l => l*P l
  let k := fun l => (t/l)^96
  let F := fun l => 4*(k l*deriv Q l)
  let B := fun l => (k l)*(P l/l)
  let Z := fun l => k l • gradS (H l) x
  let J := Ioc t L
  change v t x ≤ C₀*s → ‖∫ l in J, Z l‖^2 ≤ 10*v t x*(∫ l in J, k l*P l/l)
  intro hv
  have hC₀ : 0 ≤ C := by unfold C auxiliaryCorrectionCoeff; positivity
  have hLU : 2*L ≤ ε^2/32 := by linarith only [hCut,hL]
  have hLθ : 0 < θ-2*L := by dsimp only [θ]; linarith only [hLU,pow_pos hε 2]
  have hf : 0 ≤ f := abs_nonneg _
  have hfM : ∀ᵐ y ∂τ, f y ≤ M := by
    filter_upwards [Lp.coeFn_abs (weightedH2Value p q),hq] with y hf₁ hf₂
    exact hf₁.trans_le hf₂
  have hK₀ : ContinuousOn (fun l : ℝ => t/l) (Icc t L) := continuousOn_const.div continuousOn_id
    (fun l hl => (ht.trans_le hl.1).ne')
  have hK : ContinuousOn k (Icc t L) := hK₀.pow 96
  have hZc := hK.smul (auxiliary_heat_gradient_time_continuous hn p pair (C := C) hθ hM hf hfM ht hLθ x)
  have hZi : IntegrableOn Z J := (hZc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hD l (hl : l ∈ Icc t L) :=
    auxiliary_only_heat_score hn p pair hθ hC₀ hM hf hfM (ht.trans_le hl.1)
      (by dsimp only [θ]; linarith only [hl.2,hLU,ht,htL]) hx
  have hPc : ContinuousOn P (Icc t L) := fun l hl => (hD l hl).1.continuousAt.continuousWithinAt
  have hBc : ContinuousOn B (Icc t L) := hK.mul (hPc.div continuousOn_id (fun l hl => (ht.trans_le hl.1).ne'))
  have hBi : IntegrableOn B J := (hBc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hM₀ := actual_auxiliary_time_budget hn p pair hs hε hb hM u q hq hq₀ hu
    ht hC htL hL htU hCut htSmall hSmall hx hv
  have hFi : IntegrableOn F J :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htL).mp (hM₀.1.const_mul 4)
  have hFbound : (∫ l in J, F l) ≤ 10*v t x := by
    rw [← intervalIntegral.integral_of_le htL,intervalIntegral.integral_const_mul]
    linarith only [hM₀.2.2]
  have hae := ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioc
  have hp (l : ℝ) (hl : l ∈ J) : 0 < l := ht.trans hl.1
  have hj {l : ℝ} (hl : l ∈ J) : l ∈ Icc t L := Ioc_subset_Icc_self hl
  have hk (l : ℝ) (hl : l ∈ J) : 0 ≤ k l := pow_nonneg (div_nonneg ht.le (hp l hl).le) _
  have hFp : 0 ≤ᵐ[volume.restrict J] F := hae.mono fun l hl =>
    mul_nonneg (by norm_num) (mul_nonneg (hk l hl) (hM₀.2.1 l (hj hl)))
  have hBp : 0 ≤ᵐ[volume.restrict J] B := hae.mono fun l hl =>
    mul_nonneg (hk l hl) (div_nonneg (hD l (hj hl)).2.1 (hp l hl).le)
  have hPt : ∀ᵐ l ∂volume.restrict J, ‖Z l‖^2 ≤ F l*B l := by
    filter_upwards [hae] with l hl
    have h₁ := auxiliary_heat_gradient_derivative hn p pair hθ hC₀ hM hf hfM (hp l hl)
      (by dsimp only [θ]; linarith only [hl.2,hLU,ht,htL]) hx
    change ‖gradS (H l) x‖^2 ≤ 4*P l*deriv P l at h₁
    have hPP : 0 ≤ P l := (hD l (hj hl)).2.1
    have hDer := (((hasDerivAt_id l).mul (hD l (hj hl)).1.differentiableAt.hasDerivAt)).deriv
    change deriv Q l = 1*P l+l*deriv P l at hDer
    have hPder : deriv P l ≤ deriv Q l/l := by
      apply (le_div_iff₀ (hp l hl)).mpr
      rw [hDer]
      linarith only [hPP]
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hPder (mul_nonneg (by norm_num) hPP))
    change ‖k l • gradS (H l) x‖^2 ≤ (4*(k l*deriv Q l))*(k l*(P l/l))
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    exact (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans_eq (by ring)
  have hOut := (integral_norm_sq_le_score_product hZi hFi hBi hFp hBp hPt).trans
    (mul_le_mul_of_nonneg_right hFbound (integral_nonneg_of_ae hBp))
  have hBint : (∫ l in J, B l) = ∫ l in J, k l*P l/l := by
    apply integral_congr_ae
    exact ae_of_all _ fun l => by change k l*(P l/l) = k l*P l/l; ring
  rwa [hBint] at hOut

end YauGap.Moving
