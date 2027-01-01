module
public import Gap.Moving.ActualW3
public import Gap.Moving.W4FromCentralGradient
public import Gap.Moving.ActualLogScale
public import Gap.Moving.ActualScalePrimitive
public import Gap.Angular.SingleWeightTimeChoice

@[expose] public noncomputable section
open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace ENNReal

namespace YauGap.Moving
open YauGap.Heat YauGap.Comparison YauGap.Geometry YauGap.Selection YauGap.Endpoint

/-- The original central gradients and both original angles, in log time. -/
def singleWeightW3 {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (W : Amb n → ℝ) (σ : Measure (Amb n))
    (v : ℝ → Amb n → ℝ) (s c C T : ℝ) : ℝ≥0∞ :=
  let Ω t := centralBand c C s v t
  let Q w x := (movingPrimitiveEnergy A v (Real.exp w) x+
    ⟪A x (gradS (v (Real.exp w)) x),gradS (v (Real.exp w)) x⟫_ℝ)/s
  let I p := RoundNormal.angularI n hn ρ A (p.2*Real.exp p.1)
    (((Ω (Real.exp p.1)).indicator W) ∘ radial n) (W ∘ radial n)
  let J p := RoundNormal.angularIHat n hn ρ A (p.2*Real.exp p.1)
    (((Ω (Real.exp p.1)).indicator W) ∘ radial n) (W ∘ radial n)
  (∫⁻ w in Iic (Real.log T),∫⁻ x,ENNReal.ofReal (Q w x) ∂σ.restrict (Ω (Real.exp w)))+
    Comparison.average T (fun p => ENNReal.ofReal (I p))+
    Comparison.average T (fun p => ENNReal.ofReal (J p))

set_option maxHeartbeats 3200000 in
/-- The simultaneous small-time quantitative conclusions of Proposition 7.1
for the original nontrivial obstacle. The cutoff time is chosen before
the dimension and before the weak input. -/
theorem single_weight_actual_bounds {ε b M c C : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 < b) (hM : 0 ≤ M) (hc : 0 < c) (hcc : c ≤ C) :
    ∃ T₀ L₃ L₄ : ℝ, 0 < T₀ ∧ 0 < L₃ ∧ 0 < L₄ ∧
      ∀ {n : ℕ} (hn₂ : 2 ≤ n) {ρ : Amb n → ℝ} {A : Amb n → End n}
        (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A) {s T : ℝ} (hs : 0 < s)
        (hT : T ∈ Ioc 0 T₀) (u q y : RoundDomain n)
        (hq : ∀ᵐ x ∂weighted ρ, |weightedH2Value p q x| ≤ M)
        (hq₀ : weightedH2Value p q ≠ 0)
        (hu : ∀ᵐ x ∂weighted ρ, max
          (obstacleY p pair ε u x-weightedH2Value p (intrinsicHeatAverageGraph (by omega : 0<n) p pair (ε^2) q) x)
          (obstacleZ p pair s ε u x-obstacleZ p pair s ε q x) = 0)
        {K : ℝ} (hqK : ‖weightedH2Value p q‖^2 ≤ K)
        (hE : (∫ x,⟪A x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ ∂weighted ρ) ≤ 9*K)
        (hEq : weightedH2Value p q = weightedH2X p pair.1.continuous s y)
        (hXq : ∀ᵐ x ∂weighted ρ, |weightedH2X p pair.1.continuous s q x| ≤ M)
        (hK : ⟪weightedH2Value p y,weightedH2L p A pair.2.1.continuous y⟫_ℝ +
          ⟪weightedH2Value p q,weightedH2L p A pair.2.1.continuous q⟫_ℝ ≤ K)
        (hy : s*‖roundH2Gradient y‖^2 ≤ K),
      let hn : 0 < n := by omega
      let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
      let σ := obstacleMeasure (weighted ρ) b (weightedH2Value p u)
      (∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
        (0 < v t x ∧ -48 ≤ t*deriv (fun l => Real.log (v l x)) t ∧
          t*deriv (fun l => Real.log (v l x)) t ≤ 96 ∧
          ‖gradS (Real.log ∘ v t) x‖ ≤ 68/Real.sqrt t ∧ |lapS (Real.log ∘ v t) x| ≤ 9360/t) ∧
        (v t x ≤ scaleCeiling s t/(2^52:ℝ) →
          (1/4:ℝ) ≤ t*deriv (fun l => Real.log (v l x)) t ∧
          v t x/96 ≤ scalePrimitive v t x ∧ scalePrimitive v t x ≤ 4*v t x)) ∧
      (∃ W : Amb n → ℝ, Charge W ∧ W =ᵐ[weighted ρ] obstacleWeight b (weightedH2Value p u) ∧
        raw (ρ*W) = σ ∧
        singleWeightW3 (ρ := ρ) (A := A) hn W σ v s c C T ≤ ENNReal.ofReal (L₃*s*K)) ∧
      ∃ a : ℝ × Amb n → ℝ, Measurable a ∧
        (∀ α x, 0 < a (α,x) →
          α ∈ Icc (1:ℝ) 2 ∧ ‖x‖ = Real.sqrt n ∧ a (α,x) ∈ Ioc 0 T ∧ v (a (α,x)) x = α*s) ∧
        (∀ α ∈ Icc (1:ℝ) 2, ∀ x, ‖x‖ = Real.sqrt n →
          ∀ t ∈ Ioc 0 T, v t x = α*s → a (α,x) = t) ∧
        (∫⁻ α in Icc (1:ℝ) 2,∫⁻ x,centralCrossingCost A v a (α,x) ∂σ) ≤ ENNReal.ofReal (L₄*K) := by
  obtain ⟨L₃,hL₃,hW3⟩ := actual_W3 hε hε₁ hb hM hc hcc
  obtain ⟨L₄,hL₄,hW4⟩ := actual_W3 hε hε₁ hb hM (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)≤2)
  obtain ⟨T₃,hT₃,hTime₃⟩ := exists_single_weight_short_time hε (hc.trans_le hcc)
  obtain ⟨T₄,hT₄,hTime₄⟩ := exists_single_weight_short_time hε (by norm_num : (0:ℝ)<2)
  refine ⟨min T₃ T₄,L₃,L₄,lt_min hT₃ hT₄,hL₃,hL₄,?_⟩
  intro n hn₂ ρ A p pair s T hs hT u q y hq hq₀ hu K hqK hE yh hXq hK hy
  let hn : 0 < n := by omega
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ := obstacleMeasure (weighted ρ) b (weightedH2Value p u)
  obtain ⟨ht₁,htU,htCut,htsmall,htshort,htSmall,htN,htLog⟩ :=
    hTime₃ T hT.1 (hT.2.trans (min_le_left _ _))
  obtain ⟨hr₁,hrU,hrCut,hrsmall,hrshort,hrSmall,hrN,hrLog⟩ :=
    hTime₄ T hT.1 (hT.2.trans (min_le_right _ _))
  have hC := hc.trans_le hcc
  have hsmall₃ : (768*C)*Real.exp 1920000*(2^52:ℝ)*T^48 ≤ 1 := by
    refine le_trans ?_ htsmall
    have h : (768*C) ≤ 1536*C := by linarith only [hC]
    gcongr
  have hsmall₄ : (768*2)*Real.exp 1920000*(2^52:ℝ)*T^48 ≤ 1 := by
    refine le_trans ?_ hrsmall
    gcongr <;> norm_num
  have hLog₃ : Real.log (768*C) ≤ 3*(-Real.log T) :=
    (Real.log_le_log (by positivity) (by linarith only [hC])).trans htLog
  have hLog₄ : Real.log (768*2) ≤ 3*(-Real.log T) :=
    (Real.log_le_log (by norm_num) (by norm_num)).trans hrLog
  let B₃ : Band hn pair s ε b M (c/768) (768*C) T :=
    ⟨p,hs,hε,hb.le,hM,u,q,hq,hq₀,hu,by positivity,by linarith only [hC,hcc],hT.1,htU,hsmall₃⟩
  let B₄ : Band hn pair s ε b M (1/768) (768*2) T :=
    ⟨p,hs,hε,hb.le,hM,u,q,hq,hq₀,hu,by norm_num,by norm_num,hT.1,hrU,hsmall₄⟩
  have hW3₀ := hW3 hn₂ B₃ ht₁ htCut htsmall htshort htSmall htN hLog₃ hqK hE y yh hXq hK hy
  have hW4₀ := hW4 hn₂ B₄ hr₁ hrCut hrsmall hrshort hrSmall hrN hLog₄ hqK hE y yh hXq hK hy
  refine ⟨?_,hW3₀,?_⟩
  · intro t ht x hx
    have hU : 2*t ≤ ε^2/32 := by linarith only [ht.2,htU]
    have hLog := actual_moving_log_scale hn p pair hs hε hb.le hM u q hq hq₀ hu ht.1 hU hx
    refine ⟨⟨hLog.1,hLog.2.1.1,hLog.2.1.2,hLog.2.2.1,hLog.2.2.2⟩,?_⟩
    intro hActive
    have hSpeed := (actual_temporal_moving_scale hn p pair hs hε hb.le hM u q hq hq₀ hu ht.1 hU hx).2.2 hActive
    exact ⟨hSpeed.1,(actual_scale_primitive_active hn p pair hs hε hb.le hM u q hq hq₀ hu ht.1 hU hx hActive).2.2⟩
  · obtain ⟨W,_,_,_,hB⟩ := hW4₀
    let G := ∫⁻ w in Iic (Real.log T),∫⁻ x,ENNReal.ofReal ((movingPrimitiveEnergy A B₄.scale (Real.exp w) x+
        ⟪A x (gradS (B₄.scale (Real.exp w)) x),gradS (B₄.scale (Real.exp w)) x⟫_ℝ)/s)
        ∂B₄.law.restrict (centralBand 1 2 s B₄.scale (Real.exp w))
    have hG : G ≤ ENNReal.ofReal (L₄*s*K) := le_trans (le_self_add.trans le_self_add) hB
    exact actual_W4_from_gradient B₄ ((sq_nonneg ‖weightedH2Value p q‖).trans hqK) hL₄.le hG

end YauGap.Moving
