module

public import Gap.Moving.TimeErrorPointwise
public import Gap.Moving.ActualBandHeatMoments
public import Gap.Moving.ActualAuxiliaryBandMoment
public import Gap.Moving.EndpointSourceMajorant

@[expose] public noncomputable section

open MeasureTheory Filter Set TensorProduct InnerProductSpace Function
open scoped ENNReal TensorProduct InnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Selection

/-- Integrate the time-identity error against the finite sampling law of the
normal at a point of the physical sphere. -/
def averageTimeIdentityError {n : ℕ} {ι : Type*} [Fintype ι] (τ : Measure (Amb n))
    (A : Amb n → End n) (W : Amb n → ℝ) (v : ℝ → Amb n → ℝ)
    (r : {x : Amb n // ‖x‖ = Real.sqrt n} → ι → ℝ)
    (ν : {x : Amb n // ‖x‖ = Real.sqrt n} → ι → Amb n)
    (t L : ℝ) (x : Amb n) : ℝ≥0∞ :=
  if hx : ‖x‖ = Real.sqrt n then
    ∑ i, ENNReal.ofReal (r ⟨x,hx⟩ i)*ENNReal.ofReal
      (‖movingBivectorError n τ A W v t L x (sphereBivector n x (ν ⟨x,hx⟩ i))‖^2)
  else 0

set_option maxHeartbeats 1650000 in
/-- The spatial estimate for the time-identity error. The tail and the
auxiliary scale are integrated, and the tangential part has exactly the
positive endpoint source required for logarithmic-time integration. -/
theorem actual_time_error_band {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hqK : ‖weightedH2Value p q‖^2 ≤ K) (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    (hE : (∫ x, ⟪A x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ ∂weighted ρ) ≤ 9*K)
    {c₀ C₀ t : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t) (ht₁ : t ≤ 1)
    (htU : 2*t ≤ ε^2/32) (hCut : 4*cutoffTime t ≤ ε^2/32)
    (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    {ι : Type*} [Fintype ι]
    (r : {x : Amb n // ‖x‖ = Real.sqrt n} → ι → ℝ)
    (ν : {x : Amb n // ‖x‖ = Real.sqrt n} → ι → Amb n)
    (hr : ∀ x, (∀ i, 0 ≤ r x i) ∧ ∑ i, r x i = 1)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val, ν x i⟫_ℝ = 0) :
    let τ := weighted ρ
    let U := ε^2/32
    let W := obstacleWeight b (weightedH2Value p u)
    let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := (obstacleMeasure τ b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    let E := τ.withDensity fun y => ENNReal.ofReal (obstacleRelativeEnergy b p A u y)
    let C := auxiliaryCorrectionCoeff ε
    let D := (24*C₀*Real.exp 1935000)*(M^2*K)*s
    let C₇ := ENNReal.ofReal (3*(C₀*s)*96^2*48*(D*(1+C*U^4)/96))
    let C₃ := ENNReal.ofReal (3*(C₀*s)*96^2*10*(D*C/92))
    (∫⁻ x, averageTimeIdentityError τ A W v r ν t (cutoffTime t) x ∂σ) ≤
      C₇*ENNReal.ofReal (t^7)+C₃*ENNReal.ofReal (t^3)+
      ENNReal.ofReal (3*(C₀*s))*(∫⁻ x, (∫⁻ l in Ioi t, ENNReal.ofReal (movingHeatTimeDensity t l*l)*
        (∫⁻ y, positiveKernel n (l,x,y) ∂E)) ∂σ) := by
  let τ := weighted ρ
  let U := ε^2/32
  let W := obstacleWeight b (weightedH2Value p u)
  let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
  let B₀ := centralBand c₀ C₀ s v t
  let σ₀ := obstacleMeasure τ b (weightedH2Value p u)
  let σ := σ₀.restrict B₀
  let E := obstacleRelativeEnergy b p A u
  let E₀ := τ.withDensity fun y => ENNReal.ofReal (E y)
  let C := auxiliaryCorrectionCoeff ε
  let D := (24*C₀*Real.exp 1935000)*(M^2*K)*s
  let L := cutoffTime t
  let H := actualMovingDensity hn p pair hε b u q
  let G := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q|
  let R := fun l => auxiliaryQuartic C l p (G l)
  let F := fun x => ENNReal.ofReal (∫ l in Ioc L U, timeKernel t l/l*H l x)
  let N := fun x => ENNReal.ofReal (∫ l in Ioc t L, (t/l)^96*stressHeatApply τ (R l) l x/l)
  let P := fun x => ∫⁻ l in Ioi t, ENNReal.ofReal (movingHeatTimeDensity t l*l)*
    (∫⁻ y, positiveKernel n (l,x,y) ∂E₀)
  let D₀ := 3*(C₀*s)
  let T₇ : ℝ := 96^2*48
  let T₃ : ℝ := 96^2*10
  let f₇ := fun x => ENNReal.ofReal (D₀*T₇)*F x
  let f₃ := fun x => ENNReal.ofReal (D₀*T₃)*N x
  let fₑ := fun x => ENNReal.ofReal D₀*P x
  have hC₀ := hc.trans_le hcc
  have hK := (sq_nonneg ‖weightedH2Value p q‖).trans hqK
  have hCpos : 0 ≤ C := by unfold C auxiliaryCorrectionCoeff; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  have hT₇ : 0 ≤ T₇ := by norm_num [T₇]
  have hT₃ : 0 ≤ T₃ := by norm_num [T₃]
  have htL := cutoffTime_ge ht ht₁
  have hLU : L ≤ U := by dsimp only [U,L]; linarith only [ht,htL,hCut]
  have hLL : L ≤ 2*cutoffTime t := by dsimp only [L]; linarith only [ht,htL]
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with y h₁ h₂
    exact h₁.trans ((le_abs_self _).trans h₂)
  have hEi := obstacleRelativeEnergy_integrable p pair u b M huM
  have hE₀ := obstacleRelativeEnergy_nonneg p pair u b
  have hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n := ae_restrict_of_ae (obstacleMeasure_support p pair u b)
  obtain ⟨x₀,hx₀⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
  rw [Metric.mem_sphere,dist_zero_right] at hx₀
  have hv : Measurable (v t) := (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht
    (by linarith only [htU,ht]) hx₀).2.2.1.continuous.measurable
  have hB₀ : MeasurableSet B₀ := (measurableSet_le measurable_const hv).inter (measurableSet_le hv measurable_const)
  have hPoint : ∀ᵐ x ∂σ, averageTimeIdentityError τ A W v r ν t L x ≤ f₇ x+f₃ x+fₑ x := by
    filter_upwards [hσ,ae_restrict_mem (μ := σ₀) (s := B₀) hB₀] with x hx hxB
    have hV : v t x ≤ C₀*s := hxB.2
    have hdom (i : ι) : ENNReal.ofReal
        (‖movingBivectorError n τ A W v t L x (sphereBivector n x (ν ⟨x,hx⟩ i))‖^2) ≤
          f₇ x+f₃ x+fₑ x := by
      have hnv := hν ⟨x,hx⟩ i
      have hLine := norm_sphereBivector hn hx hnv.1 hnv.2
      have hEstimate := actual_time_error_pointwise hn p pair hs hε hb hM u q hq hq₀ hu
        ht hC₀ htL hLL htU hCut htSmall hSmall hx hLine hV
      have hT := endpoint_source_majorant hn pair hEi hE₀ ht (L := L) hx
      let F₀ := ∫ l in Ioc L U, timeKernel t l/l*H l x
      let N₀ := ∫ l in Ioc t L, (t/l)^96*stressHeatApply τ (R l) l x/l
      let B := ∫ l in Ioc t L, movingHeatTimeDensity t l*l*stressHeatApply τ E l x
      have hUpper : ENNReal.ofReal (D₀*(T₇*F₀+B+T₃*N₀)) ≤ f₇ x+f₃ x+fₑ x := by
        have hterm₁ : ENNReal.ofReal (T₇*F₀+B) ≤ ENNReal.ofReal (T₇*F₀)+ENNReal.ofReal B :=
          ENNReal.ofReal_add_le
        have hterm₂ : ENNReal.ofReal (T₇*F₀+B+T₃*N₀) ≤
            ENNReal.ofReal (T₇*F₀+B)+ENNReal.ofReal (T₃*N₀) := ENNReal.ofReal_add_le
        have hBound : ENNReal.ofReal (T₇*F₀+B+T₃*N₀) ≤
            ENNReal.ofReal T₇*F x+ENNReal.ofReal T₃*N x+P x := by
          refine hterm₂.trans ((add_le_add_left hterm₁ _).trans ?_)
          rw [ENNReal.ofReal_mul hT₇,ENNReal.ofReal_mul hT₃,
            add_right_comm (ENNReal.ofReal T₇*F x)]
          exact add_le_add_right hT _
        change _ ≤ ENNReal.ofReal (D₀*T₇)*F x+ENNReal.ofReal (D₀*T₃)*N x+ENNReal.ofReal D₀*P x
        simp only [ENNReal.ofReal_mul hD₀,mul_assoc,← mul_add]
        exact mul_le_mul_right hBound _
      exact (ENNReal.ofReal_le_ofReal hEstimate).trans hUpper
    unfold averageTimeIdentityError
    rw [dite_eq_left hx]
    calc
      _ ≤ ∑ i, ENNReal.ofReal (r ⟨x,hx⟩ i)*(f₇ x+f₃ x+fₑ x) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_right (hdom i) _
      _ = f₇ x+f₃ x+fₑ x := by
        rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hr ⟨x,hx⟩).1 i),
          (hr ⟨x,hx⟩).2,ENNReal.ofReal_one,one_mul]
  have hf₁ := actual_tail_band_moment hn p pair hs hε hb hM u q hq hqK hq₀ hu hE
    hc hcc ht ht₁ htU hLU hsmall
  have hf₂ := actual_auxiliary_band_moment hn p pair hs hε hb hM u q hq hqK hq₀ hu
    hc hcc ht htU hLU hsmall
  have hmeas₇ : AEMeasurable f₇ σ := aemeasurable_const.mul hf₁.1
  have hmeas₃ : AEMeasurable f₃ σ := aemeasurable_const.mul hf₂.1
  have hMain : (∫⁻ x, averageTimeIdentityError τ A W v r ν t L x ∂σ) ≤
      (∫⁻ x, f₇ x ∂σ)+(∫⁻ x, f₃ x ∂σ)+(∫⁻ x, fₑ x ∂σ) := by
    refine (lintegral_mono_ae hPoint).trans_eq ?_
    have hSum : AEMeasurable (fun x => f₇ x+f₃ x) σ := hmeas₇.add hmeas₃
    rw [lintegral_add_left' hSum,lintegral_add_left' hmeas₇]
  have hBase₇ : (∫⁻ x, F x ∂σ) ≤ ENNReal.ofReal ((D*(1+C*U^4)/96)*t^7) :=
    hf₁.2.trans_eq (congrArg ENNReal.ofReal (by dsimp only [D,C,U]; ring))
  have hBase₃ : (∫⁻ x, N x ∂σ) ≤ ENNReal.ofReal ((D*C/92)*t^3) :=
    hf₂.2.trans_eq (congrArg ENNReal.ofReal (by dsimp only [D,C]; ring))
  have h₇ : (∫⁻ x, f₇ x ∂σ) ≤ ENNReal.ofReal (D₀*T₇*(D*(1+C*U^4)/96))*ENNReal.ofReal (t^7) := by
    unfold f₇
    rw [lintegral_const_mul'' _ hf₁.1]
    refine (mul_le_mul_right hBase₇ _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hD₀ hT₇),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have h₃ : (∫⁻ x, f₃ x ∂σ) ≤ ENNReal.ofReal (D₀*T₃*(D*C/92))*ENNReal.ofReal (t^3) := by
    unfold f₃
    rw [lintegral_const_mul'' _ hf₂.1]
    refine (mul_le_mul_right hBase₃ _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hD₀ hT₃),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hₑ : (∫⁻ x, fₑ x ∂σ) = ENNReal.ofReal D₀*(∫⁻ x, P x ∂σ) :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hGoal := hMain.trans (add_le_add (add_le_add h₇ h₃) hₑ.le)
  have hD₀eq : D₀ = 3*(C₀*s) := rfl
  have h₇eq : D₀*T₇*(D*(1+C*U^4)/96) = 3*(C₀*s)*96^2*48*(D*(1+C*U^4)/96) := by
    unfold D₀ T₇
    ring
  have h₃eq : D₀*T₃*(D*C/92) = 3*(C₀*s)*96^2*10*(D*C/92) := by
    unfold D₀ T₃
    ring
  rw [h₇eq,h₃eq,hD₀eq] at hGoal
  exact hGoal

end YauGap.Moving
