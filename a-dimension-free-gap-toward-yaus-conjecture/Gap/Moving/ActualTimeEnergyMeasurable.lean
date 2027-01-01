module

public import Gap.Moving.ActualPrimitiveMeasurable
public import Gap.Moving.ActualTimeScoreMeasurable

@[expose] public noncomputable section

open MeasureTheory Set Filter TensorProduct InnerProductSpace
open scoped ContDiff TensorProduct InnerProductSpace YauGap.Moving

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry

/-- The two true quantities in the integrated moving time identity. -/
def movingTimeEnergyValue {n : ℕ} (τ : Measure (Amb n)) (A : Amb n → End n)
    (W : Amb n → ℝ) (v : ℝ → Amb n → ℝ) (h : ℝ → ℝ) (s : ℝ)
    (t : ℝ) (x : Amb n) (e : Amb n ⊗[ℝ] Amb n) : ℝ × ℝ :=
  let V := scalePrimitive v t x/s
  let M := lineComplement e (sphereBivector n x (scalePrimitiveGradient v t x))
  let I := movingTimePositiveScore τ A W v t x e
  (h V*(I+‖M‖^2/v t x),h V*I+(deriv h V/s)*‖M‖^2)

/-- Scalar evaluation of the two time-energy expressions from their
value, gradient and score inputs. -/
def packedTimeEnergy {n : ℕ} (h : ℝ → ℝ) (s v V J : ℝ)
    (x dV dv : Amb n) (e N : Amb n ⊗[ℝ] Amb n) : ℝ × ℝ :=
  let z := V/s
  let E := lineComplement e (sphereBivector n x dv)-N
  let M := lineComplement e (sphereBivector n x dV)
  let I := J+8*‖E‖^2/v
  (h z*(I+‖M‖^2/v),h z*I+(deriv h z/s)*‖M‖^2)

set_option maxHeartbeats 2000000 in
private theorem packedTimeEnergy_measurable {n : ℕ} {X : Type*} [MeasurableSpace X]
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (s : ℝ)
    {v V J : X → ℝ} {x dV dv : X → Amb n} {e N : X → Amb n ⊗[ℝ] Amb n}
    (hv : Measurable v) (hV : Measurable V) (hJ : Measurable J)
    (hx : Measurable x) (hPV : Measurable dV) (hPv : Measurable dv)
    (he : Measurable e) (hN : Measurable N) :
    Measurable (fun z => packedTimeEnergy h s (v z) (V z) (J z) (x z) (dV z) (dv z) (e z) (N z)) := by
  let B := fun z : Amb n × Amb n => sphereBivector n z.1 z.2
  have hBiv : Continuous B := sphereBivector_continuous continuous_fst continuous_snd
  have hB : Measurable B := hBiv.measurable
  let X₁ := fun z : X => (x z,dv z)
  let X₂ := fun z : X => (x z,dV z)
  have hX₁ : Measurable X₁ := hx.prodMk hPv
  have hX₂ : Measurable X₂ := hx.prodMk hPV
  have hB₁ : Measurable (B ∘ X₁) := hB.comp hX₁
  have hB₂ : Measurable (B ∘ X₂) := hB.comp hX₂
  let E := fun z => lineComplement (e z) ((B ∘ X₁) z)-N z
  let M := fun z => lineComplement (e z) ((B ∘ X₂) z)
  have hE : Measurable E := (measurable_lineComplement he hB₁).sub hN
  have hM : Measurable M := measurable_lineComplement he hB₂
  let I := fun z => J z+8*‖E z‖^2/v z
  have hI : Measurable I := hJ.add ((measurable_const.mul (hE.norm.pow_const 2)).div hv)
  let u := fun z => V z/s
  have hu : Measurable u := hV.div_const _
  have hS : Measurable (h ∘ u) := hh.continuous.measurable.comp hu
  have hD : Measurable (deriv h ∘ u) := (measurable_deriv h).comp hu
  have h₁ : Measurable (fun z => h (u z)*(I z+‖M z‖^2/v z)) :=
    hS.mul (hI.add ((hM.norm.pow_const 2).div hv))
  have h₂ : Measurable (fun z => h (u z)*I z+(deriv h (u z)/s)*‖M z‖^2) :=
    (hS.mul hI).add ((hD.div_const s).mul (hM.norm.pow_const 2))
  exact h₁.prodMk h₂

set_option maxHeartbeats 1500000 in
/-- Joint Borel representatives for the precise pair of real
quantities in W19, on the physical moving time range. -/
theorem actual_moving_time_energy_measurable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (pair : SmoothPair ρ A) (p : RoundDensityBounds ρ)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    (T : ℝ) (hTU : 2*T ≤ ε^2/32) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    let τ := weighted ρ
    let W := obstacleWeight b (weightedH2Value p u)
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    ∃ F : MovingLinePoint n → ℝ × ℝ, Measurable F ∧
      ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n → ∀ e,
        F (t,x,e) = movingTimeEnergyValue τ A W v h s t x e := by
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value p u)
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let J := Ioc (0:ℝ) T ×ˢ (univ : Set (Amb n))
  let G₀ := fun z : ℝ × Amb n => v z.1 z.2
  let G := J.piecewise G₀ (fun _ => 0)
  have hJ : MeasurableSet J := measurableSet_Ioc.prod MeasurableSet.univ
  have hGc : ContinuousOn G₀ J := by
    intro z hz
    have htU : z.1 < ε^2/32 := by have := hz.1.1; have := hz.1.2; linarith
    have hg := actual_moving_scale_strict_joint_derivative hn p pair (b := b) hs hε hM u q hq hu hz.1.1 htU z.2
    exact (hg.hasFDerivAt.continuousAt.comp (f := Prod.swap) continuous_swap.continuousAt).continuousWithinAt
  have hG : Measurable G := hGc.measurable_piecewise continuous_const.continuousOn hJ
  have hGt (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Amb n) : G (t,x) = v t x :=
    piecewise_eq_of_mem J G₀ _ ⟨ht,mem_univ x⟩
  obtain ⟨V,hV,hV₀⟩ := actual_primitive_value_gradient_measurable hn p pair hs hε hb hM u q hq hq₀ hu T hTU
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with y hy hz
    exact hy.trans ((le_abs_self _).trans hz)
  have hW := (obstacleWeight_integrable p pair u b M huM).aestronglyMeasurable.aemeasurable
  obtain ⟨hTake,N,hN,hN₀⟩ := averagedWeakScore_measurable hn pair hW
  let X := fun z : MovingLinePoint n => (z.1,z.2.1)
  have hX : Measurable X := measurable_fst.prodMk measurable_snd.fst
  let J₁ := fun z : MovingLinePoint n => ∫ l in Ioc z.1 (cutoffTime z.1),
    movingHeatTimeDensity z.1 l*weakMovingHeatedAngle n τ A W l z.2.1 z.2.2
  have hJ₁ : Measurable J₁ := hTake
  let Q := fun z : MovingLinePoint n => packedTimeEnergy h s (G (X z)) (V (X z)).1 (J₁ z)
    z.2.1 (V (X z)).2 (movingScaleSpaceJet v (X z)) z.2.2 (N z)
  have hQ : Measurable Q := packedTimeEnergy_measurable hh s (hG.comp hX) (hV.fst.comp hX) hJ₁
    measurable_snd.fst (hV.snd.comp hX) ((movingScaleSpaceJet_measurable v).comp hX) measurable_snd.snd hN
  refine ⟨Q,hQ,?_⟩
  intro t ht x hx e
  have htU : t < ε^2/32 := by have := ht.1; have := ht.2; linarith
  have hS := (actual_movingScale_joint_jets hn p pair (b := b) hs hε hM u q hq hu ht.1 htU x).1
  change packedTimeEnergy h s (G (t,x)) (V (t,x)).1 (J₁ (t,x,e)) x
    (V (t,x)).2 (movingScaleSpaceJet v (t,x)) e (N (t,x,e)) = _
  rw [hGt t ht x,hV₀ t ht x hx,hS,hN₀ t ht.1 x e]
  rfl

end YauGap.Moving
