module

public import Gap.Moving.ActualPrimitiveValue
public import Gap.Moving.ActualPrimitiveGradient
public import Gap.Moving.CrossingJets
public import Gap.Moving.ActualBandJointMeasure

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace Function
open scoped Topology

namespace YauGap.Moving

open YauGap.Geometry YauGap.Endpoint

private theorem gradS_measurable {n : ℕ} (F : Amb n → ℝ) : Measurable (gradS F) := by
  have hD : Measurable (gradient F) :=
    (toDual ℝ (Amb n)).symm.continuous.measurable.comp (measurable_fderiv ℝ F)
  exact (show Continuous (fun r : End n × Amb n => r.1 r.2) from continuous_fst.clm_apply continuous_snd).measurable.comp
    (continuous_proj.measurable.prodMk hD)

/-- Joint Borel value and physical gradient of the actual weak primitive
on the true sphere, with globally measurable representatives. -/
theorem actual_primitive_value_gradient_measurable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    (T : ℝ) (hTU : 2*T ≤ ε^2/32) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    ∃ F : ℝ × Amb n → ℝ × Amb n, Measurable F ∧
      ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
        F (t,x) = (scalePrimitive v t x,scalePrimitiveGradient v t x) := by
  let I := Ioc (0:ℝ) T
  let S := {x : Amb n | ‖x‖ = Real.sqrt n}
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let j : I × S → ℝ × Amb n := Prod.map Subtype.val Subtype.val
  have hS : MeasurableSet S := (isClosed_eq continuous_norm continuous_const).measurableSet
  have hj : MeasurableEmbedding j := (MeasurableEmbedding.subtypeVal measurableSet_Ioc).prodMap
    (MeasurableEmbedding.subtypeVal hS)
  have hU (t : I) : 2*(t:ℝ) ≤ ε^2/32 := (mul_le_mul_of_nonneg_left t.2.2 (by norm_num)).trans hTU
  have hG (t : I) (x : S) := actual_primitive_radial_gradient hn p pair hs hε hb hM u q hq hq₀ hu
    t.2.1 (hU t) x.2
  have hRad (x : S) : physicalRadial n x.val = x.val := physicalRadial_eq_self hn x.2
  let F₁ := fun r : I × S => scalePrimitive v r.1 r.2
  let F₂ := fun r : I × S => scalePrimitiveGradient v r.1 r.2
  have h₁ : Measurable F₁ := by
    apply measurable_uncurry_of_continuous_of_measurable (u := fun (t : I) (x : S) => scalePrimitive v t x)
    · intro x
      apply continuous_iff_continuousAt.mpr
      intro t
      have h := (actual_primitive_value_budget hn p pair hs hε hb hM u q hq hq₀ hu t.2.1 (hU t) x.2).2.1
      exact h.continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
    · intro t
      have hh : Continuous (fun x : S => scalePrimitive v t x) := by
        apply continuous_iff_continuousAt.mpr
        intro x
        have ht : ContinuousAt (fun x : S => scalePrimitive v t (physicalRadial n x.val)) x :=
          (hG t x).1.continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
        exact ht.congr (Eventually.of_forall fun y => congrArg (scalePrimitive v t) (hRad y))
      exact hh.measurable
  have h₂ : Measurable F₂ := by
    apply measurable_uncurry_of_continuous_of_measurable (u := fun (t : I) (x : S) => scalePrimitiveGradient v t x)
    · intro x
      apply continuous_iff_continuousAt.mpr
      intro t
      have h := (actual_primitive_gradient_hasDerivAt hn p pair hs hε hb hM u q hq hq₀ hu t.2.1 (hU t) x.2).2
      exact h.continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
    · intro t
      have hh : (fun x : S => scalePrimitiveGradient v t x) =
          (fun x : S => gradS (fun y => scalePrimitive v t (physicalRadial n y)) x) :=
        funext fun x => (hG t x).2.symm
      rw [hh]
      exact (gradS_measurable _).comp measurable_subtypeVal
  obtain ⟨F,hF,hE⟩ := hj.exists_measurable_extend (h₁.prodMk h₂) (fun _ => ⟨((0:ℝ),(0:Amb n))⟩)
  refine ⟨F,hF,?_⟩
  intro t ht x hx
  exact congrFun hE (⟨t,ht⟩,⟨x,hx⟩)

end YauGap.Moving
