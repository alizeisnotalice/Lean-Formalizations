module

public import Gap.Moving.ActualCrossingDerivative
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped Topology

namespace YauGap.Moving

/-- The family of actual central crossings admits a single jointly
Borel time function of amplitude and position. Its positive domain is
exactly the crossing set. -/
theorem actual_central_crossing_measurable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {T : ℝ} (hTU : 2*T ≤ ε^2/32) (hSmall : 2*(2^52 : ℝ)*T^48 ≤ 1) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    ∃ c : ℝ × Amb n → ℝ, Measurable c ∧
      (∀ α x, 0 < c (α,x) →
        α ∈ Icc (1:ℝ) 2 ∧ ‖x‖ = Real.sqrt n ∧ c (α,x) ∈ Ioc 0 T ∧ v (c (α,x)) x = α*s) ∧
      (∀ α ∈ Icc (1:ℝ) 2, ∀ x, ‖x‖ = Real.sqrt n →
        ∀ t ∈ Ioc 0 T, v t x = α*s → c (α,x) = t) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let f := fun z : ℝ × Amb n => v z.1 z.2/s
  let F := fun z : ℝ × Amb n => (f z,z.2)
  let S := {x : Amb n | ‖x‖ = Real.sqrt n}
  let I := Ioc (0:ℝ) T ×ˢ S
  let D := I ∩ f ⁻¹' Icc (1:ℝ) 2
  have hI : MeasurableSet I := measurableSet_Ioc.prod
    ((isClosed_eq continuous_norm continuous_const).measurableSet)
  have hf : ContinuousOn f I := by
    intro z hz
    have htU : z.1 < ε^2/32 := by have := hz.1.1; have := hz.1.2; linarith
    have hh := actual_moving_scale_strict_joint_derivative hn p pair (b := b) hs hε hM u q hq hu
      hz.1.1 htU z.2
    have hc : ContinuousAt (fun z : ℝ × Amb n => v z.1 z.2) z :=
      hh.hasFDerivAt.continuousAt.comp (f := Prod.swap) continuous_swap.continuousAt
    exact (hc.div_const _).continuousWithinAt
  have hD : MeasurableSet D := by
    have hh := hf.measurable_piecewise (continuous_const (y := (0:ℝ))).continuousOn hI
    have hEq : D = I ∩ (I.piecewise f (fun _ => 0)) ⁻¹' Icc (1:ℝ) 2 := by
      ext z
      by_cases hz : z ∈ I <;> simp [D,hz]
    rw [hEq]
    exact hI.inter (hh measurableSet_Icc)
  have hF : ContinuousOn F D :=
    (hf.mono inter_subset_left).prodMk continuousOn_snd
  have hInj : InjOn F D := by
    intro x hx y hy hxy
    have h₂ : x.2 = y.2 := by
      have hh := congrArg (fun z : ℝ × Amb n => z.2) hxy
      exact hh
    have h₁ : f x = f y := congrArg (fun z : ℝ × Amb n => z.1) hxy
    let a := f x
    have ha : a ∈ Icc (1:ℝ) 2 := hx.2
    have hSmall' : a*(2^52 : ℝ)*T^48 ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha.2 (by norm_num : (0:ℝ) ≤ 2^52))
        (show 0 ≤ T^48 by rw [show (48:ℕ) = 24*2 by norm_num,pow_mul]; positivity)).trans hSmall
    have hx₁ : v x.1 x.2 = a*s := by
      change v x.1 x.2 = v x.1 x.2/s*s
      field_simp
    have hy₁ : v y.1 x.2 = a*s := by
      rw [h₂,show a = f y from h₁]
      change v y.1 y.2 = v y.1 y.2/s*s
      field_simp
    exact Prod.ext (actual_central_crossing_unique hn p pair hs hε hb hM u q hq hq₀ hu
      (zero_lt_one.trans_le ha.1) hTU hSmall' hx.1.2 ⟨hx.1.1,hx₁⟩ ⟨hy.1.1,hy₁⟩) h₂
  let j : D → ℝ × Amb n := D.domRestrict F
  have hj : MeasurableEmbedding j := hF.measurableEmbedding hD hInj
  have hm : Measurable (fun z : D => z.val.1) := measurable_fst.comp measurable_subtypeVal
  classical
  let c := Function.extend j (fun z : D => z.val.1) (fun _ => 0)
  have hc : Measurable c := hj.measurable_extend hm measurable_const
  have he (z : D) : c (j z) = z.val.1 := hj.injective.extend_apply _ _ _
  refine ⟨c,hc,?_,?_⟩
  · intro α x hα
    by_cases h : (α,x) ∈ Set.range j
    · obtain ⟨z,hz⟩ := h
      have hαEq : f z.val = α := congrArg (fun p : ℝ × Amb n => p.1) hz
      have hxEq : z.val.2 = x := congrArg (fun p : ℝ × Amb n => p.2) hz
      rw [← hαEq,← hxEq,← show j z = (f z.val,z.val.2) from rfl,he z]
      refine ⟨z.property.2,z.property.1.2,z.property.1.1,?_⟩
      change v z.val.1 z.val.2 = (v z.val.1 z.val.2/s)*s
      field_simp
    · have hz : c (α,x) = 0 := Function.extend_apply' _ _ (α,x) h
      rw [hz] at hα
      exact (lt_irrefl _ hα).elim
  · intro α hα x hx t ht hEq
    change v t x = α*s at hEq
    have hf : f (t,x) = α := by change v t x/s = α; rw [hEq,mul_div_cancel_right₀ _ hs.ne']
    have hTx : (t,x) ∈ D := ⟨⟨ht,hx⟩,by change f (t,x) ∈ Icc (1:ℝ) 2; rwa [hf]⟩
    have hjEq : j ⟨(t,x),hTx⟩ = (α,x) := Prod.ext hf rfl
    rw [← hjEq,he]

end YauGap.Moving
