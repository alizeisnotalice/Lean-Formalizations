module

public import Gap.Moving.JointTimeIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology

namespace YauGap.Moving

/-- The genuine joint space-time derivative of a smooth spatial family
integrated from a moving lower endpoint. -/
theorem joint_time_integral_hasStrictFDerivAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [ProperSpace X] {a t b : ℝ} (hat : a < t) (htb : t < b)
    {f : ℝ → X → ℝ}
    (hf : ∀ l ∈ Icc a b, Differentiable ℝ (f l))
    (hf₀ : ContinuousOn (fun p : X × ℝ => f p.2 p.1) (univ ×ˢ Icc a b))
    (hf₁ : ContinuousOn (fun p : X × ℝ => fderiv ℝ (f p.2) p.1) (univ ×ˢ Icc a b))
    (x : X) :
    HasStrictFDerivAt (fun p : X × ℝ => ∫ l in p.2..b, f l p.1)
      ((∫ l in t..b, fderiv ℝ (f l) x).coprod ((-f t x) • ContinuousLinearMap.id ℝ ℝ)) (x,t) := by
  let Φ := fun (y : X) (r : ℝ) => ∫ l in r..b, f l y
  let G := fun (y : X) (r : ℝ) => ∫ l in r..b, fderiv ℝ (f l) y
  let D := fun (y : X) (r : ℝ) => (-f r y) • ContinuousLinearMap.id ℝ ℝ
  let J := Icc a b
  have hJ : univ ×ˢ J ∈ 𝓝 (x,t) := prod_mem_nhds univ_mem (Icc_mem_nhds hat htb)
  have h' : (x,t) ∈ (univ : Set X) ×ˢ J := ⟨mem_univ x,hat.le,htb.le⟩
  have hG : ContinuousAt (Function.uncurry G) (x,t) :=
    (continuousOn_joint_time_integral (hat.le.trans htb.le) (f := fun l => fderiv ℝ (f l))
      hf₁ (x,t) h').continuousAt hJ
  have hD : ContinuousAt (Function.uncurry D) (x,t) :=
    ((hf₀ (x,t) h').continuousAt hJ).neg.smul continuousAt_const
  have hG₁ : ∀ᶠ p : X × ℝ in 𝓝 (x,t), HasFDerivAt (fun y => Φ y p.2) (G p.1 p.2) p.1 := by
    filter_upwards [hJ] with p hp
    have hr : p.2 ≤ b := hp.2.2
    have hsub : Icc p.2 b ⊆ J := fun l hl => ⟨hp.2.1.trans hl.1,hl.2⟩
    have hd := hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
      (F := fun (y : X) l => f l y) (x₀ := p.1) univ_mem isCompact_Icc
      measurableSet_Ioc measure_Ioc_lt_top.ne Ioc_subset_Icc_self
      (hf₀.mono (prod_mono_right hsub)) (fun l hl => (hf l (hsub hl)).differentiableOn)
      (hf₁.mono (prod_mono_right hsub))
    simpa only [Φ,G,intervalIntegral.integral_of_le hr] using hd
  have hD₁ : ∀ᶠ p : X × ℝ in 𝓝 (x,t), HasFDerivAt (fun r => Φ p.1 r) (D p.1 p.2) p.2 := by
    have hOpen : univ ×ˢ Ioo a b ∈ 𝓝 (x,t) := prod_mem_nhds univ_mem (Ioo_mem_nhds hat htb)
    filter_upwards [hOpen] with p hp
    have hJp : J ∈ 𝓝 p.2 := Icc_mem_nhds hp.2.1 hp.2.2
    have hfc : ContinuousOn (fun l => f l p.1) J :=
      hf₀.comp (continuous_const.prodMk continuous_id).continuousOn (fun l hl => ⟨mem_univ p.1,hl⟩)
    let Q := IccExtend (hat.le.trans htb.le) (fun l : J => f l p.1)
    have hQ : Continuous Q := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hfc)
    have hE (l : ℝ) (hl : l ∈ J) : Q l = f l p.1 := IccExtend_of_mem _ _ hl
    have hd := (intervalIntegral.integral_hasStrictDerivAt_left (hQ.intervalIntegrable p.2 b)
      (hQ.stronglyMeasurableAtFilter _ _) hQ.continuousAt).hasDerivAt
    have hlocal : Φ p.1 =ᶠ[𝓝 p.2] (fun r => ∫ l in r..b, Q l) := by
      filter_upwards [hJp] with r hr
      apply intervalIntegral.integral_congr
      intro l hl
      rw [uIcc_of_le hr.2] at hl
      exact (hE l ⟨hr.1.trans hl.1,hl.2⟩).symm
    have hd' := hd.congr_of_eventuallyEq hlocal
    rw [hE p.2 ⟨hp.2.1.le,hp.2.2.le⟩] at hd'
    change HasFDerivAt (Φ p.1) ((-f p.2 p.1) • ContinuousLinearMap.id ℝ ℝ) p.2
    convert hd'.hasFDerivAt using 1
    ext y
    simp [mul_comm]
  exact hasStrictFDerivAt_uncurry_coprod (f := Φ) (f₁ := G) (f₂ := D) hG₁ hD₁ hG hD

end YauGap.Moving
