module

public import Gap.Angular.AngularParetoBoundary
public import Gap.Moving.ActualAngularMaskedBound
public import Gap.Moving.ActualCentralProfileZero

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery YauGap.Comparison

/-- At fixed physical time the real density and the nonnegative Pareto
law give identical angular integrals. -/
theorem pareto_real_of_bounded {f : ℝ → ℝ} (hfm : Measurable f)
    {M : ℝ} (hf : ∀ z ∈ Ioi (1:ℝ), f z ∈ Icc (0:ℝ) M) :
    IntegrableOn (fun z => (96/z^97)*f z) (Ioi 1) ∧
      ENNReal.ofReal (∫ z in Ioi 1,(96/z^97)*f z) = movingPareto (fun z => ENNReal.ofReal (f z)) := by
  let p (z : ℝ) := 96/z^97
  have hp : Measurable p := measurable_const.div (measurable_id.pow_const 97)
  let μ := volume.restrict (Ioi (1:ℝ))
  have hPos (z : ℝ) (hz : z ∈ Ioi (1:ℝ)) : 0 ≤ p z := by unfold p; have := zero_lt_one.trans hz; positivity
  have hzA : ∀ᵐ z ∂μ, z ∈ Ioi (1:ℝ) := ae_restrict_mem measurableSet_Ioi
  have hI : Integrable (fun z => p z*f z) μ := (movingPareto_density_integrable.mul_const M).mono'
    (hp.mul hfm).aestronglyMeasurable (hzA.mono fun z hz => by
      rw [Real.norm_of_nonneg (mul_nonneg (hPos z hz) (hf z hz).1)]
      exact mul_le_mul_of_nonneg_left (hf z hz).2 (hPos z hz))
  refine ⟨hI,?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hI (hzA.mono fun z hz => mul_nonneg (hPos z hz) (hf z hz).1)]
  exact lintegral_congr_ae (hzA.mono fun z hz => ENNReal.ofReal_mul (hPos z hz))

set_option maxHeartbeats 1100000 in
/-- Fixed-data integrability of an actual moving angular Pareto average,
at any Borel endpoints bounded below by the outer time. -/
theorem actual_angular_pareto_log_integrable {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M (c/768) (768*C) T) (hc : 0 < c) (hcC : c ≤ C)
    {F : ℝ → Amb n → ℝ} (m : MovingMask B 1 F)
    (hProfile : ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
      F t x = actualCentralProfile c C (scalePrimitive B.scale t x/s))
    (hW : Charge W) (hLaw : raw (ρ*W) = B.law)
    {H : ℝ → Amb n → ℝ} (hH : ∀ t ∈ Ioc 0 T, Charge (H t))
    (hHm : Measurable (Function.uncurry H))
    {P : ℝ} (hP : 0 ≤ P) (hHP : ∀ t ∈ Ioc 0 T, ((raw (ρ*H t)) univ).toReal ≤ P)
    {Q : ℝ → ℝ → ℝ} (hQm : Measurable (Function.uncurry Q))
    (hQ : ∀ t ∈ Ioc 0 T, ∀ z ∈ Ioi (1:ℝ), t ≤ Q t z) :
    let I (t z : ℝ) := RoundNormal.angularI n hn ρ A (Q t z) ((W*F t) ∘ radial n) ((H t) ∘ radial n)
    let g (w : ℝ) := ∫ z in Ioi (1:ℝ),(96/z^97)*I (Real.exp w) z
    (∀ w ∈ Iic (Real.log T), 0 ≤ g w ∧
      ENNReal.ofReal (g w) = movingPareto (fun z => ENNReal.ofReal (I (Real.exp w) z))) ∧
    IntegrableOn g (Iic (Real.log T)) := by
  let I (t z : ℝ) := RoundNormal.angularI n hn ρ A (Q t z) ((W*F t) ∘ radial n) ((H t) ∘ radial n)
  let g (w : ℝ) := ∫ z in Ioi (1:ℝ),(96/z^97)*I (Real.exp w) z
  let μ := volume.restrict (Ioi (1:ℝ))
  let z₀ := Real.log T
  let ν := volume.restrict (Iic z₀)
  let K := (24*(768*C)*Real.exp 1935000)*s*P
  have hK : 0 ≤ K := by unfold K; have := B.hs; have := hc.trans_le hcC; positivity
  let F₁ t := W*F t
  have hF₁ : Measurable (Function.uncurry F₁) := (hW.meas.comp measurable_snd).mul m.hm
  let j (z : ℝ × ℝ) := (z.1,Q z.1 z.2)
  have hj : Measurable j := measurable_fst.prodMk hQm
  let I₀ (z : ℝ × ℝ) := physicalAngularBoundary hn ρ A (Q z.1 z.2) (F₁ z.1) (H z.1)
  have hI₀ : Measurable I₀ := by
    have h := (physical_angular_boundary_borel hn pair hF₁ hHm).comp hj
    exact h
  have hEq (t : ℝ) (ht : t ∈ Ioc 0 T) (z : ℝ) : I₀ (t,z) = I t z :=
    physicalAngularBoundary_eq_angularI hn B.p pair (Q t z) (hW.mul (m.bd t ht).charge) (hH t ht)
  have hBd (t : ℝ) (ht : t ∈ Ioc 0 T) (z : ℝ) (hz : z ∈ Ioi (1:ℝ)) : I t z ∈ Icc (0:ℝ) (K/t) := by
    have ha := (actual_long_angular_tail B ht (hQ t ht z hz) hW (hH t ht) hLaw (m.bd t ht)).1
    refine ⟨ha.1,ha.2.trans ?_⟩
    have hb := mul_le_mul_of_nonneg_left (hHP t ht) (show 0 ≤ (24*(768*C)*Real.exp 1935000)*(s/t) by
      have := B.hs; have := hc.trans_le hcC; have := ht.1; positivity)
    simpa only [one_mul] using hb.trans_eq (show (24*(768*C)*Real.exp 1935000)*(s/t)*P = K/t from by unfold K; ring)
  have hBorel (t : ℝ) (ht : t ∈ Ioc 0 T) :
      IntegrableOn (fun z => (96/z^97)*I t z) (Ioi 1) ∧
      ENNReal.ofReal (∫ z in Ioi 1,(96/z^97)*I t z) = movingPareto (fun z => ENNReal.ofReal (I t z)) := by
    have hm : Measurable (fun z => I₀ (t,z)) := hI₀.comp ((measurable_const (a := t)).prodMk measurable_id)
    have he : (fun z => I₀ (t,z)) = I t := funext (hEq t ht)
    exact pareto_real_of_bounded (he ▸ hm) (hBd t ht)
  have hOt (w : ℝ) (hw : w ∈ Iic z₀) : Real.exp w ∈ Ioc 0 T :=
    ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
  refine ⟨fun w hw => ⟨?_,(hBorel _ (hOt w hw)).2⟩,?_⟩
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact mul_nonneg (by have := zero_lt_one.trans hz; positivity) (hBd _ (hOt w hw) z hz).1
  let e (z : ℝ × ℝ) := (Real.exp z.1,z.2)
  have hem : Measurable e := (Real.measurable_exp.comp measurable_fst).prodMk measurable_snd
  let g₀ (w : ℝ) := ∫ z,(96/z^97)*I₀ (Real.exp w,z) ∂μ
  have hg₀ : Measurable g₀ := by
    let f := fun z : ℝ × ℝ => (96/z.2^97)*I₀ (e z)
    have hf : Measurable f := (measurable_const.div (measurable_snd.pow_const 97)).mul (hI₀.comp hem)
    exact (hf.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hgE (w : ℝ) (hw : w ∈ Iic z₀) : g₀ w = g w :=
    integral_congr_ae (ae_of_all _ fun z => congrArg ((96/z^97)* ·) (hEq _ (hOt w hw) z))
  obtain ⟨a,ha,hZero⟩ := actual_primitive_profile_uniform_zero hn B.p pair B.hs B.hε B.hb B.hM
    B.u B.q B.hq B.hq₀ B.hu B.hT B.hTU hc hcC
  let Z := K/Real.exp a
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hIZ : Integrable ((Ioc a z₀).indicator (fun _ : ℝ => Z)) ν := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    have hne : ν (Ioc a z₀) ≠ ⊤ := by
      unfold ν
      rw [Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr Ioc_subset_Iic_self]
      exact measure_Ioc_lt_top.ne
    exact integrableOn_const hne
  have hwA : ∀ᵐ w ∂ν, w ∈ Iic z₀ := ae_restrict_mem measurableSet_Iic
  refine hIZ.mono' (hg₀.aestronglyMeasurable.congr (hwA.mono hgE)) (hwA.mono fun w hw => ?_)
  by_cases hwa : w ≤ a
  · have hPt (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : F (Real.exp w) x = 0 :=
      (hProfile _ (hOt w hw) x hx).trans (hZero w hwa x hx)
    have hComp : ((W*F (Real.exp w)) ∘ radial n) = 0 := by
      funext x
      change W (radial n x)*F (Real.exp w) (radial n x) = 0
      rw [hPt _ (norm_radial x),mul_zero]
    have hgZ : g w = 0 := by
      unfold g I RoundNormal.angularI
      rw [hComp]
      simp
    change ‖g w‖ ≤ (Ioc a z₀).indicator (fun _ => Z) w
    rw [hgZ,norm_zero,indicator_of_notMem (show w ∉ Ioc a z₀ from fun h => hwa.not_gt h.1)]
  · have haw := lt_of_not_ge hwa
    rw [indicator_of_mem (show w ∈ Ioc a z₀ from ⟨haw,hw⟩)]
    have hUp (z : ℝ) (hz : z ∈ Ioi (1:ℝ)) : I (Real.exp w) z ≤ Z := by
      exact (hBd _ (hOt w hw) z hz).2.trans
        (div_le_div_of_nonneg_left hK (Real.exp_pos _) (Real.exp_le_exp.mpr haw.le))
    have hBdI := integral_mono_ae (hBorel _ (hOt w hw)).1 (movingPareto_density_integrable.mul_const Z)
      ((ae_restrict_mem (s := Ioi (1:ℝ)) measurableSet_Ioi).mono fun z hz =>
        mul_le_mul_of_nonneg_left (hUp z hz) (by have := zero_lt_one.trans hz; positivity))
    have hn₀ : 0 ≤ g w := integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun z hz =>
      mul_nonneg (by have := zero_lt_one.trans hz; positivity) (hBd _ (hOt w hw) z hz).1)
    rw [Real.norm_of_nonneg hn₀]
    exact hBdI.trans_eq (by rw [integral_mul_const,movingPareto_density_mass,one_mul])

end YauGap.Geometry
