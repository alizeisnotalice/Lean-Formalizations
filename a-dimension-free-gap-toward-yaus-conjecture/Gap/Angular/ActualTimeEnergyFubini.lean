module

public import Gap.Moving.ActualTimeSpatialAbsorption
public import Gap.Moving.TimeComponentValues
public import Gap.Moving.PhysicalBandMeasure

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology TensorProduct YauGap.Moving

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Heat YauGap.Comparison YauGap.Selection YauGap.Endpoint

set_option maxHeartbeats 1200000 in
/-- The very same positive sampled time energy can be written as a
product integral or as a log integral of finitely many spatial averages. -/
theorem actual_time_energy_fubini {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M (c/768) (768*C) T) (hc : 0 < c) (hcC : c ≤ C) (hT₁ : T ≤ 1)
    {ι : Type*} [Fintype ι]
    (r : PhysicalSphere n → ι → ℝ) (ν : PhysicalSphere n → ι → Amb n)
    (hrm : ∀ i, Measurable (r · i)) (hνm : ∀ i, Measurable (ν · i))
    (hr : ∀ x, (∀ i, 0 ≤ r x i) ∧ ∑ i,r x i = 1)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val,ν x i⟫_ℝ = 0) :
    let μ := volume.restrict (Iic (Real.log T))
    let σ := physicalBandLaw B
    let τ := weighted ρ
    let W₀ := obstacleWeight b (weightedH2Value B.p B.u)
    let h := actualCentralProfile c C
    let E w x i := r x i*(movingTimeEnergyValue τ A W₀ B.scale h s (Real.exp w)
      x.val (sphereBivector n x.val (ν x i))).1
    (∫ p,(timeComponentValues τ A W₀ B.scale h s r ν (Real.exp p.1) p.2).1 ∂μ.prod σ) =
      ∫ w,∑ i,∫ x,E w x i ∂σ ∂μ := by
  let S := PhysicalSphere n
  let μ := volume.restrict (Iic (Real.log T))
  let σ := physicalBandLaw B
  let τ := weighted ρ
  let W₀ := obstacleWeight b (weightedH2Value B.p B.u)
  let h := actualCentralProfile c C
  let e i (x : S) := sphereBivector n x.val (ν x i)
  let E w x i := r x i*(movingTimeEnergyValue τ A W₀ B.scale h s (Real.exp w) x.val (e i x)).1
  let : IsFiniteMeasure σ := physicalBandLaw_finite B
  let : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := movingTensorMeasurableSpace n
  let : BorelSpace (Amb n ⊗[ℝ] Amb n) := movingTensorBorelSpace n
  have hsmall : (768*C)*(2^52:ℝ)*T^48 ≤ 1 := by
    have hC := hc.trans_le hcC
    calc
      _ ≤ ((768*C)*(2^52:ℝ)*T^48)*Real.exp 1920000 :=
        le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by norm_num))
      _ = (768*C)*Real.exp 1920000*(2^52:ℝ)*T^48 := by ring
      _ ≤ 1 := B.hsmall
  obtain ⟨a,ha,K,hK,hVal⟩ := actual_time_energy_compact_support hn B.p pair B.hs B.hε B.hb B.hM
    B.u B.q B.hq B.hq₀ B.hu B.hT hT₁ B.hTU hc hcC hsmall
  have hh : ContDiff ℝ ∞ h := movingCentralProfile_smooth _ _ _ _
  obtain ⟨V,hV,hVE⟩ := actual_moving_time_energy_measurable hn pair B.p B.hs B.hε B.hb B.hM
    B.u B.q B.hq B.hq₀ B.hu T B.hTU hh
  have hem (i : ι) : Measurable (e i) := by
    let j : S → Amb n × Amb n := fun x => (x.val,ν x i)
    have hj : Measurable j := measurable_subtypeVal.prodMk (hνm i)
    have hk := sphereBivector_continuous (n := n)
      (f := (Prod.fst : Amb n × Amb n → Amb n)) (g := (Prod.snd : Amb n × Amb n → Amb n)) continuous_fst continuous_snd
    have hkm : Measurable (fun x : Amb n × Amb n => sphereBivector n x.1 x.2) := hk.measurable
    have hjm : Measurable ((fun x : Amb n × Amb n => sphereBivector n x.1 x.2) ∘ j) := hkm.comp hj
    exact hjm
  have hUnit (i : ι) (x : S) : ‖e i x‖ = 1 := norm_sphereBivector hn x.2 (hν x i).1 (hν x i).2
  have hProb (i : ι) (x : S) : r x i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => (hr x).1 j) (Finset.mem_univ i)).trans_eq (hr x).2
  have hI (i : ι) : Integrable (fun z : ℝ × S => E z.1 z.2 i) (μ.prod σ) := by
    let k (z : ℝ × S) := (Real.exp z.1,z.2.val,e i z.2)
    have hk : Measurable k := (Real.measurable_exp.comp measurable_fst).prodMk
      ((measurable_subtypeVal.comp measurable_snd).prodMk ((hem i).comp measurable_snd))
    let f (z : ℝ × S) := r z.2 i*(V (k z)).1
    have hf : Measurable f := ((hrm i).comp measurable_snd).mul (hV.fst.comp hk)
    have he (w : ℝ) (hw : w ≤ Real.log T) (x : S) : f (w,x) = E w x i := by
      have ht : Real.exp w ∈ Ioc 0 T := ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
      unfold f k E
      dsimp only
      rw [hVE _ ht x.val x.2 (e i x)]
      rfl
    have hZ (w : ℝ) (hw : w ≤ a) (x : S) : f (w,x) = 0 := by
      rw [he w (hw.trans ha) x]
      have hzero : movingTimeEnergyValue τ A W₀ B.scale h s (Real.exp w) x.val (e i x) = 0 :=
        (hVal w (hw.trans ha) x.val x.2 (e i x) (hUnit i x)).1 hw
      simp only [E,hzero,Prod.fst_zero,mul_zero]
    have hBd (w : ℝ) (hw : w ≤ Real.log T) (x : S) : ‖f (w,x)‖ ≤ K := by
      rw [he w hw x]
      have hy := (hVal w hw x.val x.2 (e i x) (hUnit i x)).2
      rw [Prod.norm_def] at hy
      unfold E
      rw [norm_mul,Real.norm_of_nonneg ((hr x).1 i)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hProb i x)).trans ((le_max_left _ _).trans hy)
    have hA : ∀ᵐ z : ℝ × S ∂μ.prod σ, z.1 ∈ Iic (Real.log T) := by
      rw [Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Iic)]
      exact (ae_restrict_mem measurableSet_Iic).mono fun _ hw => ae_of_all _ fun _ => hw
    exact (logTime_product_integrable hf hK hZ hBd).congr (hA.mono fun z hz => he z.1 hz z.2)
  change (∫ z : ℝ × S,∑ i,E z.1 z.2 i ∂μ.prod σ) = ∫ w,∑ i,∫ x,E w x i ∂σ ∂μ
  have hA (i : ι) : (∫ z : ℝ × S,E z.1 z.2 i ∂μ.prod σ) = ∫ w,∫ x,E w x i ∂σ ∂μ :=
    integral_prod _ (hI i)
  rw [integral_finsetSum _ (fun i _ => hI i),integral_finsetSum _ (fun i _ => (hI i).integral_prod_left)]
  exact Finset.sum_congr rfl (fun i _ => hA i)

end YauGap.Geometry
