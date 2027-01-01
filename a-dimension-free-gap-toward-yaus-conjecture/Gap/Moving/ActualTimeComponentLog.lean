module

public import Gap.Moving.ActualTimeComponentPositivity
public import Gap.Moving.TimeEnergyIntegralSplit
public import Gap.Moving.ActualSampledTimeAggregate

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace TensorProduct ENNReal

namespace YauGap.Moving

open YauGap.Heat YauGap.Comparison YauGap.Geometry

set_option maxHeartbeats 3800000 in
/-- The true positive and signed moving-time energies on the product
of logarithmic time with the physical obstacle law. -/
theorem actual_time_component_log {n : ℕ} {ι : Type*} [Fintype ι]
    {ρ : Amb n → ℝ} {A : Amb n → End n} {hn : 0 < n} {pair : SmoothPair ρ A}
    {s ε b M c C T : ℝ} (B : Band hn pair s ε b M (c/768) (768*C) T) (hc : 0 < c) (hcc : c ≤ C)
    (hT₁ : T ≤ 1) (hCut : 4*cutoffTime T ≤ ε^2/32) (hSmall : (768*C)*(2^196:ℝ)*T^36 ≤ 1)
    (r : PhysicalSphere n → ι → ℝ) (ν : PhysicalSphere n → ι → Amb n)
    (hrm : ∀ i, Measurable (r · i)) (hνm : ∀ i, Measurable (ν · i))
    (hr : ∀ x, (∀ i, 0 ≤ r x i) ∧ ∑ i,r x i = 1)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val,ν x i⟫_ℝ = 0)
    (hB : ∀ x, ∑ i,r x i • rankOne ℝ (ν x i) (ν x i) = complement A x.val) :
    let S := PhysicalSphere n
    let σ := B.law.comap (Subtype.val : S → Amb n)
    let μ := volume.restrict (Iic (Real.log T))
    let τ := weighted ρ
    let W := obstacleWeight b (weightedH2Value B.p B.u)
    let F := fun p : ℝ × S => timeComponentValues τ A W B.scale (actualCentralProfile c C) s r ν
      (Real.exp p.1) p.2
    let L := μ.prod σ
    let J := fun p => (F p).2.2.1
    let U := fun p => (F p).2.2.2.1
    let D := fun p => (F p).2.2.2.2
    let R := fun p => (F p).1-J p-U p
    Integrable (fun p => (F p).1) L ∧ Integrable J L ∧ Integrable U L ∧
      Integrable D L ∧ Integrable R L ∧
      (∫ p,(F p).1 ∂L) = (∫ p,J p ∂L)+(∫ p,R p ∂L)+(∫ p,U p ∂L) ∧
      (1/1600:ℝ)*(∫ p,(F p).1 ∂L) ≤ (∫ p,J p ∂L)+(∫ p,R p ∂L)+(∫ p,D p ∂L) := by
  let S := PhysicalSphere n
  let σ := B.law.comap (Subtype.val : S → Amb n)
  let μ := volume.restrict (Iic (Real.log T))
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value B.p B.u)
  let h := actualCentralProfile c C
  let F := fun p : ℝ × S => timeComponentValues τ A W B.scale h s r ν (Real.exp p.1) p.2
  let L := μ.prod σ
  let E₁ := fun p => (F p).1
  let E₂ := fun p => (F p).2.1
  let J := fun p => (F p).2.2.1
  let U := fun p => (F p).2.2.2.1
  let D := fun p => (F p).2.2.2.2
  let R := fun p => E₁ p-J p-U p
  have hS : MeasurableSet ({x : Amb n | ‖x‖ = Real.sqrt n}) :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  let : IsFiniteMeasure B.law := B.finite
  have hMap : σ.map (Subtype.val : S → Amb n) = B.law :=
    (map_comap_subtypeVal hS B.law).trans
      (Measure.restrict_eq_self_of_ae_mem (obstacleMeasure_support B.p pair B.u b))
  let : IsFiniteMeasure σ := ⟨by
    rw [← show σ.map (Subtype.val : S → Amb n) univ = σ univ from by
      rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ,preimage_univ],hMap]
    exact measure_lt_top _ _⟩
  obtain ⟨G,hG,hGE⟩ := actual_time_components_borel B (h := h)
    (movingCentralProfile_smooth _ _ _ _) r ν hrm hνm
  let P (p : ℝ × S) := G (Real.exp p.1,p.2)
  have hP : Measurable P := hG.comp
    ((Real.continuous_exp.measurable.comp measurable_fst).prodMk measurable_snd)
  have ht (w : ℝ) (hw : w ≤ Real.log T) : Real.exp w ∈ Ioc 0 T :=
    ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
  have hEq (w : ℝ) (hw : w ≤ Real.log T) (x : S) : P (w,x) = F (w,x) :=
    hGE _ (ht w hw) x
  have hMeas : MeasurableSet {z : ℝ × S | z.1 ∈ Iic (Real.log T)} :=
    measurable_fst measurableSet_Iic
  have hMay : ∀ᵐ z ∂L, z.1 ∈ Iic (Real.log T) := by
    rw [show L = μ.prod σ from rfl,Measure.ae_prod_iff_ae_ae hMeas]
    exact (ae_restrict_mem measurableSet_Iic).mono fun _ hw => ae_of_all _ fun _ => hw
  have hEqAE : P =ᵐ[L] F := hMay.mono fun z hz => hEq z.1 hz z.2
  have hSmall₁ : (768*C)*(2^52:ℝ)*T^48 ≤ 1 := by
    calc
      _ ≤ Real.exp 1920000*((768*C)*(2^52:ℝ)*T^48) :=
        le_mul_of_one_le_left (by have := hc.trans_le hcc; have := B.hT; positivity) (Real.one_le_exp (by norm_num))
      _ = _ := by ring
      _ ≤ _ := B.hsmall
  obtain ⟨a,ha,K,hK,hVal⟩ := actual_time_energy_compact_support hn B.p pair B.hs B.hε B.hb B.hM B.u B.q
    B.hq B.hq₀ B.hu B.hT hT₁ B.hTU hc hcc hSmall₁
  let e i (x : S) := sphereBivector n x.val (ν x i)
  have her (i : ι) (x : S) : ‖e i x‖ = 1 :=
    norm_sphereBivector hn x.2 (hν x i).1 (hν x i).2
  have hNonneg (x : S) (i : ι) : 0 ≤ r x i := (hr x).1 i
  have hZero (w : ℝ) (hw : w ≤ a) (x : S) : (P (w,x)).1 = 0 ∧ (P (w,x)).2.1 = 0 := by
    rw [hEq w (hw.trans ha) x]
    have hZ (i : ι) : movingTimeEnergyValue τ A W B.scale h s (Real.exp w) x.val (e i x) = 0 :=
      (hVal w (hw.trans ha) x.val x.2 (e i x) (her i x)).1 hw
    change (∑ i,r x i*(movingTimeEnergyValue τ A W B.scale h s (Real.exp w) x.val (e i x)).1) = 0 ∧
      (∑ i,r x i*(movingTimeEnergyValue τ A W B.scale h s (Real.exp w) x.val (e i x)).2) = 0
    simp [hZ]
  have hBnd (w : ℝ) (hw : w ≤ Real.log T) (x : S) :
      ‖(P (w,x)).1‖ ≤ K ∧ ‖(P (w,x)).2.1‖ ≤ K := by
    rw [hEq w hw x]
    let Z i := movingTimeEnergyValue τ A W B.scale h s (Real.exp w) x.val (e i x)
    have hZ (i : ι) : ‖(Z i).1‖ ≤ K ∧ ‖(Z i).2‖ ≤ K := by
      have H : ‖Z i‖ ≤ K := (hVal w hw x.val x.2 (e i x) (her i x)).2
      rw [Prod.norm_def] at H
      exact ⟨(le_max_left _ _).trans H,(le_max_right _ _).trans H⟩
    have hSum (g : ι → ℝ) (hg : ∀ i, ‖g i‖ ≤ K) : ‖∑ i,r x i*g i‖ ≤ K := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ i,r x i*K := Finset.sum_le_sum fun i _ => by
          rw [norm_mul,Real.norm_of_nonneg (hNonneg x i)]
          exact mul_le_mul_of_nonneg_left (hg i) (hNonneg x i)
        _ = K := by rw [← Finset.sum_mul,(hr x).2,one_mul]
    exact ⟨hSum _ fun i => (hZ i).1,hSum _ fun i => (hZ i).2⟩
  have hi₁ : Integrable E₁ L :=
    (logTime_product_integrable hP.fst hK (fun w hw x => (hZero w hw x).1)
      (fun w hw x => (hBnd w hw x).1)).congr (hEqAE.mono fun _ h => congrArg Prod.fst h)
  have hi₂ : Integrable E₂ L :=
    (logTime_product_integrable hP.snd.fst hK (fun w hw x => (hZero w hw x).2)
      (fun w hw x => (hBnd w hw x).2)).congr (hEqAE.mono fun _ h => congrArg (fun y => y.2.1) h)
  have hj : AEStronglyMeasurable J L :=
    hP.snd.snd.fst.aestronglyMeasurable.congr (hEqAE.mono fun _ h => congrArg (fun y => y.2.2.1) h)
  have hu : AEStronglyMeasurable U L :=
    hP.snd.snd.snd.fst.aestronglyMeasurable.congr (hEqAE.mono fun _ h => congrArg (fun y => y.2.2.2.1) h)
  have hrm' : AEStronglyMeasurable R L := (hi₁.aestronglyMeasurable.sub hj).sub hu
  have hRel : ∀ᵐ p ∂L, 0 ≤ J p ∧ 0 ≤ R p ∧ 0 ≤ U p ∧ E₁ p = J p+R p+U p ∧ E₂ p = J p+R p+D p :=
    hMay.mono fun z hz => by
      have hh := actual_time_components_pos B hc hcc r ν hr hν hB (ht _ hz) z.2
      exact ⟨hh.1,hh.2.2.1,hh.2.1,by unfold R; ring,hh.2.2.2.1⟩
  obtain ⟨hJi,hRi,hUi,hDi,h₁,h₂⟩ := time_energy_integral_split hi₁ hi₂ hj hrm' hu hRel
  refine ⟨hi₁,hJi,hUi,hDi,hRi,h₁,?_⟩
  have hTot := (actual_sampled_time_aggregate B hc hcc hT₁ hCut hSmall r ν hrm hνm hr hν).2.2
  rw [← h₂,integral_prod _ hi₁,integral_prod _ hi₂]
  -- The finite sampling sum commutes with the spatial integral.
  have hFspace (w : ℝ) (hw : w ≤ Real.log T) (i : ι) :
      Integrable (fun x : S => r x i*(movingTimeEnergyValue τ A W B.scale h s (Real.exp w) x.val (e i x)).1) σ ∧
      Integrable (fun x : S => r x i*(movingTimeEnergyValue τ A W B.scale h s (Real.exp w) x.val (e i x)).2) σ := by
    let : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := movingTensorMeasurableSpace n
    let : BorelSpace (Amb n ⊗[ℝ] Amb n) := movingTensorBorelSpace n
    have hh : ContDiff ℝ ∞ h := movingCentralProfile_smooth _ _ _ _
    obtain ⟨V,hV,hVe⟩ := actual_moving_time_energy_measurable hn pair B.p B.hs B.hε B.hb B.hM
      B.u B.q B.hq B.hq₀ B.hu T B.hTU hh
    have heM : Measurable (e i) := by
      have hA : Continuous (fun y : Amb n × Amb n => sphereBivector n y.1 y.2) :=
        sphereBivector_continuous continuous_fst continuous_snd
      have hAm : Measurable (fun y : Amb n × Amb n => sphereBivector n y.1 y.2) := hA.measurable
      have hq : Measurable (fun x : S => (x.val,ν x i)) := measurable_subtypeVal.prodMk (hνm i)
      have hm : Measurable ((fun y : Amb n × Amb n => sphereBivector n y.1 y.2) ∘
        (fun x : S => (x.val,ν x i))) := hAm.comp hq
      exact hm
    let k : S → MovingLinePoint n := fun x => (Real.exp w,x.val,e i x)
    have hk : Measurable k := measurable_const.prodMk (measurable_subtypeVal.prodMk heM)
    let g := V ∘ k
    have hg : Measurable g := hV.comp hk
    have hGE (x : S) : g x = movingTimeEnergyValue τ A W B.scale h s (Real.exp w) x.val (e i x) :=
      hVe _ (ht w hw) x.val x.2 (e i x)
    have hrb (x : S) : ‖r x i‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (hNonneg x i)]
      exact (Finset.single_le_sum (fun j _ => hNonneg x j) (Finset.mem_univ i)).trans_eq (hr x).2
    have hB (x : S) : ‖(g x).1‖ ≤ K ∧ ‖(g x).2‖ ≤ K := by
      have hg' : ‖g x‖ ≤ K := (hGE x).symm ▸ (hVal w hw x.val x.2 (e i x) (her i x)).2
      rw [Prod.norm_def] at hg'
      exact ⟨(le_max_left _ _).trans hg',(le_max_right _ _).trans hg'⟩
    have hi (u : S → ℝ) (hm : Measurable u) (hU : ∀ x, ‖u x‖ ≤ K) :
        Integrable (fun x => r x i*u x) σ :=
      Integrable.of_bound ((hrm i).mul hm).aestronglyMeasurable K
        (ae_of_all _ fun x => by
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hrb x)).trans (hU x))
    exact ⟨(hi _ hg.fst (fun x => (hB x).1)).congr
      (ae_of_all _ fun x => congrArg (fun y => r x i*y.1) (hGE x)),
      (hi _ hg.snd (fun x => (hB x).2)).congr
      (ae_of_all _ fun x => congrArg (fun y => r x i*y.2) (hGE x))⟩
  have he₁ : (∫ w, ∫ x,E₁ (w,x) ∂σ ∂μ) =
      ∫ w, ∑ i,∫ x,r x i*(movingTimeEnergyValue τ A W B.scale h s (Real.exp w) x.val (e i x)).1 ∂σ ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    exact integral_finsetSum _ fun i _ => (hFspace w hw i).1
  have he₂ : (∫ w, ∫ x,E₂ (w,x) ∂σ ∂μ) =
      ∫ w, ∑ i,∫ x,r x i*(movingTimeEnergyValue τ A W B.scale h s (Real.exp w) x.val (e i x)).2 ∂σ ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    exact integral_finsetSum _ fun i _ => (hFspace w hw i).2
  rw [he₁,he₂]
  exact hTot

end YauGap.Moving
