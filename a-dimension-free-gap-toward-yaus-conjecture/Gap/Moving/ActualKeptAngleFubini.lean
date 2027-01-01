module

public import Gap.Moving.ActualAverageBivectorAngle
public import Gap.Moving.WeakScoreUniformBound
public import Gap.Moving.ActualTimeEnergySplit

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace TensorProduct ENNReal YauGap.Moving

namespace YauGap.Moving

open YauGap.Heat YauGap.Comparison YauGap.Geometry

abbrev PhysicalSphere (n : ℕ) := {x : Amb n | ‖x‖ = Real.sqrt n}

/-- The true weighted average of the fixed-line exterior angle at the
same receiving point, as a function of the physical heat time. -/
def sampledMovingAngle {n : ℕ} {ι : Type*} [Fintype ι] (τ : Measure (Amb n))
    (A : Amb n → End n) (W : Amb n → ℝ) (r : PhysicalSphere n → ι → ℝ)
    (ν : PhysicalSphere n → ι → Amb n) (l : ℝ) (x : PhysicalSphere n) : ℝ :=
  ∑ i, r x i*weakMovingHeatedAngle n τ A W l x.val (sphereBivector n x.val (ν x i))

set_option maxHeartbeats 3000000 in
/-- Tonelli/Fubini for the kept angular score over the actual normal
law. Its spatial measure is precisely the quartic obstacle trace. -/
theorem actual_kept_angle_fubini {n : ℕ} {ι : Type*} [Fintype ι]
    {ρ W F : Amb n → ℝ} {A : Amb n → End n} {hn : 0 < n} {pair : SmoothPair ρ A}
    {s ε b M c C T : ℝ} (B : Band hn pair s ε b M c C T)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (ht₁ : t ≤ 1)
    (hW : Charge W) (hWL : W =ᵐ[weighted ρ] obstacleWeight b (weightedH2Value B.p B.u))
    (hF : Charge F) (r : PhysicalSphere n → ι → ℝ) (ν : PhysicalSphere n → ι → Amb n)
    (hrm : ∀ i, Measurable (r · i)) (hνm : ∀ i, Measurable (ν · i))
    (hr : ∀ x, (∀ i, 0 ≤ r x i) ∧ ∑ i,r x i = 1)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val,ν x i⟫_ℝ = 0)
    (hB : ∀ x, ∑ i,r x i • rankOne ℝ (ν x i) (ν x i) = complement A x.val) :
    let σ := B.law.comap (Subtype.val : PhysicalSphere n → Amb n)
    let τ := weighted ρ
    let W₀ := obstacleWeight b (weightedH2Value B.p B.u)
    let I l := RoundNormal.angularIHat n hn ρ A l ((W*F) ∘ radial n) (W ∘ radial n)
    let L := cutoffTime t
    IntegrableOn (fun l => movingHeatTimeDensity t l*I l) (Ioc t L) ∧
    (∫ l in Ioc t L,movingHeatTimeDensity t l*I l) =
      ∫ x : PhysicalSphere n,F x.val*(∑ i,r x i*(∫ l in Ioc t L,movingHeatTimeDensity t l*
        weakMovingHeatedAngle n τ A W₀ l x.val (sphereBivector n x.val (ν x i)))) ∂σ := by
  let S := PhysicalSphere n
  let τ := weighted ρ
  let σ := B.law.comap (Subtype.val : S → Amb n)
  let L := cutoffTime t
  let P := fun l => movingHeatTimeDensity t l
  let J := fun l x => sampledMovingAngle τ A W r ν l x
  let U := fun (z : ℝ × S) => P z.1*F z.2.val*J z.1 z.2
  let : IsFiniteMeasure B.law := B.finite
  have hm : MeasurableSet ({x : Amb n | ‖x‖ = Real.sqrt n}) :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  let : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := movingTensorMeasurableSpace n
  let : BorelSpace (Amb n ⊗[ℝ] Amb n) := movingTensorBorelSpace n
  have hMap : σ.map (Subtype.val : S → Amb n) = B.law :=
    (map_comap_subtypeVal hm B.law).trans
      (Measure.restrict_eq_self_of_ae_mem (obstacleMeasure_support B.p pair B.u b))
  let : IsFiniteMeasure σ := ⟨by
    rw [← show σ.map (Subtype.val : S → Amb n) univ = σ univ from by
      rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ,preimage_univ],hMap]
    exact measure_lt_top _ _⟩
  let μ := (volume : Measure ℝ).restrict (Ioc t L)
  let : IsFiniteMeasure μ := ⟨by simp only [μ,Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hborel (i : ι) : Measurable (fun x : S => sphereBivector n x.val (ν x i)) := by
    have hBv : Continuous (fun y : Amb n × Amb n => sphereBivector n y.1 y.2) :=
      sphereBivector_continuous continuous_fst continuous_snd
    have harg : Measurable (fun x : S => (x.val,ν x i)) := measurable_subtypeVal.prodMk (hνm i)
    have h := hBv.measurable.comp harg
    exact h
  obtain ⟨hmS,_,_,_⟩ := weak_moving_scores_measurable hn pair hW.meas.aemeasurable
  have hmJ : Measurable (Function.uncurry J) := by
    apply Finset.measurable_sum
    intro i _
    have hmE : Measurable (fun z : ℝ × S =>
        (z.1,z.2.val,sphereBivector n z.2.val (ν z.2 i))) :=
      measurable_fst.prodMk ((measurable_subtypeVal.comp measurable_snd).prodMk
        ((hborel i).comp measurable_snd))
    exact ((hrm i).comp measurable_snd).mul (hmS.comp hmE)
  have hmP : Measurable P := by unfold P movingHeatTimeDensity; fun_prop
  have hmF : Measurable (fun x : S => F x.val) := hF.meas.comp measurable_subtypeVal
  have hmU : Measurable U := ((hmP.comp measurable_fst).mul (hmF.comp measurable_snd)).mul hmJ
  obtain ⟨R,hR⟩ := hW.bdd
  obtain ⟨D,hD⟩ := hF.bdd
  obtain ⟨K,hK,hBound⟩ := weak_scores_uniform_bound hn pair ht.1 hW.meas.aemeasurable (le_max_left 0 R)
    (pair.2.2.1.2.1.mono fun x hx => (hR x hx).trans (le_max_right 0 R))
  have ht₀ : 0 < t := ht.1
  have hp (l : ℝ) (hl : l ∈ Ioc t L) : ‖P l‖ ≤ 96/t := by
    have hl₀ : 0 < l := ht₀.trans hl.1
    unfold P movingHeatTimeDensity
    rw [Real.norm_of_nonneg (by positivity),div_le_div_iff₀ (pow_pos hl₀ _) ht₀,mul_assoc,← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀.le hl.1.le _) (by norm_num)
  have hmB : ∀ᵐ z ∂μ.prod σ, ‖U z‖ ≤ (96/t)*max 0 D*K := by
    have hl : ∀ᵐ z ∂μ.prod σ, z.1 ∈ Ioc t L :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := σ)).ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hl] with z hz
    have hJ : ‖J z.1 z.2‖ ≤ K := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ i,r z.2 i*K := Finset.sum_le_sum fun i _ => by
          rw [norm_mul,Real.norm_of_nonneg ((hr z.2).1 i)]
          exact mul_le_mul_of_nonneg_left ((hBound z.1 ⟨hz.1.le,hz.2⟩ z.2.val z.2.2).1 _
            (norm_sphereBivector hn z.2.2 (hν z.2 i).1 (hν z.2 i).2)) ((hr z.2).1 i)
        _ = K := by rw [← Finset.sum_mul,(hr z.2).2,one_mul]
    have hP := hp z.1 hz
    unfold U
    rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul hP ((hD z.2.val z.2.2).trans (le_max_right _ _))
      (norm_nonneg _) (by positivity)) hJ (norm_nonneg _) (by positivity)
  have hU : Integrable U (μ.prod σ) := Integrable.of_bound hmU.aestronglyMeasurable _ hmB
  let I l := RoundNormal.angularIHat n hn ρ A l ((W*F) ∘ radial n) (W ∘ radial n)
  have hSlice (l : ℝ) (hl : l ∈ Ioc t L) :
      (∫ x : S,U (l,x) ∂σ) = P l*I l := by
    let j := sampledWeakBivectorAngle τ A W r ν l
    have hE (x : S) : j x.val = J l x := by
      unfold j sampledWeakBivectorAngle
      have hx : ‖x.val‖ = Real.sqrt n := x.2
      rw [dite_eq_left hx]
      rfl
    have hJm : Measurable (fun x : S => J l x) :=
      hmJ.comp (measurable_const.prodMk measurable_id)
    have hj : Measurable j := by
      have he := (MeasurableEmbedding.subtypeVal hm).measurable_extend hJm
        (measurable_const (a := (0:ℝ)))
      -- The outside value is zero and the inside value is the fixed-line sample.
      convert he using 1
      funext x
      by_cases hx : x ∈ S
      · have hxs : ‖x‖ = Real.sqrt n := hx
        rw [Subtype.val_injective.extend_apply (J l) (fun _ => 0) ⟨x,hx⟩]
        exact hE ⟨x,hxs⟩
      · have hxs : ¬‖x‖ = Real.sqrt n := hx
        rw [extend_apply' _ _ _ (by rintro ⟨z,hz⟩; exact hx (hz ▸ z.2))]
        unfold j sampledWeakBivectorAngle
        rw [dite_eq_right hxs]
    have hSF : Measurable (fun x : Amb n => F x*j x) := hF.meas.mul hj
    have hLaw : B.law = τ.withDensity (fun x => ENNReal.ofReal (W x)) :=
      (withDensity_congr_ae (hWL.mono fun x hx => congrArg ENNReal.ofReal hx)).symm
    have hEq : (∫ x : S,F x.val*J l x ∂σ) = I l := by
      have hQ : (∫ x : S,F x.val*J l x ∂σ) = ∫ x,F x*j x ∂B.law := by
        rw [← hMap,integral_map measurable_subtypeVal.aemeasurable hSF.aestronglyMeasurable]
        exact integral_congr_ae (ae_of_all _ fun x => by change _ = (F x.val*j x.val); rw [hE])
      rw [hQ,hLaw,integral_withDensity_eq_integral_toReal_smul hW.meas.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      unfold I
      rw [actual_bivector_angle_eq_sampled hn B.p pair (ht.1.trans hl.1) (hW.mul hF) hW r ν
        (fun x => ⟨(hr x).2,hB x⟩)]
      apply integral_congr_ae
      filter_upwards [pair.2.2.1.2.1] with x hx
      rw [ENNReal.toReal_ofReal (hW.pos _ hx),smul_eq_mul]
      change W x*(F x*j x) = (W x*F x)*j x
      exact (mul_assoc _ _ _).symm
    rw [← hEq,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => mul_assoc _ _ _)
  have hSliceAE : (fun l => ∫ x : S,U (l,x) ∂σ) =ᵐ[μ] (fun l => P l*I l) :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono hSlice
  have hJint : IntegrableOn (fun l => P l*I l) (Ioc t L) :=
    hU.integral_prod_left.congr hSliceAE
  refine ⟨hJint,?_⟩
  calc
    _ = ∫ l, (∫ x : S,U (l,x) ∂σ) ∂μ := integral_congr_ae hSliceAE.symm
    _ = ∫ x : S,(∫ l,U (l,x) ∂μ) ∂σ := integral_integral_swap hU
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      unfold U J sampledMovingAngle
      have hi (i : ι) : Integrable (fun l => P l*
          weakMovingHeatedAngle n τ A W l x.val (sphereBivector n x.val (ν x i))) μ := by
        have hs : Measurable (fun l => weakMovingHeatedAngle n τ A W l x.val
            (sphereBivector n x.val (ν x i))) :=
          hmS.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
        apply Integrable.of_bound (hmP.mul hs).aestronglyMeasurable ((96/t)*K)
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with l hl
        have hP := hp l hl
        change ‖P l*weakMovingHeatedAngle n τ A W l x.val (sphereBivector n x.val (ν x i))‖ ≤ _
        rw [norm_mul]
        apply mul_le_mul hP _ (norm_nonneg _) (by positivity)
        exact (hBound l ⟨hl.1.le,hl.2⟩ x.val x.2).1 _
          (norm_sphereBivector hn x.2 (hν x i).1 (hν x i).2)
      have hD : (fun l => P l*F x.val*(∑ i,r x i*
          weakMovingHeatedAngle n τ A W l x.val (sphereBivector n x.val (ν x i)))) =
          fun l => F x.val*(∑ i,r x i*(P l*
            weakMovingHeatedAngle n τ A W l x.val (sphereBivector n x.val (ν x i)))) := by
        funext l
        rw [Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      dsimp only [Prod.fst,Prod.snd]
      rw [hD,integral_const_mul,integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun l => by
        change P l*weakMovingHeatedAngle n τ A W l x.val (sphereBivector n x.val (ν x i)) =
          P l*weakMovingHeatedAngle n τ A (obstacleWeight b (weightedH2Value B.p B.u)) l x.val
            (sphereBivector n x.val (ν x i))
        rw [weakMovingHeatedAngle_congr_ae hWL]

end YauGap.Moving
