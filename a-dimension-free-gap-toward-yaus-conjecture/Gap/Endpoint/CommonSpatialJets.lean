module

public import Gap.Endpoint.ActualCommonOverlap
public import Gap.Moving.MovingHeatJets

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Moving Selection Heat Recovery
open scoped Topology ENNReal ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

theorem commonObstacle_weight_bounds (O : CommonObstacle hn p h s) (hs : 0 ≤ s) :
    ∀ᵐ y ∂weighted ρ, weightedH2Value p O.u y ≤ O.M := by
  filter_upwards [obstacle_solution_below hn p h hs O.ε_pos.le O.obstacle_eq,O.source_bound] with y hy hz
  exact hy.trans ((le_abs_self _).trans hz)

theorem commonObstacle_absolute_bounds (O : CommonObstacle hn p h s) :
    ∀ᵐ y ∂weighted ρ, |weightedH2Value p O.q| y ≤ O.M := by
  filter_upwards [O.source_bound,Lp.coeFn_abs (weightedH2Value p O.q)] with y hy hz
  exact hz.trans_le hy

/-- The common moving source represented in the physical Hilbert space. -/
def CommonObstacle.heatSource (O : CommonObstacle hn p h s) (hs : 0 ≤ s) (r : ℝ) : Lp ℝ 2 (weighted ρ) :=
  (obstacleWeight_memLp p h O.u O.b O.M (commonObstacle_weight_bounds O hs)).toLp O.weight +
    auxiliaryQuarticLp hn p h (pow_pos O.ε_pos 2) (abs_nonneg (weightedH2Value p O.q))
      (commonObstacle_absolute_bounds O) (commonAuxiliaryCorrectionCoeff O.ε) r

/-- The `L²` representative gives the same pointwise heat-kernel pairing
as the physical weak obstacle plus its positive evolving correction. -/
theorem CommonObstacle.heatSource_ae (O : CommonObstacle hn p h s) (hs : 0 ≤ s) (r : ℝ) :
    ⇑(O.heatSource hs r) =ᵐ[weighted ρ]
      O.weight+auxiliaryQuartic (commonAuxiliaryCorrectionCoeff O.ε) r p (O.auxiliary r) := by
  let f := |weightedH2Value p O.q|
  let W := (obstacleWeight_memLp p h O.u O.b O.M (commonObstacle_weight_bounds O hs)).toLp O.weight
  let R := auxiliaryQuarticLp hn p h (pow_pos O.ε_pos 2) (abs_nonneg (weightedH2Value p O.q))
    (commonObstacle_absolute_bounds O) (commonAuxiliaryCorrectionCoeff O.ε) r
  have hW : W =ᵐ[weighted ρ] O.weight :=
    (obstacleWeight_memLp p h O.u O.b O.M (commonObstacle_weight_bounds O hs)).coeFn_toLp
  have hR := auxiliaryQuarticLp_ae hn p h (pow_pos O.ε_pos 2) (abs_nonneg (weightedH2Value p O.q))
    (commonObstacle_absolute_bounds O) (commonAuxiliaryCorrectionCoeff O.ε) r
  change ⇑(W+R) =ᵐ[weighted ρ] _
  filter_upwards [Lp.coeFn_add W R,hW,hR] with y hy hw hr
  rw [hy,Pi.add_apply,Pi.add_apply,hw,hr]
  rfl

/-- Spatial jets of the actual common source in (M:6), jointly on compact
positive intervals that stay within its common upper time. -/
theorem CommonPhysicalSources.spatial_jets (S : CommonPhysicalSources hn p h s ι) (hs : 0 ≤ s)
    {t : ℝ} (ht : 0 < t) :
    let D := (univ : Set (Amb n)) ×ˢ Icc t S.U
    (∀ l ∈ Icc t S.U, ContDiff ℝ ∞ (S.density l)) ∧
      ContinuousOn (fun z : Amb n × ℝ => S.density z.2 z.1) D ∧
      ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (S.density z.2) z.1) D ∧
      ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (gradS (S.density z.2)) z.1) D := by
  let F := fun r => ∑ i ∈ S.indices, S.c i • (S.component i).heatSource hs r
  let P := fun r x => stressHeatApply (weighted ρ) (F r) r x
  have hEq (r : ℝ) (hr : r ∈ Icc t S.U) : P r = S.density r := by
    funext x
    rw [S.density_eq_stressHeat hs ⟨ht.trans_le hr.1,hr.2⟩]
    have hAe (i : ι) (hi : i ∈ S.indices) :
        ⇑(S.c i • (S.component i).heatSource hs r) =ᵐ[weighted ρ] fun y =>
          S.c i*((S.component i).weight y + auxiliaryQuartic
            (commonAuxiliaryCorrectionCoeff (S.component i).ε) r p ((S.component i).auxiliary r) y) := by
      filter_upwards [Lp.coeFn_smul (S.c i) ((S.component i).heatSource hs r),(S.component i).heatSource_ae hs r]
        with y hy hz
      rw [hy,Pi.smul_apply,smul_eq_mul,hz]
      rfl
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_fun_finsetSum S.indices (fun i => S.c i • (S.component i).heatSource hs r),
      S.indices.eventually_all.mpr hAe] with y hy hz
    change kernel n r x y * F r y = kernel n r x y * (S.weight y + S.correction r y)
    congr 1
    change F r y = (∑ i ∈ S.indices, S.c i*(S.component i).weight y) +
      (∑ i ∈ S.indices, S.c i*auxiliaryQuartic (commonAuxiliaryCorrectionCoeff (S.component i).ε) r p
        ((S.component i).auxiliary r) y)
    rw [hy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by
      rw [hz i hi]
      ring
  have hFc : ContinuousOn F (Icc t S.U) := by
    apply continuousOn_finsetSum
    intro i hi
    have hO : ContinuousOn ((S.component i).heatSource hs) (Icc t S.U) := by
      intro r hr
      let O := S.component i
      have hr₀ := ht.trans_le hr.1
      have hrU := hr.2.trans (S.within_times i hi)
      have hθ : 0 < O.ε^2-2*r := by linarith only [hr₀,hrU]
      obtain ⟨d,hd,_⟩ := auxiliaryQuarticLp_hasDerivAt hn p h (pow_pos O.ε_pos 2) O.M_nonneg
        (abs_nonneg (weightedH2Value p O.q)) (commonObstacle_absolute_bounds O)
        (commonAuxiliaryCorrectionCoeff O.ε) hr₀ hθ
      exact (hd.const_add _).continuousAt.continuousWithinAt
    exact hO.const_smul (S.c i)
  have hJ := moving_heat_spatial_jets hn h ht hFc
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  refine ⟨?_,?_,?_,?_⟩
  · intro r hr
    rw [← hEq r hr]
    exact stressHeatApply_smooth hn h (ht.trans_le hr.1) ((Lp.memLp (F r)).integrable (by norm_num))
  · exact hJ.1.congr (fun z hz => congrFun (hEq z.2 hz.2).symm _)
  · exact hJ.2.1.congr (fun z hz => by rw [← hEq z.2 hz.2])
  · exact hJ.2.2.congr (fun z hz => by rw [← hEq z.2 hz.2])

/-- The exact common raw heat field is jointly measurable, including all
positive times along its full upper endpoint. -/
theorem CommonPhysicalSources.density_joint_measurable (S : CommonPhysicalSources hn p h s ι)
    (hs : 0 ≤ s) : Measurable (Function.uncurry S.density) := by
  classical
  let f := fun z : Amb n × ℝ => S.density z.2 z.1
  let D := (univ : Set (Amb n)) ×ˢ Ioc 0 S.U
  let G (j : ℕ) := (univ : Set (Amb n)) ×ˢ Icc (1/((j : ℝ)+1)) S.U
  have hCover (z : Amb n × ℝ) (hz : z ∈ D) : ∃ j : ℕ, z ∈ G j := by
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt (mem_Ioc.mp hz.2).1
    exact ⟨j,mem_univ _,hj.le,hz.2.2⟩
  have hSmall (j : ℕ) : MeasurableSet (G j) := MeasurableSet.univ.prod measurableSet_Icc
  have hD : MeasurableSet D := MeasurableSet.univ.prod measurableSet_Ioc
  have hF : Measurable f := by
    intro B hB
    have hUnion : f ⁻¹' B = (⋃ j : ℕ, G j ∩ f ⁻¹' B) ∪
        (if (0 : ℝ) ∈ B then Dᶜ else ∅) := by
      ext z
      constructor
      · intro hz
        by_cases hdz : z ∈ D
        · obtain ⟨j,hj⟩ := hCover z hdz
          exact Or.inl (mem_iUnion.mpr ⟨j,hj,hz⟩)
        · have hz₁ : z.2 ∉ Ioc 0 S.U := fun hz₂ => hdz ⟨mem_univ _,hz₂⟩
          have hfz : f z = 0 := ite_eq_right hz₁
          have h0 : (0 : ℝ) ∈ B := by change f z ∈ B at hz; rwa [hfz] at hz
          exact Or.inr (by rw [ite_eq_left h0]; exact hdz)
      · rintro (hZ|hZ)
        · obtain ⟨j,hj⟩ := mem_iUnion.mp hZ
          exact hj.2
        · by_cases h0 : (0 : ℝ) ∈ B
          · rw [ite_eq_left h0] at hZ
            have hfz : f z = 0 := ite_eq_right (fun hz => hZ ⟨mem_univ _,hz⟩)
            change f z ∈ B
            rwa [hfz]
          · rw [ite_eq_right h0] at hZ
            exact hZ.elim
    rw [hUnion]
    apply MeasurableSet.union
    · apply MeasurableSet.iUnion
      intro j
      have hC : ContinuousOn f (G j) :=
        (S.spatial_jets hs (t := 1/((j : ℝ)+1)) (by positivity)).2.1
      have hM : Measurable ((G j).piecewise f (fun _ => 0)) :=
        hC.measurable_piecewise continuous_const.continuousOn (hSmall j)
      have hEq : G j ∩ f ⁻¹' B = G j ∩ ((G j).piecewise f (fun _ => 0)) ⁻¹' B := by
        ext z
        change (z ∈ G j ∧ f z ∈ B) ↔ (z ∈ G j ∧ ((G j).piecewise f (fun _ => 0)) z ∈ B)
        by_cases hz : z ∈ G j
        · rw [piecewise_eq_of_mem _ _ _ hz]
        · simp only [hz,false_and]
      rw [hEq]
      exact (hSmall j).inter (hM hB)
    · split
      · exact hD.compl
      · exact MeasurableSet.empty
  exact hF.comp measurable_swap

/-- The actual averaged common strip is jointly measurable. The moving
lower integration endpoint is implemented by a measurable indicator. -/
theorem CommonPhysicalSources.scale_joint_measurable (S : CommonPhysicalSources hn p h s ι)
    (hs : 0 ≤ s) : Measurable (Function.uncurry S.scale) := by
  let m := fun z : ℝ × Amb n => saturatedScale s S.U heatCutoff S.density z.1 z.2
  have hCeil : Measurable (scaleCeiling s) := measurable_const.div (measurable_id.pow_const _)
  have hCeil' := hCeil.comp (measurable_fst : Measurable (Prod.fst : ℝ × Amb n → ℝ))
  have hm : Measurable m := by
    refine Measurable.ite (measurableSet_le measurable_fst measurable_const) ?_ hCeil'
    exact hCeil'.mul (heatCutoff_smooth.continuous.measurable.comp
      ((measurable_fst.mul (S.density_joint_measurable hs)).div hCeil'))
  let E := {z : (ℝ × Amb n) × ℝ | z.1.1 < z.2}
  let g := E.indicator (fun z : (ℝ × Amb n) × ℝ => m (z.2,z.1.2)/z.2^97)
  have hE : MeasurableSet E := measurableSet_lt measurable_fst.fst measurable_snd
  have hG : Measurable g := ((hm.comp (measurable_snd.prodMk measurable_fst.snd)).div
    (measurable_snd.pow_const _)).indicator hE
  have hI : Measurable (fun z : ℝ × Amb n => ∫ l, g (z,l)) :=
    hG.stronglyMeasurable.integral_prod_right'.measurable
  have hEq (z : ℝ × Amb n) : (∫ l, g (z,l)) = ∫ l in Ioi z.1, m (l,z.2)/l^97 := by
    rw [← integral_indicator (measurableSet_Ioi : MeasurableSet (Ioi z.1))]
    exact integral_congr_ae (Eventually.of_forall fun l => by
      change g (z,l) = (Ioi z.1).indicator (fun l => m (l,z.2)/l^97) l
      by_cases hl : z.1 < l
      · rw [show g (z,l) = m (l,z.2)/l^97 from indicator_of_mem hl _,indicator_of_mem hl]
      · rw [show g (z,l) = 0 from indicator_of_notMem hl _,indicator_of_notMem hl])
  change Measurable (fun z : ℝ × Amb n => 96*z.1^96 * (∫ l in Ioi z.1, m (l,z.2)/l^97))
  simp_rw [← hEq]
  exact (measurable_const.mul (measurable_fst.pow_const _)).mul hI

end YauGap.Endpoint
