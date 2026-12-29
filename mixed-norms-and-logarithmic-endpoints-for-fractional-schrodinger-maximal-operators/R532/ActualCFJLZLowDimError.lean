module
public import R532.ActualCFJLZLowDimDecomposition

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff

theorem cfjlzSmallFrequency_evolution (o:Plane)(T:BetaFrequencyTree)(h:ℝ→ℂ){W:ℝ}(hW:0<W)
    (V ω₀:ℝ)(φ:ℝ→ℝ)(hφ:Measurable φ)(m:ℝ→ℂ)(hm:Continuous m)
    (D:Finset FrequencyNode)(P:FrequencyNode)(z₀ z:Plane):
    actualPhaseEvolution φ (cfjlzSmallFrequency o T h W V ω₀ φ D P z₀) m z=
      ∑i∈cfjlzFreeKeys T D P,∑l∈cfjlzRetainedAt o T W V ω₀ φ i z₀,
        actualPhaseEvolution φ (cfjlzTubeFrequency T h W i l) m z:=by
  let F:=cfjlzFreeKeys T D P
  let L:=fun i=>cfjlzRetainedAt o T W V ω₀ φ i z₀
  let f:=fun i l ξ=>m ξ*physicalPhaseDensity φ (cfjlzTubeFrequency T h W i l) z ξ
  have hI:∀i l,Integrable (f i l):=by
    intro i l
    let g:=fun ξ=>m ξ*cfjlzTubeFrequency T h W i l ξ
    have hG:Continuous g:=hm.mul (cfjlzTubeFrequency_smooth T h W i l).continuous
    have hS:HasCompactSupport g:=HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun ξ hx=>cfjlzTubeFrequency_support T h W i l (fun he=>hx (by simp [g,he])))
    have hInt:Integrable g:=hG.integrable_of_hasCompactSupport hS
    have hM:Measurable (fun ξ:ℝ=>Complex.exp (Complex.I*((z.1*ξ+z.2*φ ξ:ℝ):ℂ))):=by fun_prop
    have H:Integrable (fun ξ=>Complex.exp (Complex.I*((z.1*ξ+z.2*φ ξ:ℝ):ℂ))*g ξ):=
      Integrable.bdd_mul hInt hM.aestronglyMeasurable (c:=1) (ae_of_all _ (fun ξ=>by rw [Complex.norm_exp];simp [Complex.mul_re]))
    have he:f i l=fun ξ=>Complex.exp (Complex.I*((z.1*ξ+z.2*φ ξ:ℝ):ℂ))*g ξ/(2*(Real.pi:ℂ)):=by
      funext ξ;unfold f g physicalPhaseDensity;ring
    rw [he]
    exact H.div_const _
  have hEq:∀ξ,m ξ*physicalPhaseDensity φ (cfjlzSmallFrequency o T h W V ω₀ φ D P z₀) z ξ=
      ∑i∈F,∑l∈L i,f i l ξ:=by
    intro ξ
    unfold physicalPhaseDensity cfjlzSmallFrequency f
    rw [Finset.mul_sum,Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum,Finset.sum_div,Finset.mul_sum]
    rfl
  unfold actualPhaseEvolution
  simp_rw [hEq,integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun l _=>hI i l))]
  rw [Finset.sum_congr rfl (fun i _=>integral_finsetSum _ (fun l _=>hI i l))]

theorem cfjlzKeyMultiplier_evolution (T:BetaFrequencyTree)(F:Finset ℕ)(φ:ℝ→ℝ)(h:ℝ→ℂ)(hφ:Measurable φ)
    (hh:Measurable h)(hInt:Integrable h)(m:ℝ→ℂ)(hm:Measurable m)(B:ℝ)(hB:0≤B)
    (hb:∀ξ,‖m ξ‖≤B)(z:Plane):
    actualPhaseEvolution φ h (fun ξ=>m ξ*(cfjlzKeyMultiplier T F ξ:ℂ)) z=
      ∑i∈F,actualPhaseEvolution φ (fun ξ=>(cfjlzPartition (T.H*(ξ-T.freq i)):ℂ)*h ξ) m z:=by
  have hI:∀i,Integrable (fun ξ=>m ξ*physicalPhaseDensity φ (fun ξ=>(cfjlzPartition (T.H*(ξ-T.freq i)):ℂ)*h ξ) z ξ):=by
    intro i
    have H:=cfjlzKeyMultiplier_integrable T {i} φ h hφ hh hInt m hm B hB hb z
    have he:(fun ξ=>m ξ*physicalPhaseDensity φ (fun ξ=>(cfjlzPartition (T.H*(ξ-T.freq i)):ℂ)*h ξ) z ξ)=
      (fun ξ=>m ξ*(cfjlzKeyMultiplier T {i} ξ:ℂ)*physicalPhaseDensity φ h z ξ):=by
      funext ξ
      unfold physicalPhaseDensity cfjlzKeyMultiplier
      rw [Finset.sum_singleton]
      ring
    rwa [←he] at H
  unfold actualPhaseEvolution
  rw [←integral_finsetSum _ (fun i _=>hI i)]
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  unfold cfjlzKeyMultiplier physicalPhaseDensity
  dsimp only
  rw [Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem cfjlzHeavyIntersection_budget:
    ∃C:ℝ,0<C∧∀(T:BetaFrequencyTree)(D:Finset FrequencyNode)(hD:∀I∈D,T.validNode I)
      (P:FrequencyNode)(hP:T.validNode P)(φ:ℝ→ℝ)(h:ℝ→ℂ)(hφ:Measurable φ)(hh:Measurable h)
      (hLp:MemLp h 2 volume)(B:ℝ)(hB:0≤B)(hEn:(∫ξ,‖h ξ‖^2)≤B^2)
      (m:ℝ→ℂ)(hm:ContDiff ℝ 1 m)(A:ℝ)(hA:0≤A)(hm0:∀ξ,‖m ξ‖≤A)
      (hI:Integrable (deriv m))(hI1:(∫ξ,‖deriv m ξ‖)≤A)(z:Plane),
      ‖∑I∈maximalFrequencyRecords T D,actualPhaseEvolution φ h (fun ξ=>m ξ*(treeIntersectionMultiplier T I P ξ:ℂ)) z‖≤
        C*A*(∑I∈D.filter (fun I=>(T.nodeInterval I∩T.nodeInterval P).Nonempty),T.intervalScore φ h I z):=by
  obtain ⟨C,hC,hStieltjes⟩:=actual_tree_stieltjes_uniform
  refine ⟨C,hC,?_⟩
  intro T D hD P hP φ h hφ hh hLp B hB hEn m hm A hA hm0 hI hI1 z
  let F:=maximalFrequencyRecords T D
  let G:=F.filter (fun I=>(T.nodeInterval I∩T.nodeInterval P).Nonempty)
  let f:=fun I=>actualPhaseEvolution φ h (fun ξ=>m ξ*(treeIntersectionMultiplier T I P ξ:ℂ)) z
  have he:∑I∈F,f I=∑I∈G,f I:=by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro I hi hg
    have H:¬(T.nodeInterval I∩T.nodeInterval P).Nonempty:=fun H=>hg (Finset.mem_filter.mpr ⟨hi,H⟩)
    have hE:treeIntersectionMultiplier T I P=0:=by
      funext ξ
      unfold treeIntersectionMultiplier
      apply Finset.sum_eq_zero
      intro i hi
      exact (H ⟨T.freq i,(Finset.mem_filter.mp hi).2⟩).elim
    simp [f,hE,actualPhaseEvolution]
  change ‖∑I∈F,f I‖≤_
  rw [he]
  calc
    _≤∑I∈G,‖f I‖:=norm_sum_le _ _
    _≤∑I∈G,C*A*T.intervalScore φ h I z:=Finset.sum_le_sum (fun I hi=>
      hStieltjes T I P (hD I (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1) hP φ h hφ hh hLp B hB hEn m hm A hA hm0 hI hI1 z)
    _=C*A*∑I∈G,T.intervalScore φ h I z:=by rw [Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (fun I hi=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1,
        (Finset.mem_filter.mp hi).2⟩) (fun _ _ _=>ENNReal.toReal_nonneg)) (mul_nonneg hC.le hA)

end R532.CFJLZSelection
