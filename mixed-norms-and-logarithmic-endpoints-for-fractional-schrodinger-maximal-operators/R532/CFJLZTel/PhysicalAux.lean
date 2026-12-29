module
public import R532.CFJLZTel.Pointwise
public import R532.ActualCFJLZD32MeasureReceiver
public import R532.ActualCFJLZFreePieceSelection
public import R532.ActualCFJLZLowDimIntegral

@[expose] public section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory FourierTransform R532.Decoupling
open scoped Classical BigOperators Topology ENNReal NNReal ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

theorem tel_l1_frequency_bound (h:ℝ → ℂ)(hLp:MemLp h 2 volume)
    (hEn:(∫ξ,‖h ξ‖^2)≤1) {a:ℝ}(ha:a≤2)
    (hSupp:∀ᵐξ∂volume,ξ∈Icc (-a) a∨h ξ=0):
    (∫ξ,‖h ξ‖)≤5:=by
  let E:Set ℝ:=Icc (-2) 2
  have hInt:=compact_frequency_integrable h hLp hSupp
  have hSquare:Integrable (fun ξ=>‖h ξ‖^2):=by
    exact hLp.integrable_norm_pow (by norm_num)
  have hEq:E.indicator (fun ξ=>‖h ξ‖)=ᵐ[volume](fun ξ=>‖h ξ‖):=by
    filter_upwards [hSupp] with ξ hx
    rcases hx with hx|hx
    · have hE:ξ∈E:=⟨by linarith [hx.1],hx.2.trans ha⟩
      simp [hE]
    · simp [hx]
  rw [←integral_congr_ae hEq,integral_indicator (show MeasurableSet E from measurableSet_Icc)]
  calc
    _≤∫ξ in E,‖h ξ‖^2+1:=by
      apply integral_mono hInt.norm.integrableOn (hSquare.integrableOn.add (by
        letI:IsFiniteMeasure (volume.restrict E):=⟨by simp [E]⟩
        exact integrable_const 1))
      intro ξ
      change ‖h ξ‖≤‖h ξ‖^2+1
      nlinarith [sq_nonneg (‖h ξ‖-1)]
    _=(∫ξ in E,‖h ξ‖^2)+(∫ξ in E,(1:ℝ)):=by
      rw [integral_add hSquare.integrableOn (by letI:IsFiniteMeasure (volume.restrict E):=⟨by simp [E]⟩;exact integrable_const 1)]
    _≤1+4:=by
      apply add_le_add
      · exact (setIntegral_le_integral hSquare (ae_of_all _ (fun ξ=>sq_nonneg _))).trans hEn
      · norm_num [E,Measure.real,Real.volume_Icc]
    _=_:=by norm_num

theorem tel_interval_rawBound (T:BetaFrequencyTree)(I:FrequencyNode)(hI:T.validNode I)
    (φ:ℝ → ℝ)(h:ℝ → ℂ)(hInt:Integrable h)(hL1:(∫ξ,‖h ξ‖)≤5)(z:Plane):
    ‖actualPhaseEvolution φ h (fun ξ=>(treePartitionMultiplier T I ξ:ℂ)) z‖≤5/(2*Real.pi):=by
  unfold actualPhaseEvolution
  calc
    _≤∫ξ,‖(treePartitionMultiplier T I ξ:ℂ)*physicalPhaseDensity φ h z ξ‖:=norm_integral_le_integral_norm _
    _≤∫ξ,‖h ξ‖/(2*Real.pi):=by
      apply integral_mono_of_nonneg (ae_of_all _ (fun ξ=>norm_nonneg _)) (hInt.norm.div_const _)
      exact ae_of_all _ (fun ξ=>by
        change ‖(treePartitionMultiplier T I ξ:ℂ)*physicalPhaseDensity φ h z ξ‖≤‖h ξ‖/(2*Real.pi)
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (treePartitionMultiplier_range T I hI ξ).1,
          physicalPhaseDensity_norm]
        exact mul_le_of_le_one_left (div_nonneg (norm_nonneg _) (by positivity)) (treePartitionMultiplier_range T I hI ξ).2)
    _≤_:=by rw [integral_div];exact div_le_div_of_nonneg_right hL1 (by positivity)

theorem tel_intersection_multiplier (T:BetaFrequencyTree){P I:FrequencyNode}
    (hP:T.validNode P)(hI:T.validNode I)(hMeet:(T.nodeInterval I∩T.nodeInterval P).Nonempty):
    treeIntersectionMultiplier T I P=
      if T.ancestor I P then treePartitionMultiplier T I else treePartitionMultiplier T P:=by
  by_cases ha:T.ancestor I P
  · rw [if_pos ha]
    funext ξ
    unfold treeIntersectionMultiplier treePartitionMultiplier
    apply Finset.sum_congr _ (fun _ _=>rfl)
    ext j
    simp only [Finset.mem_filter,Set.mem_inter_iff]
    exact ⟨fun H=>⟨H.1,H.2.1⟩,fun H=>⟨H.1,H.2,T.ancestor_interval ha hP.1 H.2⟩⟩
  · rw [if_neg ha]
    have hb:T.ancestor P I:=by
      rcases T.node_laminar hI.1 hP.1 with h|h|h
      · exact (ha h).elim
      · exact h
      · obtain ⟨x,hx⟩:=hMeet
        exact (Set.disjoint_left.mp h hx.1 hx.2).elim
    funext ξ
    unfold treeIntersectionMultiplier treePartitionMultiplier
    apply Finset.sum_congr _ (fun _ _=>rfl)
    ext j
    simp only [Finset.mem_filter,Set.mem_inter_iff]
    exact ⟨fun H=>⟨H.1,H.2.2⟩,fun H=>⟨H.1,T.ancestor_interval hb hI.1 H.2,H.2⟩⟩

theorem tel_intersection_raw_physical (T:BetaFrequencyTree)(P I:FrequencyNode)
    (hP:T.validNode P)(hI:T.validNode I)(hMeet:(T.nodeInterval I∩T.nodeInterval P).Nonempty)
    (F:ℕ → ℂ)(w₀:ℂ)(φ:ℝ → ℝ)(h:ℝ → ℂ)(z:Plane)
    (hRaw:∀J,T.validNode J → rawTree (telTree T) F J.1 J.2=
      w₀*actualPhaseEvolution φ h (fun ξ=>(treePartitionMultiplier T J ξ:ℂ)) z):
    telIntersectRaw T P I F=w₀*actualPhaseEvolution φ h (fun ξ=>(treeIntersectionMultiplier T I P ξ:ℂ)) z:=by
  rw [telIntersectRaw,tel_intersection_multiplier T hP hI hMeet]
  split_ifs
  · exact hRaw I hI
  · exact hRaw P hP

theorem tel_actual_score_uniform:
    ∃C:ℝ,0<C∧∀(T:BetaFrequencyTree)(P I:FrequencyNode)
      (hP:T.validNode P)(hI:T.validNode I)(hMeet:(T.nodeInterval I∩T.nodeInterval P).Nonempty)
      (F:ℕ → ℂ)(w₀:ℂ)(B:ℝ)(hB:0≤B)(hΩ:‖w₀‖≤B)(φ:ℝ → ℝ)(h:ℝ → ℂ)(hφ:Measurable φ)(hh:Measurable h)
      (hLp:MemLp h 2 volume)(hEn:(∫ξ,‖h ξ‖^2)≤1)(z:Plane)
      (hRaw:∀J,T.validNode J → rawTree (telTree T) F J.1 J.2=
        w₀*actualPhaseEvolution φ h (fun ξ=>(treePartitionMultiplier T J ξ:ℂ)) z),
      ‖telIntersectRaw T P I F‖≤B*C*T.intervalScore φ h I z:=by
  obtain ⟨C,hC,hS⟩:=actual_tree_stieltjes_uniform
  refine ⟨C,hC,?_⟩
  intro T P I hP hI hMeet F w₀ B hB hΩ φ h hφ hh hLp hEn z hRaw
  rw [tel_intersection_raw_physical T P I hP hI hMeet F w₀ φ h z hRaw,norm_mul]
  have H:=hS T I P hI hP φ h hφ hh hLp 1 (by norm_num) (by simpa using hEn)
    (fun _=>1) contDiff_const 1 (by norm_num) (by simp)
    (by simp) (by simp) z
  simp only [one_mul,mul_one] at H
  have h' : ‖actualPhaseEvolution φ h (fun ξ=>(treeIntersectionMultiplier T I P ξ:ℂ)) z‖≤
      C*T.intervalScore φ h I z:=by
    simpa only [BetaFrequencyTree.intervalScore,BetaFrequencyTree.plusLeft,BetaFrequencyTree.plusRight] using H
  calc
    _≤B*(C*T.intervalScore φ h I z):=mul_le_mul hΩ h' (norm_nonneg _) hB
    _=_:=by ring

end
end R532.CFJLZSelection
