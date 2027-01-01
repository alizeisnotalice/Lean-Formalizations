module
public import Gap.Recovery.ActualPhaseCenterGoodIntegral
public import Gap.Recovery.ActualPhaseResidualPair

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 2500000
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

theorem phase_rankThree_heat_bound_borel (hn : 0<n) (l : NNReal)
    {U : Amb n→RankThree n} (hU : Measurable U)
    {M : ℝ} (hM : ∀ x,‖x‖=Real.sqrt n→‖U x‖≤M)
    {x : Amb n} (hx : ‖x‖=Real.sqrt n) :
    ‖rankThreeRotationHeat hn l U x‖≤M := by
  unfold rankThreeRotationHeat
  let μ := tensorHeatLaw n hn l
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn l
  have hR : Integrable (fun g=>rotateRankThree g U x) μ := by
    apply Integrable.of_bound ((Measurable.of_uncurry_left
      (f:=fun (x : Amb n) (g : TensorRotationGroup n)=>rotateRankThree g U x)
      (phase_rotateRankThree_borel hU)).aestronglyMeasurable) M
    exact ae_of_all _ fun g=>phase_rotateRankThree_bound hM hx g
  change ‖∫ g,rotateRankThree g U x ∂μ‖≤M
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hR.norm (integrable_const M)
    (ae_of_all _ fun g=>phase_rotateRankThree_bound hM hx g)).trans_eq ?_)
  simp

theorem phase_projected_charge_bounded (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (N : PhaseNormalSampling A) {m : Amb n→ℝ} {M : ℝ}
    (hM : 0≤M) (hmB : ∀ x,‖x‖=Real.sqrt n→|m x|≤M)
    {d : Amb n→Amb n} (hd : Continuous d)
    (hdT : ∀ x,‖x‖=Real.sqrt n→⟪d x,x⟫_ℝ=0) :
    ∃ B≥0,∀ x,‖x‖=Real.sqrt n→‖phaseProjectedCharge ρ N m d x‖≤B := by
  obtain ⟨D,hD⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max 0 p.upper*M*max 0 D,by positivity,?_⟩
  intro x hx
  have hA := (h.2.2.2 x hx).2.1.2.2.2.1 (d x)
  have hρ₀ := (h.2.2.2 x hx).1.le
  have hR : |ρ x*m x|≤max 0 p.upper*M := by
    rw [abs_mul,abs_of_nonneg hρ₀]
    exact mul_le_mul ((p.le_upper x hx).trans (le_max_right _ _)) (hmB x hx) (abs_nonneg _) (le_max_left _ _)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact (phaseProjectedCharge_normSq h N hx (hdT x hx)).trans
    (mul_le_mul (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hR 2)
      (hA.trans (pow_le_pow_left₀ (norm_nonneg _) ((hD x (mem_sphere_zero_iff_norm.mpr hx)).trans (le_max_right _ _)) 2))
      ((h.2.2.2 x hx).2.1.2.2.1 _) (sq_nonneg _))

theorem phase_rankThree_heat_add_borel (hn : 0<n) (l : NNReal)
    {U V : Amb n→RankThree n} (hU : Measurable U) (hV : Measurable V)
    {M N : ℝ} (hUb : ∀ x,‖x‖=Real.sqrt n→‖U x‖≤M)
    (hVb : ∀ x,‖x‖=Real.sqrt n→‖V x‖≤N)
    {x : Amb n} (hx : ‖x‖=Real.sqrt n) :
    rankThreeRotationHeat hn l (U+V) x=rankThreeRotationHeat hn l U x+rankThreeRotationHeat hn l V x := by
  have hI (F : Amb n→RankThree n) (hF : Measurable F) (B : ℝ)
      (hFb : ∀ y,‖y‖=Real.sqrt n→‖F y‖≤B) :
      Integrable (fun g=>rotateRankThree g F x) (tensorHeatLaw n hn l) :=
    Integrable.of_bound ((Measurable.of_uncurry_left (f:=fun (x : Amb n) (g : TensorRotationGroup n)=>rotateRankThree g F x)
      (phase_rotateRankThree_borel hF)).aestronglyMeasurable) B (ae_of_all _ fun g=>phase_rotateRankThree_bound hFb hx g)
  unfold rankThreeRotationHeat
  rw [← integral_add (hI U hU M hUb) (hI V hV N hVb)]
  apply integral_congr_ae
  exact ae_of_all _ fun g=>by
    change rankThreePullback (g:End n) ((U+V) ((g:End n) x))=
      rankThreePullback (g:End n) (U ((g:End n) x))+rankThreePullback (g:End n) (V ((g:End n) x))
    rw [Pi.add_apply,map_add]

/-- The exact rotation-heat pairing decomposes into a good-center error,
the original mean contraction and two bad-center terms. It uses the
same full projected charge and no auxiliary center sample. -/
theorem actual_phase_center_pair_decomposition
    (hn : 0<n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) {l : ℝ} (hl : 0<l)
    (N : PhaseNormalSampling A)
    {m m₁ m₂ : Amb n→ℝ} (hm : Measurable m) (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
    (hmEq : m=m₁+m₂)
    {M : ℝ} (hM : 0≤M) (hmB : ∀ x,‖x‖=Real.sqrt n→|m x|≤M)
    (hm₁B : ∀ x,‖x‖=Real.sqrt n→|m₁ x|≤M) (hm₂B : ∀ x,‖x‖=Real.sqrt n→|m₂ x|≤M)
    {d : Amb n→Amb n} (hd : Continuous d) (hdT : ∀ x,‖x‖=Real.sqrt n→⟪d x,x⟫_ℝ=0)
    {w : Amb n→ℝ} (hw : Charge w)
    {D : Set (Amb n)} (hD : MeasurableSet D)
    (Y : SmoothRankThreeFields n) :
    let U := phaseProjectedCharge ρ N m d
    let T := rankThreeRotationHeat hn l.toNNReal U
    let T₁ := rankThreeRotationHeat hn l.toNNReal (phaseProjectedCharge ρ N m₁ d)
    let T₂ := rankThreeRotationHeat hn l.toNNReal (phaseProjectedCharge ρ N m₂ d)
    let V := vectorRotationHeat hn l.toNNReal (fun x=>(ρ x*m x) • A x (d x))
    let J := phaseActualCenterMean hn l w A
    roundRankThreePair n U (rankThreeRotationHeat hn l.toNNReal Y.val)=
      (∫ x in Dᶜ,(⟪T x,Y.val x⟫_ℝ-⟪V x,phaseContractTest (J x) (Y.val x)⟫_ℝ) ∂round n)+
      roundVectorPair n V (phaseCenterMeanTest hn l w A D Y.val)+
      (∫ x in D,⟪T₁ x,Y.val x⟫_ℝ ∂round n)+
      (∫ x in D,⟪T₂ x,Y.val x⟫_ℝ ∂round n) := by
  intro U T T₁ T₂ V J
  have hY := (smoothRankThree Y).continuous
  obtain ⟨YB,hYB⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn hY.continuousOn
  have hYb (x : Amb n) (hx : ‖x‖=Real.sqrt n) : ‖Y.val x‖≤max 0 YB :=
    (hYB x (mem_sphere_zero_iff_norm.mpr hx)).trans (le_max_right _ _)
  have hU := phaseProjectedCharge_measurable h N hm hd.measurable
  obtain ⟨B,hB,hUb⟩ := phase_projected_charge_bounded p h N hM hmB hd hdT
  obtain ⟨B₁,hB₁,hU₁b⟩ := phase_projected_charge_bounded p h N hM hm₁B hd hdT
  obtain ⟨B₂,hB₂,hU₂b⟩ := phase_projected_charge_bounded p h N hM hm₂B hd hdT
  have hU₁ := phaseProjectedCharge_measurable h N hm₁ hd.measurable
  have hU₂ := phaseProjectedCharge_measurable h N hm₂ hd.measurable
  have hEq : U=phaseProjectedCharge ρ N m₁ d+phaseProjectedCharge ρ N m₂ d := by
    unfold U phaseProjectedCharge
    rw [hmEq]
    funext x
    rw [Pi.add_apply,Pi.add_apply,mul_add,add_smul]
  have hSplit : ∀ᵐ x ∂round n,T x=T₁ x+T₂ x := (round_support n).mono fun x hx=>by
    unfold T T₁ T₂
    rw [hEq]
    exact phase_rankThree_heat_add_borel hn _ hU₁ hU₂ hU₁b hU₂b hx
  have hTm := phase_rankThree_heat_borel hn l.toNNReal hU
  have hT₁m := phase_rankThree_heat_borel hn l.toNNReal hU₁
  have hT₂m := phase_rankThree_heat_borel hn l.toNNReal hU₂
  have hP (W : Amb n→RankThree n) (hW : Measurable W) (C : ℝ)
      (hWb : ∀ x,‖x‖=Real.sqrt n→‖W x‖≤C) :
      Integrable (fun x=>⟪rankThreeRotationHeat hn l.toNNReal W x,Y.val x⟫_ℝ) (round n) := by
    apply Integrable.of_bound ((phase_actual_tensor_pair_measurable
      (phase_rankThree_heat_borel hn _ hW) hY.measurable).aestronglyMeasurable) (C*max 0 YB)
    filter_upwards [round_support n] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (phase_rankThree_heat_bound_borel hn _ hW hWb hx) (hYb x hx)
        (norm_nonneg _) ((norm_nonneg _).trans (hWb x hx)))
  have hTi := hP U hU B hUb
  have hT₁i := hP _ hU₁ B₁ hU₁b
  have hT₂i := hP _ hU₂ B₂ hU₂b
  let X := fun x=>(ρ x*m x) • A x (d x)
  have hX : Measurable X := (h.1.continuous.measurable.mul hm).smul
    (h.2.1.continuous.clm_apply hd).measurable
  have hXm : Measurable V := phaseVectorHeat_borel hn _ hX
  have hXb : ∃ C≥0,∀ x,‖x‖=Real.sqrt n→‖X x‖≤C := by
    obtain ⟨B,hB⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
      (h.2.1.continuous.clm_apply hd).continuousOn
    refine ⟨max 0 p.upper*M*max 0 B,by positivity,?_⟩
    intro x hx
    have hρ₀ := (h.2.2.2 x hx).1.le
    unfold X
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hρ₀]
    exact mul_le_mul (mul_le_mul ((p.le_upper x hx).trans (le_max_right _ _))
      (hmB x hx) (abs_nonneg _) (le_max_left _ _))
      ((hB x (mem_sphere_zero_iff_norm.mpr hx)).trans (le_max_right _ _))
      (norm_nonneg _) (mul_nonneg (le_max_left _ _) hM)
  obtain ⟨C,hC,hXb⟩ := hXb
  have hVb (x : Amb n) (hx : ‖x‖=Real.sqrt n) : ‖V x‖≤C := by
    have h := phase_rankThree_heat_bound_borel hn l.toNNReal
      ((RankOne.embed n).continuous.measurable.comp hX)
      (fun y hy=>show ‖(RankOne.embed n ∘ X) y‖≤C by simpa only [Function.comp_apply,LinearIsometry.norm_map] using hXb y hy) hx
    rw [RankOne.heat_embed hn l.toNNReal X x,LinearIsometry.norm_map] at h
    exact h
  let Z := fun x=>phaseContractTest (J x) (Y.val x)
  have hZ : Measurable Z := phaseContractTest_continuous.measurable.comp
    ((phaseActualCenterMean_measurable hn h hl hw.meas).prodMk hY.measurable)
  have hZb (x : Amb n) (hx : ‖x‖=Real.sqrt n) : ‖Z x‖≤max 0 YB := by
    have h := phaseCenterMeanTest_norm hn h hl N hw ∅ Y.val hx
    simpa only [phaseCenterMeanTest,compl_empty,Set.indicator_univ] using h.trans (hYb x hx)
  have hZi : Integrable (fun x=>⟪V x,Z x⟫_ℝ) (round n) := by
    apply Integrable.of_bound (phase_actual_vector_pair_measurable hXm hZ).aestronglyMeasurable (C*max 0 YB)
    filter_upwards [round_support n] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hVb x hx) (hZb x hx) (norm_nonneg _) hC)
  have hZeq : roundVectorPair n V (phaseCenterMeanTest hn l w A D Y.val)=
      ∫ x in Dᶜ,⟪V x,Z x⟫_ℝ ∂round n := by
    rw [← integral_indicator hD.compl]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      change ⟪V x,phaseCenterMeanTest hn l w A D Y.val x⟫_ℝ=_
      by_cases hxD:x∈D <;> simp [phaseCenterMeanTest,Z,J,hxD]
  have hBad : (∫ x in D,⟪T x,Y.val x⟫_ℝ ∂round n)=
      (∫ x in D,⟪T₁ x,Y.val x⟫_ℝ ∂round n)+(∫ x in D,⟪T₂ x,Y.val x⟫_ℝ ∂round n) := by
    rw [← integral_add hT₁i.integrableOn hT₂i.integrableOn]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hSplit] with x hx
    rw [hx,inner_add_left]
  have hAdj := phase_roundRankThreePair_heat_selfAdjoint_borel hn l.toNNReal hU hY.measurable hB (le_max_left _ _) hUb hYb
  change _=roundRankThreePair n T Y.val at hAdj
  rw [hAdj,hZeq,integral_sub hTi.integrableOn hZi.integrableOn]
  unfold roundRankThreePair
  rw [← integral_add_compl hD hTi,hBad]
  ring

end YauGap.Recovery
