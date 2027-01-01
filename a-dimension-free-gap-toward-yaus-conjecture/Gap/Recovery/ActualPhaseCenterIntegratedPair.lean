module
public import Gap.Recovery.ActualPhaseCenterEnergyIntegral
public import Gap.Recovery.ActualPhaseBorelHeatDual
public import Gap.Core.RankOne.Heat

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Comparison Heat Moving Selection InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff NNReal Topology
set_option maxHeartbeats 3000000
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

theorem phaseVectorHeat_borel (hn : 0<n) (l : NNReal) {X : Amb n→Amb n} (hX : Measurable X) :
    Measurable (vectorRotationHeat hn l X) := by
  have h := (RankOne.reduce n).continuous.measurable.comp (phase_rankThree_heat_borel hn l
    ((RankOne.embed n).continuous.measurable.comp hX))
  have he : (RankOne.reduce n) ∘ rankThreeRotationHeat hn l (RankOne.embed n ∘ X)=vectorRotationHeat hn l X := by
    funext x
    rw [Function.comp_apply,RankOne.heat_embed,RankOne.reduce_embed]
  rwa [he] at h

/-- Jointly measurable center contraction; the actual normalized mean
is a Borel object with the true zero-mass convention. -/
theorem phaseActualCenterMean_measurable_aux (hn : 0<n) (h : SmoothPair ρ A)
    {l : ℝ} (hl : 0<l) {w : Amb n→ℝ} (hw : Measurable w) :
    Measurable (phaseActualCenterMean hn l w A) :=
  (centerNormalMass_measurable hn hl hw).inv.smul
    (centerNormalMoment_measurable hn hl hw (continuous_complement h.2.1.continuous))

theorem phase_actual_tensor_pair_measurable {U V : Amb n→RankThree n}
    (hU : Measurable U) (hV : Measurable V) :
    Measurable (fun x=>⟪U x,V x⟫_ℝ) :=
  (continuous_fst.inner continuous_snd :
    Continuous (fun z : RankThree n×RankThree n=>⟪z.1,z.2⟫_ℝ)).measurable.comp (hU.prodMk hV)

theorem phase_actual_vector_pair_measurable {U V : Amb n→Amb n}
    (hU : Measurable U) (hV : Measurable V) :
    Measurable (fun x=>⟪U x,V x⟫_ℝ) :=
  (continuous_fst.inner continuous_snd :
    Continuous (fun z : Amb n×Amb n=>⟪z.1,z.2⟫_ℝ)).measurable.comp (hU.prodMk hV)

/-- Actual bad-center pairing integrated over physical volume. The
right side uses exactly the P23 exceptional heat against the original
density m²/G times the normal stress energy. -/
theorem actual_phase_center_bad_integrated
    (hn : 0<n) (h : SmoothPair ρ A) {l : ℝ} (hl : 0<l)
    (N : PhaseNormalSampling A)
    {m G : Amb n→ℝ} (hm : Measurable m) (hG : Charge G) (hw : Charge (ρ*G))
    (hSupp : ∀ y,‖y‖=Real.sqrt n→G y=0→m y=0)
    {d : Amb n→Amb n} (hd : Measurable d) (hdTan : ∀ y,‖y‖=Real.sqrt n→⟪d y,y⟫_ℝ=0)
    {M B : ℝ} (hM : 0≤M) (hB : 0≤B)
    (hratio : ∀ y,‖y‖=Real.sqrt n→|m y/G y|≤M)
    (hDb : ∀ y,‖y‖=Real.sqrt n→‖d y‖≤B)
    (hF : MemLp (phaseCenterEnergyDensity ρ A m G d) 2 (round n))
    {D : Set (Amb n)} (hD : MeasurableSet D)
    {a : ℝ} (ha : 0≤a)
    (hMass : ∀ x,‖x‖=Real.sqrt n→centerNormalMass hn l (ρ*G) x≤a)
    (Y : SmoothRankThreeFields n) :
    |∫ x in D,⟪rankThreeRotationHeat hn l.toNNReal (phaseProjectedCharge ρ N m d) x,Y.val x⟫_ℝ ∂round n|^2≤
      a*(∫ x,‖Y.val x‖^2 ∂round n)*
      (∫ x,phaseCenterEnergyDensity ρ A m G d x*
        heatApply (kernel n) l (D.indicator (fun _=>1)) x ∂round n) := by
  let T := rankThreeRotationHeat hn l.toNNReal (phaseProjectedCharge ρ N m d)
  let EE := heatApply (kernel n) l (phaseCenterEnergyDensity ρ A m G d)
  let q := D.indicator (fun x=>⟪T x,Y.val x⟫_ℝ)
  let E := D.indicator EE
  have hT : Measurable T := phase_rankThree_heat_borel hn _
    (phaseProjectedCharge_measurable h N hm hd)
  have hq : Measurable q := (phase_actual_tensor_pair_measurable hT (smoothRankThree Y).continuous.measurable).indicator hD
  have hv := (memLp_roundSupport (round_support n) (smoothRankThree Y).continuous).norm
  have hEE : ContDiff ℝ ∞ EE := round_heatApply_smooth_integrable hn hl (hF.integrable (by norm_num))
  have hEE0 : ∀ᵐ x ∂round n,0≤EE x := (round_support n).mono fun x hx=>
    round_heat_apply_nonnegative_ae hn hl hx (phaseCenterEnergyDensity_nonneg (m:=m) h hG d)
  have hE : Integrable E (round n) := (round_integrable_of_continuous hEE.continuous).indicator hD
  have hE0 : ∀ᵐ x ∂round n,0≤E x := hEE0.mono fun x hx=>by
    by_cases h : x∈D <;> simp [E,h,hx]
  have hPoint : ∀ᵐ x ∂round n,q x^2≤‖Y.val x‖^2*E x*a := by
    filter_upwards [round_support n,hEE0] with x hx he
    by_cases hxD : x∈D
    · obtain ⟨U,hU⟩ := hw.bdd
      obtain ⟨C⟩ := exists_phase_physical_center_law hn h hl N hw.meas (M:=max 0 U)
        (le_max_left _ _) (fun y hy=>⟨hw.pos y hy,((le_abs_self _).trans (hU y hy)).trans (le_max_right _ _)⟩)
        (⟨x,hx⟩ : PhaseSphere n)
      have hb := actual_phase_center_bad_pair hn h hl N (⟨x,hx⟩ : PhaseSphere n) hm hG.meas hw hSupp hd hdTan
        hM hB hratio hDb C (Y.val x)
      rw [sq_abs] at hb
      simp only [q,E,Set.indicator_of_mem hxD]
      change _≤‖Y.val x‖^2*EE x*a
      exact hb.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hMass x hx) (sq_nonneg _)) he).trans_eq (by ring))
    · simp [q,E,hxD]
  have hb := phase_center_integrated_square ha hq.aestronglyMeasurable hv hE hE0 hPoint
  unfold q E at hb
  rw [integral_indicator hD,integral_indicator hD,
    phaseCenterEnergy_heat_set_integral hn hl hF hD] at hb
  exact hb

end YauGap.Recovery
