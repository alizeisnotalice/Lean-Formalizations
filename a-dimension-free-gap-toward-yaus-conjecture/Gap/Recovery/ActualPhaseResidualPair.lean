module
public import Gap.Recovery.ActualPhaseCenterIntegratedPair
public import Gap.Recovery.ActualPhaseHeatTraceBorel

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Comparison Heat Moving Selection InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff NNReal Topology
set_option maxHeartbeats 3000000
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

/-- The small true residual multiplier is tested through arbitrary
Borel centers. The entire residual trace is paid from its actual
positive heat primitive, without any derivatives of the center sets. -/
theorem actual_phase_residual_center_pair
    (hn : 0<n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {l t s H C : ℝ} (hl : 0<l) (ht : 0<t) (hs : 0<s) (hH : 0≤H) (hC : 0≤C)
    (N : PhaseNormalSampling A)
    {m e : Amb n→ℝ} (hm : Measurable m) (he : AEStronglyMeasurable e (round n))
    {M N₀ : ℝ} (hM : 0≤M) (hN₀ : 0≤N₀)
    (hMb : ∀ x,‖x‖=Real.sqrt n→|m x|≤M)
    (heB : ∀ᵐ x ∂round n,|e x|≤N₀)
    {S D : Set (Amb n)} (hS : MeasurableSet S) (hD : MeasurableSet D)
    (hmS : ∀ᵐ x ∂round n,m x≠0→x∈S)
    (hmE : ∀ᵐ x ∂round n,|m x|≤C*|e x|)
    (hHeat : ∀ᵐ x ∂round n,positiveHeatPrimitive n t (fun y=>ρ y*e y^2/s) x≤ENNReal.ofReal H)
    {d : Amb n→Amb n} (hd : Measurable d)
    (hdTan : ∀ y,‖y‖=Real.sqrt n→⟪d y,y⟫_ℝ=0)
    {B : ℝ} (hB : 0≤B) (hDb : ∀ y,‖y‖=Real.sqrt n→‖d y‖≤B)
    (Y : SmoothRankThreeFields n) :
    |∫ x in D,⟪rankThreeRotationHeat hn l.toNNReal (phaseProjectedCharge ρ N m d) x,Y.val x⟫_ℝ ∂round n|^2≤
      (C^2*s)*(H/(1-Real.exp (-1)))*(t⁻¹+l⁻¹)*
        (∫ x,‖Y.val x‖^2 ∂round n)*
        (∫ x in S,ρ x*⟪A x (d x),d x⟫_ℝ ∂round n) := by
  let U := phaseProjectedCharge ρ N m d
  let Z := D.indicator Y.val
  let P := heatApply (kernel n) l (fun x=>‖Z x‖)
  let F := fun x=>ρ x*e x^2/s
  let E := S.indicator (fun x=>ρ x*⟪A x (d x),d x⟫_ℝ)
  let v := fun x=>Real.sqrt (ρ x/s)*e x*P x
  let q := fun x=>⟪U x,rankThreeRotationHeat hn l.toNNReal Z x⟫_ℝ
  have hYm := (smoothRankThree Y).continuous.measurable
  have hZ : Measurable Z := hYm.indicator hD
  obtain ⟨YB,hYB⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    (smoothRankThree Y).continuous.continuousOn
  have hZb (x : Amb n) (hx : ‖x‖=Real.sqrt n) : ‖Z x‖≤max 0 YB := by
    by_cases hxD : x∈D
    · exact (by simpa only [Z,Set.indicator_of_mem hxD] using (hYB x (mem_sphere_zero_iff_norm.mpr hx)).trans (le_max_right 0 YB))
    · simp [Z,hxD]
  have hZ2 : MemLp (fun x=>‖Z x‖) 2 (round n) := MemLp.of_bound hZ.norm.aestronglyMeasurable (max 0 YB)
    ((round_support n).mono fun x hx=>by simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg (Z x))] using hZb x hx)
  have hP : ContDiff ℝ ∞ P := round_heatApply_smooth_integrable hn hl (hZ2.integrable (by norm_num))
  have hP₀ : ∀ᵐ x ∂round n,0≤P x := (round_support n).mono fun x hx=>
    round_heat_apply_nonnegative_ae hn hl hx (ae_of_all _ fun _=>norm_nonneg _)
  have hρm := h.1.continuous.measurable
  have hFm : AEStronglyMeasurable F (round n) := by
    unfold F
    simp only [div_eq_mul_inv]
    exact (hρm.aestronglyMeasurable.mul (he.pow 2)).mul aestronglyMeasurable_const
  have hF₀ : ∀ᵐ x ∂round n,0≤F x := (round_support n).mono fun x hx=>
    div_nonneg (mul_nonneg (h.2.2.2 x hx).1.le (sq_nonneg _)) hs.le
  have hFi : Integrable F (round n) := by
    apply Integrable.of_bound hFm (p.upper*N₀^2/s)
    filter_upwards [round_support n,heB,hF₀] with x hx heb hf
    rw [Real.norm_eq_abs,abs_of_nonneg hf]
    exact div_le_div_of_nonneg_right (mul_le_mul (p.le_upper x hx)
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) heb 2)
      (sq_nonneg _) ((h.2.2.2 x hx).1.le.trans (p.le_upper x hx))) hs.le
  have hUm := phaseProjectedCharge_measurable h N hm hd
  have hUb (x : Amb n) (hx : ‖x‖=Real.sqrt n) : ‖U x‖≤p.upper*M*B := by
    have hS := phaseProjectedCharge_normSq h N (m:=m) hx (hdTan x hx)
    have hA := (h.2.2.2 x hx).2.1.2.2.2.1 (d x)
    have hρ₀ := (h.2.2.2 x hx).1.le
    have hρU := hρ₀.trans (p.le_upper x hx)
    have hR : |ρ x*m x|≤p.upper*M := by
      rw [abs_mul,abs_of_nonneg hρ₀]
      exact mul_le_mul (p.le_upper x hx) (hMb x hx) (abs_nonneg _) hρU
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow]
    exact hS.trans (mul_le_mul (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hR 2)
      (hA.trans (pow_le_pow_left₀ (norm_nonneg _) (hDb x hx) 2))
      ((h.2.2.2 x hx).2.1.2.2.1 _) (sq_nonneg _))
  have hU₀ : 0≤p.upper*M*B := by
    obtain ⟨x,hx⟩ : ∃ x : Amb n,‖x‖=Real.sqrt n :=
      ⟨(Real.sqrt n) • EuclideanSpace.single (0:Fin (n+2)) (1:ℝ),by simp [norm_smul,Real.sqrt_nonneg]⟩
    exact (norm_nonneg _).trans (hUb x hx)
  have hAdj := phase_roundRankThreePair_heat_selfAdjoint_borel hn l.toNNReal hUm hZ hU₀
    (le_max_left _ _) hUb hZb
  have hEq : (∫ x in D,⟪rankThreeRotationHeat hn l.toNNReal U x,Y.val x⟫_ℝ ∂round n)=∫ x,q x ∂round n := by
    calc
      _ = roundRankThreePair n (rankThreeRotationHeat hn l.toNNReal U) Z := by
        rw [← integral_indicator hD]
        apply integral_congr_ae
        exact ae_of_all _ fun x=>by
          change _=⟪rankThreeRotationHeat hn l.toNNReal U x,Z x⟫_ℝ
          by_cases hxD:x∈D <;> simp [Z,hxD]
      _ = _ := hAdj.symm
  have hq : AEStronglyMeasurable q (round n) := (phase_actual_tensor_pair_measurable hUm (phase_rankThree_heat_borel hn l.toNNReal hZ)).aestronglyMeasurable
  have hEm : Measurable E := by
    have hA := (continuous_fst.clm_apply continuous_snd : Continuous (fun z : End n×Amb n=>z.1 z.2)).measurable.comp (h.2.1.continuous.measurable.prodMk hd)
    exact (hρm.mul (phase_actual_vector_pair_measurable hA hd)).indicator hS
  have hE₀ : ∀ᵐ x ∂round n,0≤E x := (round_support n).mono fun x hx=>by
    by_cases hxS : x∈S
    · simp only [E,Set.indicator_of_mem hxS]
      exact mul_nonneg (h.2.2.2 x hx).1.le ((h.2.2.2 x hx).2.1.2.2.1 _)
    · simp [E,hxS]
  have hEi : Integrable E (round n) := by
    apply Integrable.of_bound hEm.aestronglyMeasurable (max 0 p.upper*B^2)
    filter_upwards [round_support n,hE₀] with x hx he0
    rw [Real.norm_eq_abs,abs_of_nonneg he0]
    by_cases hxS : x∈S
    · simp only [E,Set.indicator_of_mem hxS]
      exact mul_le_mul ((p.le_upper x hx).trans (le_max_right _ _))
        (((h.2.2.2 x hx).2.1.2.2.2.1 _).trans (pow_le_pow_left₀ (norm_nonneg _) (hDb x hx) 2))
        ((h.2.2.2 x hx).2.1.2.2.1 _) (le_max_left _ _)
    · simp [E,hxS];positivity
  have hvSq : ∀ᵐ x ∂round n,v x^2=F x*(P x)^2 := (round_support n).mono fun x hx=>by
    unfold v F
    rw [mul_pow,mul_pow,Real.sq_sqrt (div_nonneg (h.2.2.2 x hx).1.le hs.le)]
    ring
  have hvM : AEStronglyMeasurable v (round n) :=
    (((Real.continuous_sqrt.comp (h.1.continuous.div_const s)).aestronglyMeasurable.mul he).mul hP.continuous.aestronglyMeasurable)
  have hv2 : MemLp v 2 (round n) := by
    obtain ⟨PB,hPB⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn hP.continuous.continuousOn
    apply MemLp.of_bound hvM (Real.sqrt (max 0 p.upper/s)*N₀*max 0 PB)
    filter_upwards [round_support n,heB] with x hx heb
    unfold v
    rw [norm_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ((p.le_upper x hx).trans (le_max_right _ _)) hs.le))
      heb (abs_nonneg _) (Real.sqrt_nonneg _))
      ((hPB x (mem_sphere_zero_iff_norm.mpr hx)).trans (le_max_right _ _))
      (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hN₀)
  have hPoint : ∀ᵐ x ∂round n,q x^2≤v x^2*E x*(C^2*s) := by
    filter_upwards [round_support n,hmS,hmE,hP₀,hvSq] with x hx hms hme hp hv
    have hρ₀ := (h.2.2.2 x hx).1.le
    by_cases hm0:m x=0
    · have hE0 : 0≤E x := by
        by_cases hxS : x∈S
        · rw [show E x=ρ x*⟪A x (d x),d x⟫_ℝ from Set.indicator_of_mem hxS _]
          exact mul_nonneg hρ₀ ((h.2.2.2 x hx).2.1.2.2.1 _)
        · simp [E,hxS]
      simp only [q,U,phaseProjectedCharge,hm0,mul_zero,zero_smul,inner_zero_left,zero_pow (by decide : 2≠0)]
      positivity
    have hT := phase_rankThree_heat_norm_borel hn hl hZ hZb hx
    have hA := phaseProjectedCharge_normSq h N (m:=m) hx (hdTan x hx)
    have hq₀ := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (U x) (rankThreeRotationHeat hn l.toNNReal Z x)) 2
    rw [sq_abs,mul_pow] at hq₀
    have hmb : (ρ x*m x)^2≤(ρ x)^2*(C*|e x|)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hme 2) (sq_nonneg _)
    have hStress := (h.2.2.2 x hx).2.1.2.2.1 (d x)
    refine hq₀.trans ((mul_le_mul (hA.trans (mul_le_mul_of_nonneg_right hmb hStress))
      (pow_le_pow_left₀ (norm_nonneg _) hT 2) (sq_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hStress)).trans_eq ?_)
    rw [hv,show E x=ρ x*⟪A x (d x),d x⟫_ℝ from Set.indicator_of_mem (hms hm0) _]
    change (ρ x)^2*(C*|e x|)^2*⟪A x (d x),d x⟫_ℝ*(P x)^2=_
    rw [mul_pow,sq_abs]
    unfold F
    field_simp [hs.ne']
  have hPair := phase_center_integrated_square (mul_nonneg (sq_nonneg C) hs.le) hq hv2 hEi hE₀ hPoint
  rw [integral_congr_ae hvSq] at hPair
  rw [hEq]
  have hTrace := phase_scalar_borel_heat_trace hn hFi hF₀ hZ2 ht hl hH hHeat
  have hVol : (∫ x,‖Z x‖^2 ∂round n)≤∫ x,‖Y.val x‖^2 ∂round n := by
    have hZi : Integrable (fun x=>‖Z x‖^2) (round n) := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hZ2.integrable_norm_pow (p:=2) (by decide)
    apply integral_mono_ae hZi
      (round_integrable_of_continuous ((smoothRankThree Y).continuous.norm.pow 2))
    exact ae_of_all _ fun x=>by by_cases hxD:x∈D <;> simp [Z,hxD]
  have hEc : 0≤∫ x,E x ∂round n := integral_nonneg_of_ae hE₀
  have hCoef : 0≤H/(1-Real.exp (-1))*(t⁻¹+l⁻¹) :=
    mul_nonneg (div_nonneg hH (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))) (by positivity)
  have hTrace' := hTrace.trans (mul_le_mul_of_nonneg_left hVol hCoef)
  have hb := hPair.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hTrace' (mul_nonneg (sq_nonneg C) hs.le)) hEc)
  unfold E at hb
  rw [integral_indicator hS] at hb
  exact hb.trans_eq (by ring)

end YauGap.Recovery
