module
public import Gap.Recovery.ActualPhasePairDecomposition
public import Gap.Recovery.ActualPhaseDensityCosts
public import Gap.Recovery.ActualPhaseFiveTermDual

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

/-- The five-term physical P25 row inequality. The center input is the
exact restricted weight and actual exceptional set. The signed mean
pair uses the actual first dual norm. The residual trace uses the
actual e and its positive heat primitive. Nothing depends on selecting
a maximizer of the test supremum. -/
theorem actual_phase_projected_row_dual
    (hn : 0<n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {t l s : ℝ} (ht : 0<t) (ht₁ : t≤1) (hl : 0<l) (hs : 0<s)
    (N : PhaseNormalSampling A)
    {m m₁ m₂ G e : Amb n→ℝ} (hm : Measurable m) (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
    (hmEq : m=m₁+m₂)
    (hG : Charge G) (hw : Charge (ρ*G))
    {M b : ℝ} (hM : 0≤M) (hb : 0<b)
    (hmB : ∀ x,‖x‖=Real.sqrt n→|m x|≤M)
    (hm₁B : ∀ x,‖x‖=Real.sqrt n→|m₁ x|≤M)
    (hm₂B : ∀ x,‖x‖=Real.sqrt n→|m₂ x|≤M)
    (hmG : ∀ x,‖x‖=Real.sqrt n→m x≠0→b≤G x)
    (hm₁G : ∀ x,‖x‖=Real.sqrt n→m₁ x≠0→b≤G x)
    {d : Amb n→Amb n} (hd : Continuous d)
    (hdTan : ∀ x,‖x‖=Real.sqrt n→⟪d x,x⟫_ℝ=0)
    {D S : Set (Amb n)} (hD : MeasurableSet D) (hS : MeasurableSet S)
    (hm₂S : ∀ᵐ x ∂round n,m₂ x≠0→x∈S)
    {C H B₀ R₀ E₁ E₂ E₀ K₀ : ℝ}
    (hC : 0≤C) (hH : 0≤H) (hB₀ : 0≤B₀) (hR₀ : 0≤R₀)
    (hE₁ : 0≤E₁) (hE₂ : 0≤E₂) (hE₀ : 0≤E₀) (hK₀ : 0≤K₀)
    (he : AEStronglyMeasurable e (round n)) {Me : ℝ} (hMe : 0≤Me)
    (heB : ∀ᵐ x ∂round n,|e x|≤Me)
    (hm₂e : ∀ᵐ x ∂round n,|m₂ x|≤C*|e x|)
    (hHeat : ∀ᵐ x ∂round n,positiveHeatPrimitive n t (fun y=>ρ y*e y^2/s) x≤ENNReal.ofReal H)
    (hMass : ∀ x,‖x‖=Real.sqrt n→centerNormalMass hn l (ρ*G) x≤B₀)
    (hGood : ∀ x,‖x‖=Real.sqrt n→x∉D→
      centerNormalMass hn l (ρ*G) x-
      ‖centerNormalMoment hn l (ρ*G) (complement A) x‖^2/
        centerNormalMass hn l (ρ*G) x≤R₀)
    (hEg : (∫ x,phaseCenterEnergyDensity ρ A m G d x ∂round n)≤E₁)
    (hEb : (∫ x,phaseCenterEnergyDensity ρ A m₁ G d x*
        heatApply (kernel n) l (D.indicator (fun _=>1)) x ∂round n)≤E₂)
    (hEorig : (∫ x in S,ρ x*⟪A x (d x),d x⟫_ℝ ∂round n)≤E₀)
    (hSmoothing : ∀ Y : SmoothTangentRankThree n,rankThreeCovariantHOne t Y.val≤1→
      |roundRankThreePair n (phaseProjectedCharge ρ N m d)
        (Y.val-rankThreeRotationHeat hn l.toNNReal Y.val)|^2≤K₀) :
    phaseProjectedDualNorm t (phaseProjectedCharge ρ N m d)^2≤
      5*(K₀+R₀*t*E₁+B₀*t*E₂+
        (C^2*s)*(H/(1-Real.exp (-1)))*(1+t/l)*E₀+
        2*(1/2+l/t)*t/l*(roundTangentDualNorm n t (fun x=>(ρ x*m x) • A x (d x)))^2) := by
  let X := fun x=>(ρ x*m x) • A x (d x)
  let U := phaseProjectedCharge ρ N m d
  have hExp : 0<1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hρ := phase_restricted_ratio_bounds hb hM hmB hmG
  have hρ₁ := phase_restricted_ratio_bounds hb hM hm₁B hm₁G
  obtain ⟨B,hB⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn hd.continuousOn
  let B' := max 0 B
  have hB' : 0≤B' := le_max_left _ _
  have hDb (x : Amb n) (hx : ‖x‖=Real.sqrt n) : ‖d x‖≤B' :=
    (hB x (mem_sphere_zero_iff_norm.mpr hx)).trans (le_max_right _ _)
  have hNm : 0≤M/b := div_nonneg hM hb.le
  have hFm := phaseCenterEnergyDensity_memLp p h hm hG hd.measurable hM hNm hmB hρ.2 hDb
  have hFm₁ := phaseCenterEnergyDensity_memLp p h hm₁ hG hd.measurable hM hNm hm₁B hρ₁.2 hDb
  have hXm : Measurable X := (h.1.continuous.measurable.mul hm).smul
    (h.2.1.continuous.clm_apply hd).measurable
  have hXT : RankOne.Tangent X := by
    intro x hx
    have hA := (h.2.2.2 x hx).2.1
    change ⟪(ρ x*m x) • A x (d x),x⟫_ℝ=0
    rw [real_inner_smul_left,hA.2.1,hA.1,inner_zero_right,mul_zero]
  obtain ⟨XB,hXB⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    (h.2.1.continuous.clm_apply hd).continuousOn
  let Cx := max 0 p.upper*M*max 0 XB
  have hCx : 0≤Cx := by unfold Cx;positivity
  have hXb (x : Amb n) (hx : ‖x‖=Real.sqrt n) : ‖X x‖≤Cx := by
    unfold X Cx
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.2.2.2 x hx).1.le]
    exact mul_le_mul (mul_le_mul ((p.le_upper x hx).trans (le_max_right _ _)) (hmB x hx) (abs_nonneg _) (le_max_left _ _))
      ((hXB x (mem_sphere_zero_iff_norm.mpr hx)).trans (le_max_right _ _))
      (norm_nonneg _) (mul_nonneg (le_max_left _ _) hM)
  let A₄ := (C^2*s)*(H/(1-Real.exp (-1)))*(1+t/l)*E₀
  let A₅ := 2*(1/2+l/t)*t/l*(roundTangentDualNorm n t X)^2
  apply phase_projected_dual_five_terms hK₀ (by positivity) (by positivity)
    (by positivity) (by positivity)
  intro Y hY
  let Z := tangentRankThreeForget n Y
  have hZ : Z.val=Y.val := rfl
  let V := ∫ x,‖Y.val x‖^2 ∂round n
  have hV₀ : 0≤V := integral_nonneg fun _=>sq_nonneg _
  have hV : V≤t := (phase_rankThree_covariant_controls_rotation hn ht ht₁ Y).2.trans
    (mul_le_of_le_one_right ht.le ((pow_le_pow_left₀ (Real.sqrt_nonneg _) hY 2).trans_eq (by norm_num)))
  let T := rankThreeRotationHeat hn l.toNNReal U
  let T₁ := rankThreeRotationHeat hn l.toNNReal (phaseProjectedCharge ρ N m₁ d)
  let T₂ := rankThreeRotationHeat hn l.toNNReal (phaseProjectedCharge ρ N m₂ d)
  let Vh := vectorRotationHeat hn l.toNNReal X
  let J := phaseActualCenterMean hn l (ρ*G) A
  let a := roundRankThreePair n U (Y.val-rankThreeRotationHeat hn l.toNNReal Y.val)
  let b₀ := ∫ x in Dᶜ,(⟪T x,Y.val x⟫_ℝ-⟪Vh x,phaseContractTest (J x) (Y.val x)⟫_ℝ) ∂round n
  let c₀ := ∫ x in D,⟪T₁ x,Y.val x⟫_ℝ ∂round n
  let d₀ := ∫ x in D,⟪T₂ x,Y.val x⟫_ℝ ∂round n
  let e₀ := roundVectorPair n Vh (phaseCenterMeanTest hn l (ρ*G) A D Y.val)
  refine ⟨a,b₀,c₀,d₀,e₀,?_,?_,?_,?_,?_,?_⟩
  · have hDecomp := actual_phase_center_pair_decomposition hn p h hl N hm hm₁ hm₂ hmEq hM hmB hm₁B hm₂B hd hdTan hw hD Z
    dsimp only at hDecomp
    change roundRankThreePair n U (rankThreeRotationHeat hn l.toNNReal Y.val)=b₀+e₀+c₀+d₀ at hDecomp
    obtain ⟨CB,hCB,hUb⟩ := phase_projected_charge_bounded p h N hM hmB hd hdTan
    have hUm := phaseProjectedCharge_measurable h N hm hd.measurable
    have hPairI (F : Amb n→RankThree n) (hF : Continuous F) :
        Integrable (fun x=>⟪U x,F x⟫_ℝ) (round n) := by
      obtain ⟨M',hM'⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn hF.continuousOn
      apply Integrable.of_bound (phase_actual_tensor_pair_measurable hUm hF.measurable).aestronglyMeasurable (CB*max 0 M')
      filter_upwards [round_support n] with x hx
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hUb x hx)
        ((hM' x (mem_sphere_zero_iff_norm.mpr hx)).trans (le_max_right _ _)) (norm_nonneg _) hCB)
    have hYsm := (smoothTangentRankThree Y).1
    have hQsm := rankThreeRotationHeat_contDiff hn l.toNNReal hYsm
    have hSplit : a=roundRankThreePair n U Y.val-roundRankThreePair n U (rankThreeRotationHeat hn l.toNNReal Y.val) := by
      unfold a roundRankThreePair
      rw [← integral_sub (hPairI _ hYsm.continuous) (hPairI _ hQsm.continuous)]
      apply integral_congr_ae
      exact ae_of_all _ fun x=>by change ⟪U x,(Y.val-rankThreeRotationHeat hn l.toNNReal Y.val) x⟫_ℝ=_;rw [Pi.sub_apply,inner_sub_right]
    rw [hSplit,hDecomp]
    ring
  · exact (sq_abs a ▸ hSmoothing Y hY)
  · have hGd := actual_phase_center_good_integrated hn h hl N hm hG hw hρ.1 hd.measurable hdTan hNm hB' hρ.2 hDb hFm hD hR₀ hGood Z
    change |b₀|^2≤R₀*V*(∫ x,phaseCenterEnergyDensity ρ A m G d x ∂round n) at hGd
    rw [sq_abs] at hGd
    exact hGd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hV hR₀) hEg
      (integral_nonneg_of_ae (phaseCenterEnergyDensity_nonneg (m:=m) h hG d)) (mul_nonneg hR₀ ht.le))
  · have hBd := actual_phase_center_bad_integrated hn h hl N hm₁ hG hw hρ₁.1 hd.measurable hdTan
      hNm hB' hρ₁.2 hDb hFm₁ hD hB₀ hMass Z
    change |c₀|^2≤B₀*V*(∫ x,phaseCenterEnergyDensity ρ A m₁ G d x*
      heatApply (kernel n) l (D.indicator (fun _=>1)) x ∂round n) at hBd
    rw [sq_abs] at hBd
    have hE : 0≤∫ x,phaseCenterEnergyDensity ρ A m₁ G d x*
      heatApply (kernel n) l (D.indicator (fun _=>1)) x ∂round n := by
      apply integral_nonneg_of_ae
      filter_upwards [phaseCenterEnergyDensity_nonneg (m:=m₁) h hG d,round_support n] with x hx hx'
      exact mul_nonneg hx (round_heat_apply_nonnegative_ae hn hl hx' (ae_of_all _ fun y=>by
        by_cases hy:y∈D <;> simp [hy]))
    exact hBd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hV hB₀) hEb hE (mul_nonneg hB₀ ht.le))
  · have hRd := actual_phase_residual_center_pair hn p h hl ht hs hH hC N hm₂ he hM hMe hm₂B heB hS hD hm₂S hm₂e hHeat
      hd.measurable hdTan hB' hDb Z
    change |d₀|^2≤(C^2*s)*(H/(1-Real.exp (-1)))*(t⁻¹+l⁻¹)*V*
      (∫ x in S,ρ x*⟪A x (d x),d x⟫_ℝ ∂round n) at hRd
    rw [sq_abs] at hRd
    have hE : 0≤∫ x in S,ρ x*⟪A x (d x),d x⟫_ℝ ∂round n :=
      integral_nonneg_of_ae (ae_restrict_of_ae ((round_support n).mono fun x hx=>
        mul_nonneg (h.2.2.2 x hx).1.le ((h.2.2.2 x hx).2.1.2.2.1 _)))
    have hA : 0≤(C^2*s)*(H/(1-Real.exp (-1)))*(t⁻¹+l⁻¹) := by positivity
    refine hRd.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hV hA) hEorig hE (mul_nonneg hA ht.le)).trans_eq ?_)
    field_simp [ht.ne',hl.ne']
    <;> ring
  · have hM := actual_phase_mean_pair_bound hn h ht hl N hw hD Z hXm hXT hCx hXb
    change |e₀|≤Real.sqrt 2*roundTangentDualNorm n t X*Real.sqrt ((1/2+l/t)/l)*Real.sqrt V at hM
    have hM2 := pow_le_pow_left₀ (abs_nonneg _) hM 2
    rw [sq_abs,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),
      Real.sq_sqrt (by positivity : 0≤(1/2+l/t)/l),Real.sq_sqrt hV₀] at hM2
    refine hM2.trans ((mul_le_mul_of_nonneg_left hV (by positivity)).trans_eq ?_)
    change _=2*(1/2+l/t)*t/l*(roundTangentDualNorm n t X)^2
    ring

end YauGap.Recovery
