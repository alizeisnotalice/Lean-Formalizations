module

public import Gap.Geometry.CommonAuxiliaryTimeBudget
public import Gap.Geometry.CommonAuxiliaryJets
public import Gap.Moving.MovingScoreCS
public import Gap.Geometry.CommonCutoffEnergyIdentity

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_auxiliary_gradient_time_continuous (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {a b : ℝ} (ha : 0 < a) (hb : b ≤ Q.U) (x : Amb n) :
    ContinuousOn (fun l => gradS (commonHeatedCorrection Q l) x) (Icc a b) := by
  let T := (proj x).comp (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hMap : MapsTo (fun l : ℝ => (x,l)) (Icc a b) (univ ×ˢ Icc a Q.U) :=
    fun l hl => ⟨mem_univ x,hl.1,hl.2.trans hb⟩
  have hh := (common_auxiliary_jets Q hs ha).2.comp
    (continuous_const.prodMk continuous_id).continuousOn hMap
  exact T.continuous.comp_continuousOn hh

set_option maxHeartbeats 1350000 in
theorem common_short_auxiliary_gradient_budget (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t C₀ : ℝ} (ht : 0 < t) (hC : 0 < C₀) (htCut : t ≤ 2*cutoffTime t)
    (htU : 2*t ≤ Q.U) (hCut : 4*cutoffTime t ≤ Q.U)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hv : Q.scale t x ≤ C₀*s) :
    let H := commonHeatedCorrection Q
    ‖∫ l in Ioo 0 t,gradS (H l) x‖^2 ≤ 6*Q.scale t x*(∫ l in Ioo 0 t,H l x/l) := by
  intro H
  let τ := weighted ρ
  let U := Q.U
  let v := Q.scale
  let w l := l*H l x
  let E l := H l x/l
  let Z l := gradS (H l) x
  let J := Ioo 0 t
  let B := commonCorrectionCap Q*p.upper
  have htU' : t < U := by dsimp only [U]; linarith only [ht,htU]
  have hHR (l : ℝ) (hl : 0 < l) (hlt : l ≤ t) : 0 ≤ H l x ∧ H l x ≤ B*l^4 :=
    ⟨(common_auxiliary_score Q hl (hlt.trans htU'.le) hx).2.1,
      (common_raw_gradient_cap Q hs ⟨hl,hlt.trans htU'.le⟩ hx).2.2⟩
  have hDer (l : ℝ) (hl : l ∈ J) :
      HasDerivAt w (deriv w l) l ∧ 0 ≤ deriv w l ∧
        ‖Z l‖^2 ≤ (4*deriv w l)*E l := by
    obtain ⟨hd,hP,hp,hG⟩ := common_auxiliary_score Q hl.1 (hl.2.trans htU').le hx
    have hW := (hasDerivAt_id l).mul hd.hasDerivAt
    change HasDerivAt w (1*H l x+l*deriv (fun r => H r x) l) l at hW
    have hEq := hW.deriv
    refine ⟨hEq.symm ▸ hW,by rw [hEq]; exact add_nonneg (mul_nonneg zero_le_one hP) (mul_nonneg hl.1.le hp),hG.trans ?_⟩
    rw [hEq]
    change 4*H l x*deriv (fun r => H r x) l ≤ (4*(1*H l x+l*deriv (fun r => H r x) l))*(H l x/l)
    have hNon : 0 ≤ 4*H l x^2/l := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hl.1.le
    calc
      _ ≤ 4*H l x*deriv (fun r => H r x) l+4*H l x^2/l := le_add_of_nonneg_right hNon
      _ = _ := by field_simp [hl.1.ne']; ring
  have hQ0 : w 0 = 0 := by unfold w; exact zero_mul _
  have hQc : ContinuousOn w (Icc 0 t) := by
    intro l hl
    rcases eq_or_lt_of_le hl.1 with h₀|h₀
    · subst l
      rw [ContinuousWithinAt,hQ0,tendsto_iff_dist_tendsto_zero]
      simp_rw [dist_zero_right]
      have hPoly : Continuous (fun l : ℝ => B*l^5) := by fun_prop
      have hh := hPoly.continuousAt.continuousWithinAt (s := Icc (0:ℝ) t) (x := 0)
      have hL : Tendsto (fun l : ℝ => B*l^5) (𝓝[Icc 0 t] 0) (𝓝 0) := by simpa only [zero_pow (by norm_num : 5 ≠ 0),mul_zero] using hh.tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL
        (Eventually.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [self_mem_nhdsWithin (s := Icc (0:ℝ) t) (a := (0:ℝ))] with l hl
      rcases eq_or_lt_of_le hl.1 with he|he
      · rw [← he,hQ0]; simp
      · have h := hHR l he hl.2
        change ‖l*H l x‖ ≤ B*l^5
        rw [Real.norm_of_nonneg (mul_nonneg he.le h.1)]
        exact (mul_le_mul_of_nonneg_left h.2 he.le).trans_eq (by ring)
    · rcases lt_or_eq_of_le hl.2 with hl'|he
      · exact (hDer l ⟨h₀,hl'⟩).1.continuousAt.continuousWithinAt
      · subst l
        have hh := common_auxiliary_score Q ht htU'.le hx
        exact (continuousAt_id.mul hh.1.continuousAt).continuousWithinAt
  have hMono : MonotoneOn w (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hQc
      (fun l hl => (hDer l (by simpa only [interior_Icc] using hl)).1.differentiableAt.differentiableWithinAt)
    intro l hl
    exact (hDer l (by simpa only [interior_Icc] using hl)).2.1
  have hMono' : MonotoneOn w (uIcc 0 t) := by simpa only [uIcc_of_le ht.le] using hMono
  have hDI := hMono'.intervalIntegrable_deriv
  have hFt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hQc (fun l hl => (hDer l hl).1) hDI
  rw [intervalIntegral.integral_of_le ht.le,← restrict_Ioo_eq_restrict_Ioc,hQ0,sub_zero] at hFt
  have hI : IntegrableOn (deriv w) J := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le] at hDI
    unfold IntegrableOn at hDI ⊢
    rwa [restrict_Ioo_eq_restrict_Ioc]
  have hW (l : ℝ) (hl : l ∈ J) : ContinuousAt E l :=
    ((common_auxiliary_score Q hl.1 (hl.2.trans htU').le hx).1.continuousAt).div continuousAt_id hl.1.ne'
  have hEi : IntegrableOn E J := by
    have ha := ((continuous_id.pow 3).const_mul B).continuousOn.integrableOn_compact
      (μ := volume) (isCompact_Icc (a := (0:ℝ)) (b := t))
    refine (ha.mono_set Ioo_subset_Icc_self).mono'
      ((show ContinuousOn E J from fun l hl => (hW l hl).continuousWithinAt).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    have h := hHR l hl.1 hl.2.le
    change ‖H l x/l‖ ≤ B*l^3
    rw [Real.norm_of_nonneg (div_nonneg h.1 hl.1.le)]
    exact (div_le_div_of_nonneg_right h.2 hl.1.le).trans_eq (by field_simp)
  have hZc : ContinuousOn Z J := by
    intro l hl
    have hGc := common_auxiliary_gradient_time_continuous Q hs (half_pos hl.1) htU'.le x
    change ContinuousOn Z (Icc (l/2) t) at hGc
    exact ((hGc l ⟨(half_lt_self hl.1).le,hl.2.le⟩).continuousAt
      (Icc_mem_nhds (half_lt_self hl.1) hl.2)).continuousWithinAt
  let C₁ := (commonWeightCap Q+commonCorrectionCap Q*Q.U^4)*p.upper
  have hD₀ : IntegrableOn (fun l => C₁*l^(-(1/2:ℝ))) J :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr (by norm_num)).const_mul _
  have hZi : IntegrableOn Z J := by
    refine hD₀.mono' (hZc.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    have h := (common_raw_gradient_cap Q hs ⟨hl.1,(hl.2.trans htU').le⟩ hx).2.1
    change ‖Z l‖ ≤ C₁/Real.sqrt l at h
    rw [Real.rpow_neg hl.1.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv]
    exact h
  have hPos := ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo
  have hCs := integral_norm_sq_le_score_product hZi (hI.const_mul 4) hEi
    (hPos.mono fun l hl => mul_nonneg (by norm_num) (hDer l hl).2.1)
    (hPos.mono fun l hl => div_nonneg (hHR l hl.1 hl.2.le).1 hl.1.le)
    (hPos.mono fun l hl => (hDer l hl).2.2)
  have hLin := (actual_common_central_early_linear Q hs ht hC htU hCut htSmall hSmall
    hx hv t ⟨ht,htCut⟩).1
  obtain ⟨hdM,hdP,_,_⟩ := Q.density_measurable_bounded hs hx
  have hMono (l : ℝ) (hl : l ∈ Icc t Q.U) : t*Q.density t x ≤ l*Q.density l x :=
    (le_mul_of_one_le_left (mul_nonneg ht.le (hdP t ht))
      (Real.one_le_rpow ((one_le_div ht).mpr hl.1) (by norm_num : (0:ℝ) ≤ 199/400))).trans
        (Q.density_growth hs.le hx ht hl.1 hl.2)
  have hUpper := movingScale_raw_le_of_small_ceiling hs hdP hdM ht htU'.le hMono hLin
  have hQBound : w t ≤ (3/2)*v t x := by
    have hWi := commonWeight_integrable Q hs.le
    have hRi := (Q.correction_integral_bound (show t ∈ Ioc 0 Q.U from ⟨ht,htU'.le⟩)).1
    have hr : H t x ≤ Q.density t x := by
      rw [Q.density_eq_stressHeat hs.le ⟨ht,htU'.le⟩]
      exact stressHeatApply_mono hn ht hx pair.2.2.1.2.1 hRi (hWi.add hRi)
        (ae_of_all _ fun y => le_add_of_nonneg_left ((Q.weight_bounded hs.le).1 y))
    exact (mul_le_mul_of_nonneg_left hr ht.le).trans hUpper
  change ‖∫ l in J, Z l‖^2 ≤ (∫ l in J, 4*deriv w l)*(∫ l in J, E l) at hCs
  rw [integral_const_mul,hFt] at hCs
  have hEP := integral_nonneg_of_ae (hPos.mono fun l hl => div_nonneg (hHR l hl.1 hl.2.le).1 hl.1.le)
  exact hCs.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQBound (by norm_num)) hEP).trans_eq (by ring))


set_option maxHeartbeats 1100000 in
theorem common_early_auxiliary_gradient_budget (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t L C₀ : ℝ} (ht : 0 < t) (hC : 0 < C₀)
    (htL : t ≤ L) (hL : L ≤ 2*cutoffTime t) (htU : 2*t ≤ Q.U) (hCut : 4*cutoffTime t ≤ Q.U)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hv : Q.scale t x ≤ C₀*s) :
    let H := commonHeatedCorrection Q
    ‖∫ l in Ioc t L,((t/l)^96) • gradS (H l) x‖^2 ≤
      10*Q.scale t x*(∫ l in Ioc t L,(t/l)^96*H l x/l) := by
  intro H
  let v := Q.scale
  let P l := H l x
  let w l := l*P l
  let k l := (t/l)^96
  let Z l := k l • gradS (H l) x
  let F l := 4*(k l*deriv w l)
  let B l := k l*(P l/l)
  let J := Ioc t L
  change ‖∫ l in J,Z l‖^2 ≤ 10*v t x*(∫ l in J,k l*P l/l)
  have hLU : L ≤ Q.U := by
    have hL₀ := ht.trans_le htL
    linarith only [hCut,hL,hL₀]
  have hK₀ : ContinuousOn (fun l : ℝ => t/l) (Icc t L) := continuousOn_const.div continuousOn_id
    (fun l hl => (ht.trans_le hl.1).ne')
  have hK : ContinuousOn k (Icc t L) := hK₀.pow 96
  have hZc := hK.smul (common_auxiliary_gradient_time_continuous Q hs ht hLU x)
  have hZi : IntegrableOn Z J := (hZc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hD l (hl : l ∈ Icc t L) := common_auxiliary_score Q (ht.trans_le hl.1) (hl.2.trans hLU) hx
  have hPc : ContinuousOn P (Icc t L) := fun l hl => (hD l hl).1.continuousAt.continuousWithinAt
  have hBc : ContinuousOn B (Icc t L) := hK.mul (hPc.div continuousOn_id (fun l hl => (ht.trans_le hl.1).ne'))
  have hBi : IntegrableOn B J := (hBc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hM₀ := common_auxiliary_time_budget Q hs ht hC htL hL htU hCut htSmall hSmall hx hv
  have hFi : IntegrableOn F J :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htL).mp (hM₀.1.const_mul 4)
  have hFbound : (∫ l in J, F l) ≤ 10*v t x := by
    rw [← intervalIntegral.integral_of_le htL,intervalIntegral.integral_const_mul]
    linarith only [hM₀.2.2]
  have hae := ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioc
  have hp (l : ℝ) (hl : l ∈ J) : 0 < l := ht.trans hl.1
  have hj {l : ℝ} (hl : l ∈ J) : l ∈ Icc t L := Ioc_subset_Icc_self hl
  have hk (l : ℝ) (hl : l ∈ J) : 0 ≤ k l := pow_nonneg (div_nonneg ht.le (hp l hl).le) _
  have hFp : 0 ≤ᵐ[volume.restrict J] F := hae.mono fun l hl =>
    mul_nonneg (by norm_num) (mul_nonneg (hk l hl) (hM₀.2.1 l (hj hl)))
  have hBp : 0 ≤ᵐ[volume.restrict J] B := hae.mono fun l hl =>
    mul_nonneg (hk l hl) (div_nonneg (hD l (hj hl)).2.1 (hp l hl).le)
  have hPt : ∀ᵐ l ∂volume.restrict J, ‖Z l‖^2 ≤ F l*B l := by
    filter_upwards [hae] with l hl
    have h₁ := (hD l (hj hl)).2.2.2
    change ‖gradS (H l) x‖^2 ≤ 4*P l*deriv P l at h₁
    have hPP : 0 ≤ P l := (hD l (hj hl)).2.1
    have hDer := (((hasDerivAt_id l).mul (hD l (hj hl)).1.hasDerivAt)).deriv
    change deriv w l = 1*P l+l*deriv P l at hDer
    have hPder : deriv P l ≤ deriv w l/l := by
      apply (le_div_iff₀ (hp l hl)).mpr
      rw [hDer]
      linarith only [hPP]
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hPder (mul_nonneg (by norm_num) hPP))
    change ‖k l • gradS (H l) x‖^2 ≤ (4*(k l*deriv w l))*(k l*(P l/l))
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    exact (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans_eq (by ring)
  have hOut := (integral_norm_sq_le_score_product hZi hFi hBi hFp hBp hPt).trans
    (mul_le_mul_of_nonneg_right hFbound (integral_nonneg_of_ae hBp))
  have hBint : (∫ l in J, B l) = ∫ l in J, k l*P l/l := by
    apply integral_congr_ae
    exact ae_of_all _ fun l => by change k l*(P l/l) = k l*P l/l; ring
  rwa [hBint] at hOut

end YauGap.Geometry
