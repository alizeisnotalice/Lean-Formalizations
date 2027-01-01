module

public import Gap.Endpoint.CommonAveragedSpatial
public import Gap.Moving.SaturatedGradientPoint

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Endpoint YauGap.Heat YauGap.Recovery
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_saturated_gradient_point (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {l : ℝ} (hl : 0 < l) (hlU : l ≤ Q.U)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let H := Q.raw
    let m := activeSaturation s H
    let E := l*deriv (fun r => m r x) l+48*m l x
    ‖gradS (m l) x‖^2 ≤ 32*E*H l x := by
  let H := Q.raw
  let m := activeSaturation s H
  let E := l*deriv (fun r => m r x) l+48*m l x
  change ‖gradS (m l) x‖^2 ≤ 32*E*H l x
  have hSat := Q.saturation_bounds hs hx ⟨hl,hlU⟩
  have hM₀ : 0 < m l x := hSat.1
  have hLate := hSat.2.2.2.1
  change l*(‖gradS (m l) x‖^2/m l x) ≤ 32*E at hLate
  have hCeil := scaleCeiling_pos hs hl
  have hR : 0 ≤ H l x := (Q.raw_pos hs hx ⟨hl,hlU⟩).le
  have hSmall : m l x ≤ l*H l x := by
    change scaleCeiling s l*heatCutoff (l*H l x/scaleCeiling s l) ≤ l*H l x
    have hh := heatCutoff_le_input (div_nonneg (mul_nonneg hl.le hR) hCeil.le)
    exact (mul_le_mul_of_nonneg_left hh hCeil.le).trans_eq (by field_simp [hCeil.ne'])
  have h₀ := mul_le_mul_of_nonneg_right hLate hM₀.le
  rw [mul_assoc,div_mul_cancel₀ _ hM₀.ne'] at h₀
  have hE : 0 ≤ 32*E := (mul_nonneg hl.le (div_nonneg (sq_nonneg _) hM₀.le)).trans hLate
  have h := h₀.trans (mul_le_mul_of_nonneg_left hSmall hE)
  rw [show 32*E*(l*H l x)=l*(32*E*H l x) by ring] at h
  exact le_of_mul_le_mul_left h hl


set_option maxHeartbeats 1250000 in
/-- The common saturated tail has the actual Cauchy–Schwarz estimate
with the moving scale in the first factor. -/
theorem common_tail_gradient_budget (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t L : ℝ} (ht : 0 < t) (htL : t ≤ L) (hLU : L ≤ Q.U)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let U := Q.U
    let H := Q.raw
    let m := activeSaturation s H
    let v := Q.scale
    ‖∫ l in Ioc L U, (timeKernel t l/l) • gradS (m l) x‖^2 ≤
      48*v t x*(∫ l in Ioc L U, (timeKernel t l/l)*H l x) := by
  let U := Q.U
  let H := Q.raw
  let m := activeSaturation s H
  let v := Q.scale
  let Γ := fun l y => m l y/l^97
  let W := fun l => timeKernel t l/l
  let E := fun l => l*deriv (fun r => m r x) l+48*m l x
  let F := fun l => (t^96)*(E l/l^97)
  let B := fun l => (t^96/l^97)*H l x
  let Z := fun l => W l • gradS (m l) x
  let I := Ioc L U
  let J := Icc t U
  have htU := htL.trans hLU
  have hI (l : ℝ) (hl : l ∈ I) : l ∈ J := ⟨htL.trans hl.1.le,hl.2⟩
  have hJets := Q.cutoff_jets hs ht
  let K := fun p : Amb n × ℝ => fderiv ℝ (Γ p.2) p.1
  have hJF : ContinuousOn K (univ ×ˢ J) := hJets.2.2.1
  let j := fun l : ℝ => (x,l)
  have hj : Continuous j := continuous_const.prodMk continuous_id
  have hjS : MapsTo j J (univ ×ˢ J) := fun l hl => ⟨mem_univ x,hl⟩
  have hΓ : ContinuousOn (K ∘ j) J := hJF.comp hj.continuousOn hjS
  let D := (proj x).comp ((toDual ℝ (Amb n)).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hΓG : ContinuousOn (fun l => gradS (Γ l) x) J := by
    change ContinuousOn (D ∘ (K ∘ j)) J
    exact D.continuous.comp_continuousOn hΓ
  have hEfull := Q.spatial_averaging_budget hs ht htU hx
    (fun l => m l x) (by left; rfl)
  change IntervalIntegrable (fun l => E l/l^97) volume t U ∧
    (∀ l ∈ J, 0 ≤ E l/l^97) ∧ 96*t^96*(∫ l in t..U, E l/l^97) ≤ 144*v t x at hEfull
  have hFw : ∀ l ∈ J, 0 ≤ F l := fun l hl => mul_nonneg (pow_nonneg ht.le _) (hEfull.2.1 l hl)
  have hFi : IntegrableOn F (Ioc t U) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le htU).mp hEfull.1).const_mul (t^96)
  have hAff : (∫ l in I, 32*F l) ≤ 48*v t x := by
    rw [integral_const_mul]
    have hi : I ⊆ Ioc t U := fun _ hl => ⟨htL.trans_lt hl.1,hl.2⟩
    have h := setIntegral_mono_set hFi ((ae_restrict_mem measurableSet_Ioc).mono
      (fun l hl => hFw l ⟨hl.1.le,hl.2⟩)) (ae_of_all _ hi)
    have hb : (∫ l in Ioc t U, F l) ≤ (3/2)*v t x := by
      rw [← intervalIntegral.integral_of_le htU,intervalIntegral.integral_const_mul]
      linarith only [hEfull.2.2]
    linarith only [h.trans hb]
  have hHc : ContinuousOn (fun l => H l x) J := fun l hl =>
    ((Q.raw_jets hs.le ht).2.1.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun r hr => ⟨mem_univ x,hr⟩)) l hl
  have hwc : ContinuousOn (fun l : ℝ => t^96/l^97) J :=
    continuousOn_const.div (continuous_id.pow 97).continuousOn (fun l hl => pow_ne_zero _ (ht.trans_le hl.1).ne')
  have hB : ContinuousOn B J := hwc.mul hHc
  have hBi : IntegrableOn B I :=
    (hB.integrableOn_compact isCompact_Icc).mono_set hI
  have hW (l : ℝ) (hl : l ∈ J) : W l = t^96/l^97 := by
    have hPos := ht.trans_le hl.1
    dsimp only [W]
    rw [timeKernel_eq_power ht.le hPos hl.1,div_pow,show l^97=l^96*l by ring]
    rw [div_div]
  have hZ (l : ℝ) (hl : l ∈ J) : Z l = t^96 • gradS (Γ l) x := by
    have hPos := ht.trans_le hl.1
    let c := (l^97)⁻¹
    have hm : ContDiff ℝ ∞ (m l) := by
      dsimp only [m,activeSaturation,movingRawWeight]
      exact contDiff_const.mul (heatCutoff_smooth.comp ((contDiff_const.mul
        ((Q.raw_jets hs.le ht).1 l hl)).div_const _))
    have hΓl : Γ l = c • m l := by funext y; dsimp only [Γ,c]; simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
    change W l • gradS (m l) x = _
    rw [hW l hl,hΓl,congrFun (gradS_smul c hm) x,Pi.smul_apply,smul_smul]
    rfl
  have hZi : IntegrableOn Z I :=
    ((hΓG.const_smul (t^96)).integrableOn_compact isCompact_Icc |>.mono_set hI).congr_fun
      (fun l hl => (hZ l (hI l hl)).symm) measurableSet_Ioc
  have hav := ae_restrict_mem (μ := volume) (s := I) measurableSet_Ioc
  have hFp : 0 ≤ᵐ[volume.restrict I] fun l => 32*F l :=
    hav.mono fun l hl => mul_nonneg (by norm_num) (hFw l (hI l hl))
  have hBp : 0 ≤ᵐ[volume.restrict I] B := hav.mono fun l hl =>
    mul_nonneg (by have hl₀ := ht.trans_le (hI l hl).1; positivity)
      (Q.raw_pos hs hx ⟨ht.trans_le (hI l hl).1,(hI l hl).2⟩).le
  have hPoint : ∀ᵐ l ∂volume.restrict I, ‖Z l‖^2 ≤ (32*F l)*B l := by
    filter_upwards [hav] with l hl
    have hj := hI l hl
    have hPos := ht.trans_le hj.1
    have hGeom := common_saturated_gradient_point Q hs hPos hj.2 hx
    change ‖gradS (m l) x‖^2 ≤ 32*E l*H l x at hGeom
    change ‖W l • gradS (m l) x‖^2 ≤ (32*((t^96)*(E l/l^97)))*((t^96/l^97)*H l x)
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hW l hj]
    exact (mul_le_mul_of_nonneg_left hGeom (sq_nonneg _)).trans_eq (by ring)
  have hSub : I ⊆ Ioc t U := fun l hl => ⟨htL.trans_lt hl.1,hl.2⟩
  have hFI : IntegrableOn (fun l => 32*F l) I := (hFi.mono_set hSub).const_mul 32
  have hS := integral_norm_sq_le_score_product hZi hFI hBi hFp hBp hPoint
  have hEq : (∫ l in I, B l) = ∫ l in I, W l*H l x := by
    apply integral_congr_ae
    exact hav.mono fun l hl => by dsimp only [B]; rw [hW l (hI l hl)]
  have hout := hS.trans (mul_le_mul_of_nonneg_right hAff (integral_nonneg_of_ae hBp))
  rw [hEq] at hout
  exact hout

end YauGap.Geometry
