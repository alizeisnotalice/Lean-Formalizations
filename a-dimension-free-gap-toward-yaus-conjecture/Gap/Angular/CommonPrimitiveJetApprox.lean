module

public import Gap.Angular.CommonPrimitiveBorel
public import Gap.Angular.UniformVolumeHOne
public import Gap.Angular.WeakSmoothComposition
public import Gap.Angular.PrimitiveJetImproper

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Limit YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 400000 in
/-- Uniform smooth first jets for the primitive of the true common positive
scale. The finite physical source list remains fixed while taking the
uniform approximation. -/
theorem actual_common_primitive_uniform_jet_approx {hn : 0 < n} {p : RoundDensityBounds ρ}
    {h : SmoothPair ρ A} {s : ℝ} {ι : Type*} (Q : CommonPhysicalSources hn p h s ι)
    (hs : 0 < s) {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x, ‖x‖ = Real.sqrt n →
        |scalePrimitive Q.scale t x-f x| ≤ δ ∧ ‖scalePrimitiveGradient Q.scale t x-gradS f x‖ ≤ δ := by
  classical
  let U := Q.U
  let v := Q.scale
  let μ := volume.restrict (Ioo (0:ℝ) t)
  let V l x := l⁻¹*v l x
  let G l x := l⁻¹ • gradS (v l) x
  let J l x := (V l x,G l x)
  have hU : 0 < U := Q.U_pos
  have htU' : t < U := by unfold U; linarith only [ht,htU]
  have hlU (l : ℝ) (hl : l ∈ Ioo 0 t) : 2*l ≤ U := by unfold U; linarith only [htU,hl.2]
  have hB (i : ι) (hi : i ∈ Q.indices) : ∃ B ≥ 0, ∀ r ∈ Ioc 0 U, ∀ x, ‖x‖ = Real.sqrt n →
      (Q.component i).density r x ≤ B := by
    let O := Q.component i
    obtain ⟨B,hB,hBd⟩ := common_component_density_bounded hn p h hs O.ε_pos O.b_nonneg O.M_nonneg
      O.u O.q O.source_bound O.obstacle_eq
    exact ⟨B,hB,fun r hr x hx ↦ hBd r ⟨hr.1,hr.2.trans (Q.within_times i hi)⟩ x hx⟩
  choose B hB₀ hB₁ using hB
  let B' i := if hi : i ∈ Q.indices then B i hi else 0
  let Btotal := ∑ i ∈ Q.indices,Q.c i*B' i
  have hBtotal : 0 ≤ Btotal := Finset.sum_nonneg (fun i hi ↦ mul_nonneg (Q.positive i hi).le
    (by simpa only [B',dite_eq_left hi] using hB₀ i hi))
  let K := (96/95 : ℝ)*max (2*Btotal) (s/U^49)
  have hK : 0 ≤ K := mul_nonneg (by norm_num) ((mul_nonneg (by norm_num) hBtotal).trans (le_max_left _ _))
  have hK_v (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (l : ℝ) (hl : 0 < l) : v l x ≤ K*l := by
    obtain ⟨hdM,hdP,_,_⟩ := Q.density_measurable_bounded hs hx
    refine movingScale_linear_bound_of_bounded_density hs hU hBtotal hl hdM hdP (fun r hr ↦ ?_)
    rw [CommonPhysicalSources.density,ite_eq_left hr]
    exact Finset.sum_le_sum (fun i hi ↦ mul_le_mul_of_nonneg_left
      (by simpa only [B',dite_eq_left hi] using hB₁ i hi r hr x hx) (Q.positive i hi).le)
  have hV_bdd (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (l : ℝ) (hl : l ∈ Ioo 0 t) : ‖V l x‖ ≤ K := by
    have hp := (Q.temporal hs hx hl.1 (hlU l hl)).1
    change ‖l⁻¹*v l x‖ ≤ K
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hl.1.le) hp.le)]
    exact (mul_le_mul_of_nonneg_left (hK_v x hx l hl.1) (inv_nonneg.mpr hl.1.le)).trans_eq (by
      rw [← mul_assoc,mul_comm l⁻¹ K,mul_assoc,inv_mul_cancel₀ hl.1.ne',mul_one])
  let A l := (68*K)*l^(-(1/2 : ℝ))
  have hA : Integrable A μ := ((intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr (by norm_num)).const_mul _
  have hG_bdd (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (l : ℝ) (hl : l ∈ Ioo 0 t) : ‖G l x‖ ≤ A l := by
    have hp := (Q.temporal hs hx hl.1 (hlU l hl)).1
    have hg := (Q.spatial hs hl.1 (hl.2.trans htU').le hx).1
    change l*‖gradS (v l) x‖^2 ≤ 4608*(v l x)^2 at hg
    have hr := Real.sqrt_pos.mpr hl.1
    have he : ‖gradS (v l) x‖ ≤ 68*(v l x)/Real.sqrt l := by
      apply (le_div_iff₀ hr).mpr
      have hq : (‖gradS (v l) x‖*Real.sqrt l)^2 ≤ (68*v l x)^2 := by
        rw [mul_pow,Real.sq_sqrt hl.1.le,mul_comm (‖gradS (v l) x‖^2)]
        nlinarith only [hg,sq_nonneg (v l x)]
      exact le_of_sq_le_sq hq (mul_nonneg (by norm_num) hp.le)
    unfold G
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hl.1.le)]
    have h₁ := mul_le_mul_of_nonneg_left (he.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hK_v x hx l hl.1) (by norm_num)) hr.le)) (inv_nonneg.mpr hl.1.le)
    refine h₁.trans_eq ?_
    dsimp [A]
    rw [Real.rpow_neg hl.1.le,← Real.sqrt_eq_rpow]
    field_simp [hl.1.ne',hr.ne']
  let Dom l := K+A l
  have hDomI : IntegrableOn Dom (Ioo 0 t) := (integrableOn_const (measure_Ioo_lt_top.ne) (C := K)).add hA
  have hDom (l : ℝ) (hl : l ∈ Ioo 0 t) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      ‖J l x‖ ≤ Dom l := by
    change max ‖V l x‖ ‖G l x‖ ≤ K+A l
    exact max_le ((hV_bdd x hx l hl).trans (le_add_of_nonneg_right
      (show 0 ≤ A l from mul_nonneg (mul_nonneg (by norm_num) hK) (Real.rpow_nonneg hl.1.le _))))
      ((hG_bdd x hx l hl).trans (le_add_of_nonneg_left hK))
  have hVal (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : IntegrableOn (fun l ↦ V l x) (Ioo 0 t) := by
    have hcont : ContinuousOn (fun l ↦ V l x) (Ioo 0 t) := by
      intro l hl
      have hv := Q.scale_hasDerivAt hs hx hl.1 (hl.2.trans htU')
      exact ((continuousAt_id.inv₀ hl.1.ne').mul hv.continuousAt).continuousWithinAt
    apply (integrableOn_const (measure_Ioo_lt_top.ne) (C := K)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo)
    exact (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono (fun l hl ↦ hV_bdd x hx l hl)
  have hGint (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : IntegrableOn (fun l ↦ G l x) (Ioo 0 t) := by
    let A₀ (l : ℝ) := if l ∈ Ioc 0 U then gradS (v l) x else (0:Amb n)
    have hA₀ : Measurable A₀ := (common_scale_gradient_borel Q hs).comp (measurable_id.prodMk measurable_const)
    have hF₀ : Measurable (fun l : ℝ ↦ l⁻¹ • A₀ l) := measurable_inv.smul hA₀
    have heq : (fun l : ℝ ↦ l⁻¹ • A₀ l) =ᵐ[μ] fun l ↦ G l x :=
      (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun l hl ↦ by
        have hh : l ∈ Ioc 0 U := ⟨hl.1,(hl.2.trans htU').le⟩
        change l⁻¹ • (if l ∈ Ioc 0 U then gradS (v l) x else 0) = l⁻¹ • gradS (v l) x
        rw [ite_eq_left hh]
    exact hA.mono' (hF₀.aestronglyMeasurable.congr heq)
      ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono (fun l hl ↦ hG_bdd x hx l hl))
  have hJint (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : IntegrableOn (fun l ↦ J l x) (Ioo 0 t) :=
    (hVal x hx).prodMk (hGint x hx)
  have hJ (a : ℝ) (ha : a ∈ Ioo 0 t) :
      ContinuousOn (Function.uncurry J) (Icc a t ×ˢ Metric.sphere (0:Amb n) (Real.sqrt n)) := by
    have hV := common_moving_scale_jet_continuousOn Q hs ha.1 (ha.2.trans htU').le
    let S := Icc a t ×ˢ Metric.sphere (0:Amb n) (Real.sqrt n)
    have hC := hV.comp continuous_swap.continuousOn
      (show MapsTo Prod.swap S (univ ×ˢ Icc a U) from fun x hx ↦ ⟨mem_univ _,hx.1.1,hx.1.2.trans htU'.le⟩)
    have hI : ContinuousOn (fun z : ℝ × Amb n ↦ z.1⁻¹) S :=
      continuousOn_fst.inv₀ (fun x hx ↦ (ha.1.trans_le hx.1.1).ne')
    exact (hI.mul (continuous_fst.comp_continuousOn hC)).prodMk (hI.smul (continuous_snd.comp_continuousOn hC))
  have hApprox (l : ℝ) (hl : l ∈ Ioc 0 t) (e : ℝ) (he : 0 < e) :
      ∃ f : SmoothSphereTests n, ∀ x, ‖x‖ = Real.sqrt n → ‖J l x-firstSmoothJet x f‖ ≤ e := by
    obtain ⟨f,hf,hAp⟩ := Q.smooth_approx hs hl.1 (hl.2.trans htU'.le) (mul_pos hl.1 he)
    let g : SmoothSphereTests n := ⟨f,hf⟩
    refine ⟨l⁻¹ • g,?_⟩
    intro x hx
    rw [map_smul]
    have heq : J l x = l⁻¹ • (v l x,gradS (v l) x) := rfl
    rw [heq,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hl.1.le)]
    have hN : ‖(v l x,gradS (v l) x)-firstSmoothJet x g‖ ≤ l*e := by
      change max |v l x-f x| ‖gradS (v l) x-gradS f x‖ ≤ l*e
      exact max_le (hAp x hx).1 (hAp x hx).2.1
    refine (mul_le_mul_of_nonneg_left hN (inv_nonneg.mpr hl.1.le)).trans_eq ?_
    rw [← mul_assoc,inv_mul_cancel₀ hl.1.ne',one_mul]
  obtain ⟨f,hf⟩ := smooth_primitive_jet_improper ht J Dom hDomI hDom hJint hJ hApprox hδ
  refine ⟨f.val,SmoothSphereTests.smooth f,?_⟩
  intro x hx
  have h₁ := ((ContinuousLinearMap.fst ℝ ℝ (Amb n)).integral_comp_comm (hJint x hx)).symm
  have h₂ := ((ContinuousLinearMap.snd ℝ ℝ (Amb n)).integral_comp_comm (hJint x hx)).symm
  change (∫ l in Ioo 0 t,J l x).1 = ∫ l in Ioo 0 t,V l x at h₁
  change (∫ l in Ioo 0 t,J l x).2 = ∫ l in Ioo 0 t,G l x at h₂
  have heq : (∫ l in Ioo 0 t,J l x) = (scalePrimitive v t x,scalePrimitiveGradient v t x) := by
    apply Prod.ext
    · rw [h₁]
      apply integral_congr_ae
      exact ae_of_all _ fun l ↦ by unfold V; ring
    · exact h₂
  have hh := hf x hx
  rw [heq] at hh
  change max |scalePrimitive v t x-f.val x| ‖scalePrimitiveGradient v t x-gradS f.val x‖ ≤ δ at hh
  exact max_le_iff.mp hh

end YauGap.Geometry
