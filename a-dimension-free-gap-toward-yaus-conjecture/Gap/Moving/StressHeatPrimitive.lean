module

public import Gap.Angular.PrimitiveJetImproper
public import Gap.Moving.AuxiliaryBandHeat
public import Gap.Moving.MeasureHeatVariance
public import Gap.Moving.MovingHeatJets

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric InnerProductSpace Function
open scoped ContDiff Topology ENNReal

namespace YauGap.Moving

open YauGap.Geometry YauGap.Heat YauGap.Limit

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def stressHeatPrimitive (τ : Measure (Amb n)) (f : Amb n → ℝ) (t L : ℝ) (x : Amb n) : ℝ :=
  ∫ l in Ioo 0 L, timeKernel t l*stressHeatApply τ f l x

def stressHeatPrimitiveGradient (τ : Measure (Amb n)) (f : Amb n → ℝ) (t L : ℝ) (x : Amb n) : Amb n :=
  ∫ l in Ioo 0 L, timeKernel t l • gradS (stressHeatApply τ f l) x

set_option maxHeartbeats 1800000 in
/-- The actual finite moving heat primitive of a bounded nonnegative charge,
and the integrated spherical gradient, have a common smooth first-jet
approximation. Fixed-input density bounds are used only for approximation. -/
theorem stressHeatPrimitive_uniform_jet (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {f : Lp ℝ 2 (weighted ρ)} {M : ℝ} (hM : 0 ≤ M)
    (h₀ : 0 ≤ᵐ[weighted ρ] (f : Amb n → ℝ)) (hF : ∀ᵐ y ∂weighted ρ, f y ≤ M)
    {t L : ℝ} (ht : 0 < t) (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Amb n → ℝ, ContDiff ℝ ∞ g ∧
      ∀ x, ‖x‖ = Real.sqrt n →
        |stressHeatPrimitive (weighted ρ) f t L x-g x| ≤ δ ∧
        ‖stressHeatPrimitiveGradient (weighted ρ) f t L x-gradS g x‖ ≤ δ := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let μ := τ.withDensity fun y => ENNReal.ofReal (f y)
  let C := M*p.upper
  let S := sphere (0:Amb n) (Real.sqrt n)
  let H := fun l => stressHeatApply τ (f : Amb n → ℝ) l
  let k := timeKernel t
  let G := fun l => k l • H l
  let J := fun l x => (k l*H l x,k l • gradS (H l) x)
  let D := fun l => C+C*l^(-(1/2:ℝ))
  have hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n :=
    (withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1
  obtain ⟨x₀,hx₀⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
  rw [Metric.mem_sphere,dist_zero_right] at hx₀
  have hC : 0 ≤ C := mul_nonneg hM ((p.lower_pos.le.trans (p.lower_le x₀ hx₀)).trans (p.le_upper x₀ hx₀))
  have hLe : μ ≤ ENNReal.ofReal M • τ := by
    rw [← withDensity_const]
    exact withDensity_mono (hF.mono fun _ hy => ENNReal.ofReal_le_ofReal hy)
  have hDom : μ ≤ ENNReal.ofReal C • round n := by
    refine hLe.trans ?_
    rw [show C = M*p.upper from rfl,ENNReal.ofReal_mul hM,mul_smul]
    gcongr
    exact p.weighted_le
  let : IsFiniteMeasure (ENNReal.ofReal C • round n) := ⟨by
    rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure μ := isFiniteMeasure_of_le _ hDom
  have hHi : Integrable (f : Amb n → ℝ) τ := (Lp.memLp f).integrable (by norm_num)
  have hHeat (l : ℝ) : measureHeat μ l = H l := funext fun x =>
    measureHeat_withDensity_real hHi.aestronglyMeasurable.aemeasurable h₀ l x
  have hH₀ (l : ℝ) (hl : 0 < l) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ H l x :=
    stressHeatApply_nonneg hn hl hx pair.2.2.1.2.1 h₀
  have hHB (l : ℝ) (hl : 0 < l) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : H l x ≤ C := by
    rw [← hHeat]
    exact measureHeat_le_of_le_smul_round hn hC hDom hl hx
  have hGB (l : ℝ) (hl : 0 < l) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      ‖gradS (H l) x‖ ≤ C*l^(-(1/2:ℝ)) := by
    have h := measureHeat_gradient_variance hn hμ hl hx
      (fun y hy => measureHeat_le_of_le_smul_round hn hC hDom (half_pos hl) hy)
    rw [hHeat] at h
    have hSq : l*‖gradS (H l) x‖^2 ≤ C^2 := h.trans
      ((mul_le_mul_of_nonneg_left (hHB l hl x hx) hC).trans_eq (by ring))
    rw [Real.rpow_neg hl.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.sqrt_pos.2 hl)).mpr
    apply (sq_le_sq₀ (by positivity) hC).mp
    rw [mul_pow,Real.sq_sqrt hl.le,mul_comm]
    exact hSq
  have hk₀ (l : ℝ) (hl : 0 < l) : 0 ≤ k l := by unfold k timeKernel; positivity
  have hk₁ (l : ℝ) : k l ≤ 1 := min_le_left _ _
  have hDI : IntegrableOn D (Ioo 0 L) :=
    (integrableOn_const (measure_Ioo_lt_top.ne) (C := C)).add
      (((intervalIntegral.integrableOn_Ioo_rpow_iff hL).mpr (by norm_num)).const_mul C)
  have hBd (l : ℝ) (hl : l ∈ Ioo 0 L) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      ‖J l x‖ ≤ D l := by
    have hA : 0 ≤ C*l^(-(1/2:ℝ)) := mul_nonneg hC (Real.rpow_nonneg hl.1.le _)
    change max ‖k l*H l x‖ ‖k l • gradS (H l) x‖ ≤ _
    rw [norm_mul,norm_smul,Real.norm_of_nonneg (hk₀ l hl.1),Real.norm_of_nonneg (hH₀ l hl.1 x hx)]
    exact max_le ((mul_le_of_le_one_left (hH₀ l hl.1 x hx) (hk₁ l)).trans
      ((hHB l hl.1 x hx).trans (le_add_of_nonneg_right hA)))
      ((mul_le_of_le_one_left (norm_nonneg _) (hk₁ l)).trans
        ((hGB l hl.1 x hx).trans (le_add_of_nonneg_left hC)))
  have hJC (a : ℝ) (ha : a ∈ Ioo 0 L) : ContinuousOn (uncurry J) (Icc a L ×ˢ S) := by
    have hJets := moving_heat_spatial_jets hn pair (U := L) ha.1 (F := fun _ => f) continuousOn_const
    let E := (univ : Set (Amb n)) ×ˢ Icc a L
    let T := (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv
    have hc : ContinuousOn (fun z : Amb n × ℝ => H z.2 z.1) E := hJets.1
    have hF' : ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (H z.2) z.1) E := hJets.2.1
    have hG' : ContinuousOn (fun z : Amb n × ℝ => gradS (H z.2) z.1) E :=
      (contDiff_roundProj.continuous.comp_continuousOn continuousOn_fst).clm_apply
        (T.continuous.comp_continuousOn hF')
    let Q := Icc a L ×ˢ S
    have hkC : ContinuousOn (fun l => k l) (Icc a L) := by
      have he : ContinuousOn (fun l : ℝ => t/l) (Icc a L) :=
        continuousOn_const.div continuousOn_id (fun l hl => (ha.1.trans_le hl.1).ne')
      have h₁ : ContinuousOn (fun _ : ℝ => (1:ℝ)) (Icc a L) := continuousOn_const
      exact continuous_min.comp_continuousOn (h₁.prodMk (he.pow 96))
    have hR : ContinuousOn (fun r : ℝ × Amb n => k r.1) Q :=
      hkC.comp continuousOn_fst (fun _ hr => hr.1)
    have hS : MapsTo Prod.swap Q E := fun r hr => ⟨mem_univ _,hr.1⟩
    have h₀' : ContinuousOn (fun r : ℝ × Amb n => H r.1 r.2) Q :=
      hc.comp continuous_swap.continuousOn hS
    have h₁' : ContinuousOn (fun r : ℝ × Amb n => gradS (H r.1) r.2) Q := by
      change ContinuousOn ((fun z : Amb n × ℝ => gradS (H z.2) z.1) ∘ Prod.swap) Q
      exact hG'.comp continuous_swap.continuousOn hS
    change ContinuousOn (fun r : ℝ × Amb n => (k r.1*H r.1 r.2,k r.1 • gradS (H r.1) r.2)) Q
    have hP₀ : ContinuousOn (fun r : ℝ × Amb n => k r.1*H r.1 r.2) Q := hR.mul h₀'
    have hP₁ : ContinuousOn (fun r : ℝ × Amb n => k r.1 • gradS (H r.1) r.2) Q := hR.smul h₁'
    exact hP₀.prodMk hP₁
  have hJI (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : IntegrableOn (fun l => J l x) (Ioo 0 L) := by
    have hxS : x ∈ S := by rwa [Metric.mem_sphere,dist_zero_right]
    have hcont : ContinuousOn (fun l => J l x) (Ioo 0 L) := by
      intro l hl
      have hJ₀ := (hJC (l/2) ⟨half_pos hl.1,(half_lt_self hl.1).trans hl.2⟩).uncurry_right x hxS
      have hLc := hJ₀ l ⟨(half_lt_self hl.1).le,hl.2.le⟩
      exact (hLc.continuousAt (Icc_mem_nhds (half_lt_self hl.1) hl.2)).continuousWithinAt
    exact hDI.mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_mem measurableSet_Ioo).mono fun l hl => hBd l hl x hx)
  have hJApprox (l : ℝ) (hl : l ∈ Ioc 0 L) (e : ℝ) (he : 0 < e) :
      ∃ g : SmoothSphereTests n, ∀ x, ‖x‖ = Real.sqrt n → ‖J l x-firstSmoothJet x g‖ ≤ e := by
    let g : SmoothSphereTests n := ⟨G l,(stressHeatApply_smooth hn pair hl.1 hHi).const_smul (k l)⟩
    refine ⟨g,fun x _ => ?_⟩
    have heq : J l x = firstSmoothJet x g := by
      change (k l*H l x,k l • gradS (H l) x) = ((G l) x,gradS (G l) x)
      rw [show G l = k l • H l from rfl,gradS_smul _ (stressHeatApply_smooth hn pair hl.1 hHi)]
      rfl
    rw [heq,sub_self,norm_zero]
    exact he.le
  obtain ⟨g,hg⟩ := smooth_primitive_jet_improper hL J D hDI hBd hJI hJC hJApprox hδ
  refine ⟨g.val,SmoothSphereTests.smooth g,fun x hx => ?_⟩
  have h₁ := ((ContinuousLinearMap.fst ℝ ℝ (Amb n)).integral_comp_comm (hJI x hx)).symm
  have h₂ := ((ContinuousLinearMap.snd ℝ ℝ (Amb n)).integral_comp_comm (hJI x hx)).symm
  change (∫ l in Ioo 0 L, J l x).1 = stressHeatPrimitive τ f t L x at h₁
  change (∫ l in Ioo 0 L, J l x).2 = stressHeatPrimitiveGradient τ f t L x at h₂
  have hh := hg x hx
  change max ‖(∫ l in Ioo 0 L, J l x).1-g.val x‖
    ‖(∫ l in Ioo 0 L, J l x).2-gradS g.val x‖ ≤ δ at hh
  rw [h₁,h₂,Real.norm_eq_abs] at hh
  exact max_le_iff.mp hh

end YauGap.Moving
