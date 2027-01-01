module

public import Gap.Endpoint.CommonHeatBandBootstrap
public import Gap.Endpoint.CommonLogDisplacement
public import Gap.Moving.ActualBandHeat

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Metric Moving Selection Heat Recovery
open scoped Topology ENNReal ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The fixed positive law in (M:6). -/
def CommonPhysicalSources.law (Q : CommonPhysicalSources hn p h s ι) : Measure (Amb n) :=
  (weighted ρ).withDensity (fun y => ENNReal.ofReal (Q.weight y))

/-- The input-dependent bounded density needed to start the uniform heat
bootstrap. Its size does not enter the resulting central-band bound. -/
theorem CommonPhysicalSources.law_bound (Q : CommonPhysicalSources hn p h s ι) (hs : 0 ≤ s) :
    let B := ∑ i ∈ Q.indices, Q.c i*(Q.component i).M^4
    Q.law ≤ ENNReal.ofReal (B*p.upper) • round n := by
  let B := ∑ i ∈ Q.indices, Q.c i*(Q.component i).M^4
  have hB : 0 ≤ B := Finset.sum_nonneg fun i hi => mul_nonneg (Q.positive i hi).le (pow_nonneg (Q.component i).M_nonneg _)
  have hP : 0 ≤ p.upper := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
    have hx' : ‖x‖ = Real.sqrt n := by simpa only [mem_sphere,dist_zero_right] using hx
    exact (p.lower_pos.le.trans (p.lower_le x hx')).trans (p.le_upper x hx')
  have hh : Q.law ≤ ENNReal.ofReal B • weighted ρ := by
    rw [CommonPhysicalSources.law, ← withDensity_const]
    exact withDensity_mono ((Q.weight_bounded hs).2.2.mono fun _ hz => ENNReal.ofReal_le_ofReal hz)
  refine hh.trans ?_
  rw [ENNReal.ofReal_mul hB,mul_smul]
  gcongr
  exact p.weighted_le

/-- Heating the common fixed law alone is dominated by the true corrected
input of the common scale. -/
theorem CommonPhysicalSources.fixedHeat_le_density (Q : CommonPhysicalSources hn p h s ι) (hs : 0 ≤ s)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {r : ℝ} (hr : r ∈ Ioc 0 Q.U) :
    measureHeat Q.law r x ≤ Q.density r x := by
  let τ := weighted ρ
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  change firstVariationDensity Q.law r x ≤ _
  rw [CommonPhysicalSources.law,Q.firstVariationDensity_eq hs,Q.density_eq_stressHeat hs hr x]
  have hW := Q.weight_bounded hs
  have hWi : Integrable Q.weight τ := Integrable.of_bound hW.2.1 _
    (hW.2.2.mono fun y hy => by rw [Real.norm_of_nonneg (hW.1 y)]; exact hy)
  have hRi : Integrable (Q.correction r) τ := by
    unfold CommonPhysicalSources.correction
    apply integrable_finsetSum
    intro i hi
    let O := Q.component i
    have hG : ∀ᵐ y ∂τ, weightedH2Value p (O.auxiliary r) y ≤ O.M := by
      apply intrinsicAuxiliaryGraph_le_const
      filter_upwards [O.source_bound,Lp.coeFn_abs (weightedH2Value p O.q)] with y hy hz
      exact hz.trans_le hy
    exact ((obstacleWeight_integrable p h (O.auxiliary r) 0 O.M hG).const_mul _).const_mul _
  have hRp (y : Amb n) : 0 ≤ Q.correction r y := Finset.sum_nonneg fun i hi =>
    mul_nonneg (Q.positive i hi).le (mul_nonneg
      (by unfold commonAuxiliaryCorrectionCoeff; positivity) (obstacleWeight_nonneg _ _ _))
  exact stressHeatApply_mono hn hr.1 hx h.2.2.1.2.1 hWi (hWi.add hRi)
    (Eventually.of_forall fun y => le_add_of_nonneg_right (hRp y))

/-- (M:6) at the common exponent: Gaussian decay of the actual scalar heat
of the positive stationary law restricted to the true common scale band. -/
theorem CommonPhysicalSources.restricted_band_heat (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {c₀ C₀ t : ℝ} (hc₀ : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t) (htU : 2*t ≤ Q.U)
    (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    {l : ℝ} (hl : l ∈ Ioc 0 t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let σ := Q.law.restrict (centralBand c₀ C₀ s Q.scale t)
    let B := logBandDistance (Real.log (c₀*s)) (Real.log (C₀*s)) (Real.log (Q.scale t x))
    measureHeat σ l x ≤ (24*C₀*Real.exp 1935000)*(s/t)*(t/l)^(51/100 : ℝ)*
      Real.exp (-(B^2/245760000)) := by
  let v := Q.scale
  let g := Real.log ∘ v t
  let σ₀ := Q.law
  let S := centralBand c₀ C₀ s v t
  let σ := σ₀.restrict S
  let Clo := Real.log (c₀*s)
  let Chi := Real.log (C₀*s)
  let L := (∑ i ∈ Q.indices, Q.c i*(Q.component i).M^4)*p.upper
  let E := (3/2)*(C₀*Real.exp 1920000)*(s/t)
  have hC₀ := hc₀.trans_le hcc
  have hPupper : 0 ≤ p.upper := (p.lower_pos.le.trans (p.lower_le x hx)).trans (p.le_upper x hx)
  have hL : 0 ≤ L := by
    exact mul_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (Q.positive i hi).le
      (pow_nonneg (Q.component i).M_nonneg _)) hPupper
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hσL : σ₀ ≤ ENNReal.ofReal L • round n := Q.law_bound hs.le
  let : IsFiniteMeasure (ENNReal.ofReal L • round n) := ⟨by
    rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ₀ := isFiniteMeasure_of_le _ hσL
  have hσ₀ : ∀ᵐ y ∂σ₀, ‖y‖ = Real.sqrt n := (withDensity_absolutelyContinuous _ _).ae_le h.2.2.1.2.1
  have hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n := ae_restrict_of_ae hσ₀
  have hPos (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : 0 < v t y := (Q.temporal hs hy ht htU).1
  have hv := (Q.spatial hs ht (by linarith only [ht,htU]) hx).2.2.1.continuous
  have hg : Measurable g := Real.measurable_log.comp hv.measurable
  have hDomHigh : σ ≤ ENNReal.ofReal L • (round n).restrict {y | g y ≤ Chi} := by
    rw [← Measure.restrict_smul]
    apply Measure.restrict_mono' _ hσL
    filter_upwards [hσ₀] with y hy hyS
    exact (Real.log_le_log_iff (hPos y hy) (mul_pos hC₀ hs)).mpr hyS.2
  have hDomLow : σ ≤ ENNReal.ofReal L • (round n).restrict {y | -g y ≤ -Clo} := by
    rw [← Measure.restrict_smul]
    apply Measure.restrict_mono' _ hσL
    filter_upwards [hσ₀] with y hy hyS
    exact neg_le_neg ((Real.log_le_log_iff (mul_pos hc₀ hs) (hPos y hy)).mpr hyS.1)
  have hT (y : Amb n) (hy : ‖y‖ = Real.sqrt n) (r : ℝ) (hr : r ∈ Ioc 0 t) (B : ℝ)
      (hB : 2*((120000 : ℝ)/t)*r ≤ B) :
      (∫ z in {z | B < |g z-g y|}, kernel n r y z ∂round n) ≤
        2*Real.exp (-(B^2*t/(16*120000*r))) := by
    have hB' : 120000*r/t ≤ B := by
      have hE : 2*((120000 : ℝ)/t)*r = 2*(120000*r/t) := by ring
      rw [hE] at hB
      have hp : 0 ≤ (120000 : ℝ)*r/t := div_nonneg (mul_nonneg (by norm_num) hr.1.le) ht.le
      linarith only [hB,hp]
    have hh := Q.log_displacement hs ht htU hr.1 hB' hy
    change (∫ z in {z | B < |g z-g y|}, kernel n r y z ∂round n) ≤ _ at hh
    simpa only [show (16 : ℝ)*120000=1920000 by norm_num,neg_div] using hh
  have hNear (r : ℝ) (hr : r ∈ Ioc 0 t) (y : Amb n) (hy : ‖y‖ = Real.sqrt n)
      (_ : Clo-1920000 ≤ g y) (hyC : g y ≤ Chi+1920000) :
      measureHeat σ r y ≤ E*(t/r)^(51/100 : ℝ) := by
    have hvg := Real.exp_le_exp.mpr hyC
    change Real.exp (Real.log (v t y)) ≤ Real.exp (Real.log (C₀*s)+1920000) at hvg
    rw [Real.exp_log (hPos y hy),Real.exp_add,Real.exp_log (mul_pos hC₀ hs)] at hvg
    have hsmallY : v t y ≤ scaleCeiling s t/(2^52 : ℝ) := by
      unfold scaleCeiling
      apply hvg.trans
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2^52)).mpr
      apply (le_div_iff₀ (pow_pos ht 48)).mpr
      have hm := mul_le_mul_of_nonneg_right hsmall hs.le
      nlinarith only [hm]
    have hHeat := ((Q.temporal hs hy ht htU).2.2 hsmallY).2 r hr
    have hσle := measureHeat_mono hn hσ₀ (Measure.restrict_le_self (s := S)) hr.1 hy
    have hFix := Q.fixedHeat_le_density hs.le hy
      (show r ∈ Ioc 0 Q.U from ⟨hr.1,hr.2.trans (by linarith only [ht,htU])⟩)
    rw [Q.density_eq_stressHeat hs.le
      (show r ∈ Ioc 0 Q.U from ⟨hr.1,hr.2.trans (by linarith only [ht,htU])⟩)] at hFix
    have hi : (3/2)*v t y/t ≤ E := by
      dsimp only [E]
      have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvg (by norm_num : (0 : ℝ) ≤ 3/2)) ht.le
      exact hh.trans_eq (by ring)
    exact ((hσle.trans hFix).trans hHeat).trans (mul_le_mul_of_nonneg_right hi
      (Real.rpow_nonneg (div_nonneg ht.le hr.1.le) _))
  have hInit (r : ℝ) (hr : r ∈ Ioc 0 t) (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
      measureHeat σ r y ≤ L := measureHeat_le_of_le_smul_round hn hL
    (Measure.restrict_le_self.trans hσL) hr.1 hy
  have hR : 16*(120000:ℝ) ≤ 1920000 := by norm_num
  have hΛ : 8 ≤ (1920000:ℝ)^2/(2048*120000) := by norm_num
  have hAbsorb : 8*Real.exp (-((1920000:ℝ)^2/(2048*120000))) ≤ 1/2 := by
    norm_num only [show (1920000:ℝ)^2/(2048*120000)=15000 by norm_num]
    rw [Real.exp_neg]
    have hp := Real.exp_pos (15000:ℝ)
    have h := Real.add_one_le_exp (15000:ℝ)
    rw [← div_eq_mul_inv,div_le_iff₀ hp]
    linarith only [h]
  have hBound := measureHeat_band_bootstrap_exponent hn hσ hg (β := 51/100) (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 120000) hR ht hE hL hΛ hAbsorb hT hNear hInit hDomHigh hDomLow
  have hExit := measureHeat_band_gaussian_exponent hn hσ hg (β := 51/100) (by norm_num)
    (by norm_num : (0 : ℝ) < 120000) hR ht (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hE)
    hL hΛ hT hBound hDomHigh hDomLow hl hx
  change measureHeat σ l x ≤ _
  refine hExit.trans_eq ?_
  have hExp : Real.exp (1920000:ℝ)*Real.exp ((1920000:ℝ)^2/(2048*120000)) = Real.exp 1935000 := by
    rw [← Real.exp_add]
    norm_num
  change (8*Real.exp ((1920000 : ℝ)^2/(2048*120000)))*(2*E)*(t/l)^(51/100 : ℝ)*
    Real.exp (-((logBandDistance Clo Chi (g x))^2/(2048*120000))) = _
  rw [show (2048:ℝ)*120000 = 245760000 by norm_num] at hExp ⊢
  dsimp only [E]
  have he : (8*Real.exp ((1920000:ℝ)^2/(245760000)))*(2*((3/2)*(C₀*Real.exp 1920000)*(s/t))) =
      (24*C₀*Real.exp 1935000)*(s/t) := by
    calc
      _ = (24*C₀*(Real.exp 1920000*Real.exp ((1920000:ℝ)^2/(245760000))))*(s/t) := by ring
      _ = _ := by rw [hExp]
  rw [he]
  rfl

end YauGap.Endpoint
