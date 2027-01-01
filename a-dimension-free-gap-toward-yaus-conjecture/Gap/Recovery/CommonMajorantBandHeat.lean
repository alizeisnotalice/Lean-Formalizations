module

public import Gap.Recovery.CommonFixedScoreMajorant
public import Gap.Recovery.PolynomialBandHeat
public import Gap.Endpoint.CommonRestrictedBandHeat
public import Gap.Endpoint.CommonScaleVolumeDensity
public import Gap.Geometry.CommonCutoffEnergyIdentity

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Metric Geometry Moving Selection Endpoint Heat
open scoped Topology ENNReal ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

theorem commonFixedScoreMajorant_bounded (Q : CommonPhysicalSources hn p h s ι) :
    ∃ L : ℝ, 0 ≤ L ∧ Integrable (commonFixedScoreMajorant Q) (weighted ρ) ∧
      ∀ᵐ x ∂weighted ρ, commonFixedScoreMajorant Q x ≤ L := by
  let O := Q.component
  let L := ∑ i ∈ Q.indices,Q.c i*commonAuxiliaryCorrectionCoeff (O i).ε*(O i).M^4
  let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  have hL : 0 ≤ L := Finset.sum_nonneg fun i hi => mul_nonneg
    (mul_nonneg (Q.positive i hi).le (by unfold commonAuxiliaryCorrectionCoeff; positivity))
    (pow_nonneg (O i).M_nonneg _)
  have hF (i : ι) (hi : i ∈ Q.indices) :
      ∀ᵐ x ∂weighted ρ, commonObstacleFixedMajorant (O i) x ≤
        commonAuxiliaryCorrectionCoeff (O i).ε*(O i).M^4 := by
    have h₀ : (0:ℝ) ≤ (O i).ε^2/32 := by positivity
    filter_upwards [commonObstacle_forcing_le_auxiliary (O i) le_rfl h₀,
      intrinsicAuxiliaryGraph_le_const hn p h (pow_pos (O i).ε_pos 2) 0 (O i).M
        (commonObstacle_absolute_bounds (O i))] with x hj hk
    have hJ := hj.trans (mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le)
    have hR := div_le_div_of_nonneg_right hJ (O i).ε_pos.le
    rw [mul_div_right_comm] at hR
    have hp := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (O i).ε_pos.le) hR 4
    unfold commonObstacleFixedMajorant commonAuxiliaryCorrectionCoeff
    rw [mul_pow] at hp
    linarith only [mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 4*1600^3)]
  have hA : ∀ᵐ x ∂weighted ρ, commonFixedScoreMajorant Q x ≤ L := by
    filter_upwards [(Filter.eventually_all_finset Q.indices).2 hF] with x hx
    unfold commonFixedScoreMajorant L
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx i hi) (Q.positive i hi).le
  have hm : AEStronglyMeasurable (commonFixedScoreMajorant Q) (weighted ρ) := by
    unfold commonFixedScoreMajorant
    apply Finset.aestronglyMeasurable_fun_sum
    intro i hi
    unfold commonObstacleFixedMajorant
    let ψ (z : ℝ) := Q.c i*(4*1600^3*(|z|/(O i).ε)^4)
    have hψ : Continuous ψ := by unfold ψ; fun_prop
    exact hψ.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  exact ⟨L,hL,Integrable.of_bound hm L (hA.mono fun x hx => by
    rw [Real.norm_of_nonneg (commonFixedScoreMajorant_nonneg Q x)]
    exact hx),hA⟩

set_option maxHeartbeats 1300000 in
/-- The Gaussian bound for the fixed positive quartic source on the common
band. The growth exponent is 4+51/100 and the prefactor is t⁻⁴. -/
theorem commonFixedScoreMajorant_restricted_heat (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {c₀ C₀ t : ℝ} (hc₀ : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t) (htU : 2*t ≤ Q.U)
    (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    {l : ℝ} (hl : l ∈ Ioc 0 t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let σ := ((weighted ρ).withDensity (fun x => ENNReal.ofReal (commonFixedScoreMajorant Q x))).restrict (centralBand c₀ C₀ s Q.scale t)
    let B := logBandDistance (Real.log (c₀*s)) (Real.log (C₀*s)) (Real.log (Q.scale t x))
    measureHeat σ l x ≤ (384*C₀*Real.exp 1935000)*(s/t)/t^4*(t/l)^(451/100 : ℝ)*
      Real.exp (-(B^2/245760000)) := by
  let v := Q.scale
  let g := Real.log ∘ v t
  let F := commonFixedScoreMajorant Q
  let σ₀ := (weighted ρ).withDensity (fun x => ENNReal.ofReal (F x))
  let S := centralBand c₀ C₀ s v t
  let σ := σ₀.restrict S
  let Clo := Real.log (c₀*s)
  let Chi := Real.log (C₀*s)
  obtain ⟨V,hV,hFi,hFbound⟩ := commonFixedScoreMajorant_bounded Q
  let L := V*p.upper
  let E := (3/2)*(C₀*Real.exp 1920000)*(s/t)/t^4
  have hC₀ := hc₀.trans_le hcc
  have hPupper : 0 ≤ p.upper := (p.lower_pos.le.trans (p.lower_le x hx)).trans (p.le_upper x hx)
  have hL : 0 ≤ L := mul_nonneg hV hPupper
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hσ₀bound : σ₀ ≤ ENNReal.ofReal V • weighted ρ := by
    rw [← withDensity_const]
    exact withDensity_mono (hFbound.mono fun x hx => ENNReal.ofReal_le_ofReal hx)
  have hσL : σ₀ ≤ ENNReal.ofReal L • round n := by
    refine hσ₀bound.trans ?_
    rw [ENNReal.ofReal_mul hV,mul_smul]
    gcongr
    exact p.weighted_le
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
      measureHeat σ r y ≤ E*(t/r)^(451/100 : ℝ) := by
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
    have hRU : r ∈ Ioc 0 Q.U := ⟨hr.1,hr.2.trans (by linarith only [ht,htU])⟩
    have hRI := (Q.correction_integral_bound hRU).1
    have hW := commonWeight_integrable Q hs.le
    have hP := stressHeatApply_mono hn hr.1 hy h.2.2.1.2.1 (hFi.const_mul (r^4)) (hW.add hRI)
      ((commonFixedScoreMajorant_le_correction Q hr.1 hRU.2).mono fun z hz =>
        hz.trans (le_add_of_nonneg_left ((Q.weight_bounded hs.le).1 z)))
    change stressHeatApply (weighted ρ) ((r^4) • F) r y ≤ _ at hP
    rw [stressHeatApply_smul,← Q.density_eq_stressHeat hs.le hRU] at hP
    change r^4*stressHeatApply (weighted ρ) F r y ≤ Q.density r y at hP
    have hS₀ : measureHeat σ₀ r y = stressHeatApply (weighted ρ) F r y :=
      measureHeat_withDensity_real hFi.aemeasurable (ae_of_all _ (commonFixedScoreMajorant_nonneg Q)) r y
    rw [← hS₀] at hP
    rw [Q.density_eq_stressHeat hs.le hRU] at hP
    have hD := hP.trans hHeat
    have hHi : (3/2)*v t y/t ≤ (3/2)*(C₀*Real.exp 1920000)*(s/t) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvg (by norm_num : (0 : ℝ) ≤ 3/2)) ht.le).trans_eq (by ring)
    have hPow : (t/r)^(451/100 : ℝ)*r^4 = t^4*(t/r)^(51/100 : ℝ) := by
      rw [show (451/100:ℝ) = 51/100+4 by norm_num,Real.rpow_add (div_pos ht hr.1),
        show (4:ℝ) = ((4:ℕ):ℝ) from rfl,Real.rpow_natCast,div_pow]
      field_simp [hr.1.ne']
    have hDiv : measureHeat σ₀ r y ≤
        ((3/2)*(C₀*Real.exp 1920000)*(s/t))*(t/r)^(51/100 : ℝ)/r^4 := by
      apply (le_div_iff₀ (pow_pos hr.1 4)).2
      rw [mul_comm (measureHeat σ₀ r y)]
      exact hD.trans (mul_le_mul_of_nonneg_right hHi (Real.rpow_nonneg (div_nonneg ht.le hr.1.le) _))
    refine hσle.trans (hDiv.trans_eq ?_)
    apply (div_eq_iff (pow_ne_zero _ hr.1.ne')).2
    rw [show E*(t/r)^(451/100 : ℝ)*r^4 = E*((t/r)^(451/100 : ℝ)*r^4) by ring,hPow]
    dsimp only [E]
    field_simp
  have hInit (r : ℝ) (hr : r ∈ Ioc 0 t) (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
      measureHeat σ r y ≤ L := measureHeat_le_of_le_smul_round hn hL
    (Measure.restrict_le_self.trans hσL) hr.1 hy
  have hR : 16*(120000:ℝ) ≤ 1920000 := by norm_num
  have hΛ : 16 ≤ (1920000:ℝ)^2/(2048*120000) := by norm_num
  have hAbsorb : 128*Real.exp (-((1920000:ℝ)^2/(2048*120000))) ≤ 1/2 := by
    norm_num only [show (1920000:ℝ)^2/(2048*120000)=15000 by norm_num]
    rw [Real.exp_neg]
    have hp := Real.exp_pos (15000:ℝ)
    have h := Real.add_one_le_exp (15000:ℝ)
    rw [← div_eq_mul_inv,div_le_iff₀ hp]
    linarith only [h]
  have hBound := measureHeat_band_bootstrap_polynomial hn hσ hg (β := 451/100) (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 120000) hR ht hE hL hΛ hAbsorb hT hNear hInit hDomHigh hDomLow
  have hExit := measureHeat_band_gaussian_polynomial hn hσ hg (β := 451/100) (by norm_num)
    (by norm_num : (0 : ℝ) < 120000) hR ht (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hE)
    hL hΛ hT hBound hDomHigh hDomLow hl hx
  change measureHeat σ l x ≤ _
  refine hExit.trans_eq ?_
  have hExp : Real.exp (1920000:ℝ)*Real.exp ((1920000:ℝ)^2/(2048*120000)) = Real.exp 1935000 := by
    rw [← Real.exp_add]
    norm_num
  change (128*Real.exp ((1920000 : ℝ)^2/(2048*120000)))*(2*E)*(t/l)^(451/100 : ℝ)*
    Real.exp (-((logBandDistance Clo Chi (g x))^2/(2048*120000))) = _
  have he : (128*Real.exp ((1920000:ℝ)^2/(2048*120000)))*(2*E) =
      (384*C₀*Real.exp 1935000)*(s/t)/t^4 := by
    dsimp only [E]
    calc
      _ = (384*C₀*(Real.exp 1920000*Real.exp ((1920000:ℝ)^2/(2048*120000))))*(s/t)/t^4 := by ring
      _ = _ := by rw [hExp]
  rw [he]
  norm_num only [show (2048:ℝ)*120000 = 245760000 by norm_num]
  rfl

end YauGap.Recovery
