module

public import Gap.Moving.AuxiliaryBandHeat
public import Gap.Moving.MovingHeatJets
public import Gap.Moving.CompactHeatMoment
public import Gap.Moving.StressHeatPointBounds

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric Function
open scoped Topology
open scoped ENNReal

namespace YauGap.Moving

open YauGap.Heat

private theorem auxiliary_zero_mellin {t : ℝ} (ht : 0 < t) :
    (∫⁻ l in Ioo 0 t, ENNReal.ofReal ((t/l)^(3/4:ℝ)*(l^4:ℝ)/l)) =
      ENNReal.ofReal (t^4/(13/4)) := by
  have hi := timeKernel_short_moment (a := 4) (p := 3/4) ht (by norm_num)
  have he (l : ℝ) (hl : l ∈ Ioo 0 t) :
      timeKernel t l * (t/l)^(3/4:ℝ)*l^(4:ℝ)/l = (t/l)^(3/4:ℝ)*(l^4:ℝ)/l := by
    rw [timeKernel_eq_one hl.1 hl.2.le,one_mul,show l^(4:ℝ) = l^(4:ℕ) from Real.rpow_natCast l 4]
  have hj := hi.1.congr_fun (fun l hl => he l hl) measurableSet_Ioo
  have hB : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] fun l => (t/l)^(3/4:ℝ)*(l^4:ℝ)/l :=
    (ae_restrict_mem measurableSet_Ioo).mono fun l hl => by have := hl.1; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hj hB,← setIntegral_congr_fun measurableSet_Ioo he,hi.2]
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  norm_num

set_option maxHeartbeats 1050000 in
/-- The true near-zero auxiliary moment on the original central band. -/
theorem actual_auxiliary_zero_band_moment {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hqK : ‖weightedH2Value p q‖^2 ≤ K) (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {c₀ C₀ t : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t)
    (htU : 2*t ≤ ε^2/32)
    (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1) :
    let τ := weighted ρ
    let U := ε^2/32
    let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := (obstacleMeasure τ b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    let C := auxiliaryCorrectionCoeff ε
    let G := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q|
    let H := fun l => stressHeatApply τ (auxiliaryQuartic C l p (G l)) l
    let D := (24*C₀*Real.exp 1935000)*C*(M^2*K)*s
    AEMeasurable (fun x => ENNReal.ofReal (∫ l in Ioo 0 t, H l x/l)) σ ∧
    (∫⁻ x, ENNReal.ofReal (∫ l in Ioo 0 t, H l x/l) ∂σ) ≤
      ENNReal.ofReal ((D/(13/4))*t^3) := by
  let τ := weighted ρ
  let U := ε^2/32
  let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ₀ := obstacleMeasure τ b (weightedH2Value p u)
  let σ := σ₀.restrict (centralBand c₀ C₀ s v t)
  let C := auxiliaryCorrectionCoeff ε
  let f := |weightedH2Value p q|
  let θ := ε^2
  let G := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) f
  let R := fun l => auxiliaryQuartic C l p (G l)
  let H := fun l => stressHeatApply τ (R l) l
  let D := (24*C₀*Real.exp 1935000)*C*(M^2*K)*s
  let J := Ioo 0 t
  let S := sphere (0:Amb n) (Real.sqrt n)
  let A₀ := fun l (x : Amb n) => H l x/l
  change AEMeasurable (fun x => ENNReal.ofReal (∫ l in J, A₀ l x)) σ ∧
    (∫⁻ x, ENNReal.ofReal (∫ l in J, A₀ l x) ∂σ) ≤ ENNReal.ofReal ((D/(13/4))*t^3)
  have hdom := obstacleMeasure_bound hn p pair hs.le hε.le hb u q hq hu
  let : IsFiniteMeasure (ENNReal.ofReal (M^4*p.upper) • round n) := ⟨by
    rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ₀ := isFiniteMeasure_of_le _ hdom
  have hσ : ∀ᵐ x ∂σ, x ∈ S := (ae_restrict_of_ae (obstacleMeasure_support p pair u b)).mono
    fun x hx => by simpa only [S,Metric.mem_sphere,dist_zero_right] using hx
  have hf : 0 ≤ f := abs_nonneg _
  have hfM : ∀ᵐ y ∂τ, f y ≤ M := by
    filter_upwards [Lp.coeFn_abs (weightedH2Value p q),hq] with y he hy
    exact he.trans_le hy
  let F := auxiliaryQuarticLp hn p pair (pow_pos hε 2) hf hfM C
  have hF (a : ℝ) (ha : 0 < a) : ContinuousOn F (Icc a t) := by
    intro l hl
    obtain ⟨a,ha,_⟩ := auxiliaryQuarticLp_hasDerivAt hn p pair (pow_pos hε 2) hM hf hfM C
      (ha.trans_le hl.1) (by linarith only [htU,hl.2,pow_pos hε 2])
    exact ha.continuousAt.continuousWithinAt
  have he (l : ℝ) : stressHeatApply τ (F l : Amb n → ℝ) l = H l := by
    funext x
    exact integral_congr_ae ((auxiliaryQuarticLp_ae hn p pair (pow_pos hε 2) hf hfM C l).mono
      fun y hy => congrArg (kernel n l x y * ·) hy)
  have hCpos : 0 ≤ C := by unfold C auxiliaryCorrectionCoeff; positivity
  have hR (l : ℝ) (hl : 0 < l) :
      Integrable (R l) τ ∧ (0 ≤ᵐ[τ] R l) ∧ (∀ᵐ y ∂τ, R l y ≤ C*l^4*M^4) := by
    have hG := intrinsicAuxiliaryGraph_le_const hn p pair (pow_pos hε 2) l M hfM
    refine ⟨(obstacleWeight_integrable p pair (G l) 0 M hG).const_mul _,
      ae_of_all _ fun y => mul_nonneg (mul_nonneg hCpos (pow_nonneg hl.le _)) (obstacleWeight_nonneg _ _ _),?_⟩
    filter_upwards [hG] with y hy
    change C*l^4*(max (weightedH2Value p (G l) y-0) 0)^4 ≤ _
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) (max_le hy hM) _)
      (mul_nonneg hCpos (pow_nonneg hl.le _))
  have hPos (l : ℝ) (hl : 0 < l) (x : Amb n) (hx : x ∈ S) :
      0 ≤ H l x ∧ H l x ≤ C*l^4*M^4*p.upper := by
    rw [Metric.mem_sphere,dist_zero_right] at hx
    exact (stressHeatApply_bounded_positive hn p pair (hR l hl).1 (by positivity)
      (hR l hl).2.1 (hR l hl).2.2 hl hx).imp_right And.left
  have hjoint (a : ℝ) (ha : 0 < a) : ContinuousOn (uncurry A₀) (Icc a t ×ˢ S) := by
    have hH := (moving_heat_spatial_jets hn pair ha (hF a ha)).1
    change ContinuousOn (fun z : Amb n × ℝ => stressHeatApply τ (F z.2 : Amb n → ℝ) z.2 z.1)
      (univ ×ˢ Icc a t) at hH
    simp_rw [he] at hH
    have hcH : ContinuousOn (uncurry H) (Icc a t ×ˢ S) :=
      hH.comp continuous_swap.continuousOn (fun _ hz => ⟨mem_univ _,hz.1⟩)
    exact hcH.div continuousOn_fst (fun z hz => (ha.trans_le hz.1.1).ne')
  have hA : ContinuousOn (uncurry A₀) (Icc 0 t ×ˢ S) := by
    intro z hz
    rcases eq_or_lt_of_le hz.1.1 with h₀|h₀
    · have hz₀ : uncurry A₀ z = 0 := by change H z.1 z.2/z.1 = 0; rw [← h₀,div_zero]
      rw [ContinuousWithinAt,hz₀,tendsto_iff_dist_tendsto_zero]
      simp_rw [dist_zero_right]
      let B := C*M^4*p.upper
      have hc : Continuous (fun w : ℝ × Amb n => B*w.1^3) := by fun_prop
      have hL : Tendsto (fun w : ℝ × Amb n => B*w.1^3) (𝓝[Icc 0 t ×ˢ S] z) (𝓝 0) := by
        simpa only [← h₀,zero_pow (by norm_num : 3 ≠ 0),mul_zero] using
          (hc.continuousAt.continuousWithinAt (s := Icc 0 t ×ˢ S) (x := z)).tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL
        (Eventually.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [self_mem_nhdsWithin (s := Icc 0 t ×ˢ S) (a := z)] with w hw
      rcases eq_or_lt_of_le hw.1.1 with he|he
      · change ‖H w.1 w.2/w.1‖ ≤ B*w.1^3
        rw [← he,div_zero,norm_zero,zero_pow (by norm_num : 3 ≠ 0),mul_zero]
      · have h := hPos w.1 he w.2 hw.2
        change ‖H w.1 w.2/w.1‖ ≤ B*w.1^3
        rw [Real.norm_of_nonneg (div_nonneg h.1 he.le)]
        exact (div_le_div_of_nonneg_right h.2 he.le).trans_eq (by unfold B; field_simp [he.ne'])
    · have hNear : Icc (z.1/2) t ×ˢ S ∈ 𝓝[Icc 0 t ×ˢ S] z := by
        filter_upwards [self_mem_nhdsWithin (s := Icc 0 t ×ˢ S) (a := z),
          (continuous_fst.continuousAt.eventually (lt_mem_nhds (half_lt_self h₀))).filter_mono nhdsWithin_le_nhds]
          with w hw hl
        exact ⟨⟨hl.le,hw.1.2⟩,hw.2⟩
      exact (hjoint (z.1/2) (half_pos h₀) z ⟨⟨(half_lt_self h₀).le,hz.1.2⟩,hz.2⟩).mono_of_mem_nhdsWithin hNear
  have hN (l : ℝ) (hl : l ∈ Ioc 0 t) (x : Amb n) (hx : x ∈ S) : 0 ≤ A₀ l x :=
    div_nonneg (hPos l hl.1 x hx).1 hl.1.le
  obtain ⟨P₀,hP₀,hX,_,hSwap⟩ := compact_heat_moment_exchange (isCompact_sphere _ _) isClosed_sphere hσ hA hN
  rw [← restrict_Ioo_eq_restrict_Ioc] at hX hSwap
  have hD : 0 ≤ D := by
    have := hc.trans_le hcc
    have : 0 ≤ K := (sq_nonneg _).trans hqK
    unfold D
    positivity
  have hPmeas : Measurable (fun l : ℝ => (t/l)^(3/4:ℝ)*(l^4:ℝ)/l) := by fun_prop
  have hm : Measurable (fun x : Amb n => ∫⁻ l in J, P₀ (l,x)) := by
    have hh : Measurable (fun r : Amb n × ℝ => P₀ (r.2,r.1)) := hP₀.comp measurable_swap
    exact hh.lintegral_prod_right' (ν := volume.restrict J)
  refine ⟨hm.aemeasurable.congr (hσ.mono fun x hx => (hX x hx).symm),?_⟩
  rw [hSwap]
  have hBound : (∫⁻ l in J, ENNReal.ofReal (∫ x, A₀ l x ∂σ)) ≤
      ∫⁻ l in J, ENNReal.ofReal (D/t*((t/l)^(3/4:ℝ)*l^4/l)) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo] with l hl
    have hrp : max 1 ((t/l)^(3/4:ℝ)) = (t/l)^(3/4:ℝ) := max_eq_right (Real.one_le_rpow
      ((one_le_div hl.1).mpr hl.2.le) (by norm_num))
    have hh := actual_auxiliary_band_heat hn p pair hs hε hb hM u q hq hqK hq₀ hu hc hcc ht hl.1
      htU (by linarith only [hl.2,htU,ht]) hsmall
    change (∫ x, H l x ∂σ) ≤ (24*C₀*Real.exp 1935000)*(s/t)*max 1 ((t/l)^(3/4:ℝ))*
      (C*l^4*M^2*K) at hh
    rw [hrp] at hh
    have hh' : (∫ x, H l x ∂σ) ≤ (D/t)*((t/l)^(3/4:ℝ)*l^4) := hh.trans_eq (by unfold D; ring)
    rw [show (∫ x, A₀ l x ∂σ) = (∫ x, H l x ∂σ)/l from integral_div _ _]
    exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right hh' hl.1.le).trans_eq
      (show ((D/t)*((t/l)^(3/4:ℝ)*l^4))/l = D/t*((t/l)^(3/4:ℝ)*l^4/l) by ring))
  refine hBound.trans_eq ?_
  simp_rw [ENNReal.ofReal_mul (div_nonneg hD ht.le)]
  have hPM : Measurable (fun l : ℝ => ENNReal.ofReal ((t/l)^(3/4:ℝ)*(l^4:ℝ)/l)) :=
    ENNReal.measurable_ofReal.comp hPmeas
  rw [lintegral_const_mul _ hPM,auxiliary_zero_mellin ht,
    ← ENNReal.ofReal_mul (div_nonneg hD ht.le)]
  congr 1
  field_simp

end YauGap.Moving
