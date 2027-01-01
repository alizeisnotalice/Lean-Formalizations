module

public import Gap.Angular.ClippingLpContinuity
public import Gap.Angular.ClipRegionStability
public import Gap.Angular.PositiveThresholdApprox
public import Gap.Core.Smoothing.Cone

open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Selection YauGap.Moving

variable {n : ℕ}

noncomputable def sobolevFormNorm (n : ℕ) (ρ : Amb n → ℝ) (A : Amb n → End n) (s : ℝ)
    (h : Amb n → ℝ) (dh : Amb n → Amb n) : ℝ :=
  Real.sqrt (massSq (weighted ρ) h + (∫ x, ⟪A x (dh x),dh x⟫ ∂weighted ρ) +
    s * (∫ x, ‖dh x‖^2 ∂round n))

theorem sq_integral_tendsto_weighted {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ρ : Amb n → ℝ} (p : RoundDensityBounds ρ)
    {F : ℕ → Amb n → H} {f : Amb n → H}
    (hF : ∀ j, MemLp (F j) 2 (round n)) (hf : MemLp f 2 (round n))
    (h : Tendsto (fun j ↦ ∫ x, ‖F j x-f x‖^2 ∂round n) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ x, ‖F j x-f x‖^2 ∂weighted ρ) atTop (𝓝 0) := by
  have hLim := h.const_mul (ENNReal.ofReal p.upper).toReal
  simp only [mul_zero] at hLim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
    (fun _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _)) ?_
  intro j
  have hj : MemLp (fun x ↦ F j x-f x) 2 (round n) := (hF j).sub hf
  have hi : Integrable (fun x ↦ ‖F j x-f x‖^2) (round n) :=
    hj.integrable_norm_pow (p := 2) (by simp)
  exact (integral_mono_measure p.weighted_le (Eventually.of_forall (fun _ ↦ sq_nonneg _))
    (hi.smul_measure ENNReal.ofReal_ne_top)).trans_eq (integral_smul_measure _ _)

theorem sobolevFormNorm_tendsto {ρ : Amb n → ℝ} {A : Amb n → End n} (hp : SmoothPair ρ A)
    (s : ℝ) {h : Amb n → ℝ} {dh : Amb n → Amb n}
    (hH : MemLp h 2 (round n)) (hHd : MemLp dh 2 (round n))
    (F : ℕ → Amb n → ℝ) (hF : ∀ j, ContDiff ℝ ∞ (F j))
    (hMass : Tendsto (fun j ↦ ∫ x, (F j x-h x)^2 ∂round n) atTop (𝓝 0))
    (hGrad : Tendsto (fun j ↦ ∫ x, ‖gradS (F j) x-dh x‖^2 ∂round n) atTop (𝓝 0)) :
    Tendsto (fun j ↦ smoothFormNorm n ρ A s (F j)) atTop (𝓝 (sobolevFormNorm n ρ A s h dh)) := by
  obtain ⟨p⟩ := exists_roundDensityBounds hp.1.continuous (fun x hx ↦ (hp.2.2.2 x hx).1)
  let τ := weighted ρ
  let G j := gradS (F j)
  have hs := hp.2.2.1
  have hFn (j : ℕ) : MemLp (F j) 2 (round n) := memLp_roundSupport (round_support n) (hF j).continuous
  have hGn (j : ℕ) : MemLp (G j) 2 (round n) :=
    memLp_roundSupport (round_support n) (contDiff_gradS (hF j)).continuous
  have hMassW := sq_integral_tendsto_weighted p hFn hH (by simpa only [Real.norm_eq_abs,sq_abs] using hMass)
  have hGradW := sq_integral_tendsto_weighted p hGn hHd hGrad
  have hFW (j : ℕ) : MemLp (F j) 2 τ := (hFn j).of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hGW (j : ℕ) : MemLp (G j) 2 τ := (hGn j).of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hH' : MemLp h 2 τ := hH.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hHd' : MemLp dh 2 τ := hHd.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hMassT := tendsto_toLp_of_norm_sq_difference hFW hH' hMassW
  have hMassT' : Tendsto (fun j ↦ massSq τ (F j)) atTop (𝓝 (massSq τ h)) := by
    simpa only [lp_norm_sq_eq_of_ae _ _ ((hFW _).coeFn_toLp), lp_norm_sq_eq_of_ae _ _ hH'.coeFn_toLp,
      Real.norm_eq_abs, sq_abs,massSq] using hMassT.norm.pow 2
  have hGradT := tendsto_toLp_of_norm_sq_difference hGn hHd hGrad
  have hGradT' : Tendsto (fun j ↦ roundGradSq n (F j)) atTop (𝓝 (∫ x, ‖dh x‖^2 ∂round n)) := by
    simpa only [lp_norm_sq_eq_of_ae _ _ ((hGn _).coeFn_toLp),lp_norm_sq_eq_of_ae _ _ hHd.coeFn_toLp,
      G,roundGradSq] using hGradT.norm.pow 2
  have hQ : ∀ᵐ x ∂τ, ‖A x‖ ≤ 1 := hs.2.2.2.1.mono (fun _ hA ↦ Smoothing.admissible_norm_le hA)
  have hEn := tendsto_boundedOperator_quadratic hp.2.1.continuous.aestronglyMeasurable hQ hGW hHd' hGradW
  have hEq (j : ℕ) : (∫ x, ⟪A x (G j x), G j x⟫ ∂τ) = energy τ A (F j) :=
    integral_congr_ae (hs.2.2.2.1.mono (fun _ hA ↦ gradS_pair_eq_ambient hA))
  simp_rw [hEq] at hEn
  unfold smoothFormNorm sobolevFormNorm
  exact (hMassT'.add hEn |>.add (hGradT'.const_mul s)).sqrt

theorem volumeHOne_ae_approximation {h : Amb n → ℝ} {dh : Amb n → Amb n} (hH : VolumeHOne h dh) :
    ∃ F : ℕ → Amb n → ℝ, (∀ j, ContDiff ℝ ∞ (F j)) ∧
      Tendsto (fun j ↦ ∫ x, (F j x-h x)^2 ∂round n) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ ∫ x, ‖gradS (F j) x-dh x‖^2 ∂round n) atTop (𝓝 0) ∧
      ∀ᵐ x ∂round n, Tendsto (fun j ↦ F j x) atTop (𝓝 (h x)) := by
  obtain ⟨F,hF,hMass,hGrad⟩ := hH.2.2
  have hFn (j : ℕ) : MemLp (F j) 2 (round n) := memLp_roundSupport (round_support n) (hF j).continuous
  have hLp := tendsto_toLp_of_norm_sq_difference hFn hH.1 (by simpa only [Real.norm_eq_abs,sq_abs] using hMass)
  have hIn : TendstoInMeasure (round n) F atTop h :=
    (tendstoInMeasure_of_tendsto_Lp hLp).congr (fun j ↦ (hFn j).coeFn_toLp) hH.1.coeFn_toLp
  obtain ⟨I,hI,hPoint⟩ := hIn.exists_seq_tendsto_ae
  exact ⟨F ∘ I,fun j ↦ hF (I j), hMass.comp hI.tendsto_atTop,hGrad.comp hI.tendsto_atTop,hPoint⟩

theorem sobolev_clipping_energy (hn : 2 ≤ n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hp : SmoothPair ρ A) {s C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    {a b h : Amb n → ℝ} {dh : Amb n → Amb n}
    (ha : ContDiff ℝ ∞ a) (hb : Continuous b) (hhm : Measurable h) (hh : VolumeHOne h dh)
    (hCenter : (∫ x, a x ∂weighted ρ) = 0)
    (hX : ∀ x, ‖x‖ = Real.sqrt n → Xop s ρ a x = b x)
    (hMassA : Real.sqrt (massSq (weighted ρ) a) ≤ C)
    (hMassB : Real.sqrt (massSq (weighted ρ) b) ≤ C)
    (hEnergyA : Real.sqrt (energy (weighted ρ) A a) ≤ C)
    (hVolumeA : Real.sqrt (s * roundGradSq n a) ≤ C) :
    clipRegionBudget n ρ A s a h ≤ 5*C * sobolevFormNorm n ρ A s h dh +
      2 * Real.sqrt (defectFormValue (weighted ρ) A a) * (C + sobolevFormNorm n ρ A s h dh) := by
  obtain ⟨F,hF,hMass,hGrad,hPoint⟩ := volumeHOne_ae_approximation hh
  let τ := weighted ρ
  let μ := round n
  let M := sobolevFormNorm n ρ A s h dh
  let D := Real.sqrt (defectFormValue τ A a)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hn0 : 0 < n := by omega
  have hStress : IsStress τ A := hp.2.2.1
  have hAbs : τ ≪ μ := withDensity_absolutelyContinuous _ _
  have hNorm := sobolevFormNorm_tendsto hp s hh.1 hh.2.1 F hF hMass hGrad
  let qτ x := ⟪A x (gradient a x),gradient a x⟫
  let qω x := ‖gradS a x‖^2
  have hqτ : Integrable qτ τ := hStress.integrable
    ((hp.2.1.continuous.clm_apply (contDiff_gradient ha).continuous).inner (𝕜 := ℝ) (contDiff_gradient ha).continuous)
  have hqω : Integrable qω μ := (isotropic_round_stress hn0).integrable ((contDiff_gradS ha).continuous.norm.pow 2)
  have hqτ0 : 0 ≤ᵐ[τ] qτ := hStress.2.2.2.1.mono (fun _ hA ↦ hA.2.2.1 _)
  have hqω0 : 0 ≤ᵐ[μ] qω := Eventually.of_forall fun _ ↦ sq_nonneg _
  let S := {x | |a x| ≤ h x}
  have hS : MeasurableSet S := measurableSet_le ha.continuous.abs.measurable hhm
  have hεBound (ε : ℝ) (hε : 0 < ε) :
      clipRegionBudget n ρ A s a h ≤ 5*C*(M+2*ε) + 2*D*(C+(M+2*ε)) := by
    let H j := positiveThreshold ε (F j)
    let S' j := {x | |a x| ≤ H j x}
    have hHs (j : ℕ) : ContDiff ℝ ∞ (H j) := positiveThreshold_smooth (hF j) hε
    have hS' (j : ℕ) : MeasurableSet (S' j) :=
      measurableSet_le ha.continuous.abs.measurable (hHs j).continuous.measurable
    have hHpos (j : ℕ) (x : Amb n) : 0 ≤ H j x :=
      (add_nonneg (abs_nonneg _) hε.le).trans (positiveThreshold_bounds hε _ _).1
    have hRetain : ∀ᵐ x ∂μ, x ∈ S → ∀ᶠ j in atTop, x ∈ S' j := by
      filter_upwards [hPoint] with x hx hxs
      have hev := hx.eventually_const_lt (sub_lt_self (h x) hε)
      exact hev.mono (fun j hj ↦ by
        have hge := (positiveThreshold_bounds hε (F j) x).1
        change |a x| ≤ h x at hxs
        change |a x| ≤ H j x
        linarith only [hge,le_abs_self (F j x),hxs,hj])
    have hMissτ := clipRegion_missed_energy_tendsto τ atTop hS S' hS' hqτ hqτ0 (hAbs.ae_le hRetain)
    have hMissω := clipRegion_missed_energy_tendsto μ atTop hS S' hS' hqω hqω0 hRetain
    have hU (j : ℕ) : clipRegionBudget n ρ A s a h ≤
        5*C*(smoothFormNorm n ρ A s (F j)+2*ε) +
          2*D*(C+(smoothFormNorm n ρ A s (F j)+2*ε)) +
          ((∫ x in S \ S' j, qτ x ∂τ) + s*(∫ x in S \ S' j, qω x ∂μ)) := by
      have hτ := clipRegion_energy_le_of_missed τ hS (hS' j) hqτ hqτ0
      have hω := mul_le_mul_of_nonneg_left (clipRegion_energy_le_of_missed μ hS (hS' j) hqω hqω0) hs
      have hclip := smooth_clipping_energy hn hp hs hC ha hb (hHs j) (fun x _ ↦ hHpos j x)
        hCenter hX hMassA hMassB hEnergyA hVolumeA
      have hnorm := positiveThreshold_formNorm hn0 hp hs (hF j) hε
      change (∫ x in S, qτ x ∂τ) + s*(∫ x in S, qω x ∂μ) ≤ _
      change (∫ x in S' j, qτ x ∂τ) + s*(∫ x in S' j, qω x ∂μ) ≤ _ at hclip
      have he₁ := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ 5*C by positivity)
      have he₂ := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ 2*D by positivity)
      linarith only [hτ,hω,hclip,he₁,he₂]
    have hN := hNorm.add tendsto_const_nhds (b := 2*ε)
    have hB := ((hN.const_mul (5*C)).add ((hN.const_add C).const_mul (2*D))).add
      (hMissτ.add (hMissω.const_mul s))
    exact ge_of_tendsto (by simpa only [mul_zero,add_zero] using hB) (Eventually.of_forall hU)
  have hB (ε : ℝ) (hε : 0 < ε) := hεBound ε hε
  change clipRegionBudget n ρ A s a h ≤ 5*C*M + 2*D*(C+M)
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hden : 0 < 10*C+4*D+1 := by positivity
  have hh' := hεBound (δ/(10*C+4*D+1)) (div_pos hδ hden)
  have hsmall : (10*C+4*D)*(δ/(10*C+4*D+1)) ≤ δ := by
    rw [← mul_div_assoc,div_le_iff₀ hden]
    nlinarith only [hδ]
  linarith only [hh',hsmall]

/-- Clipping is independent of the almost everywhere representative of the
Sobolev threshold. -/
theorem sobolev_clipping_energy_rep (hn : 2 ≤ n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hp : SmoothPair ρ A) {s C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    {a b h : Amb n → ℝ} {dh : Amb n → Amb n}
    (ha : ContDiff ℝ ∞ a) (hb : Continuous b) (hh : VolumeHOne h dh)
    (hCenter : (∫ x, a x ∂weighted ρ) = 0)
    (hX : ∀ x, ‖x‖ = Real.sqrt n → Xop s ρ a x = b x)
    (hMassA : Real.sqrt (massSq (weighted ρ) a) ≤ C)
    (hMassB : Real.sqrt (massSq (weighted ρ) b) ≤ C)
    (hEnergyA : Real.sqrt (energy (weighted ρ) A a) ≤ C)
    (hVolumeA : Real.sqrt (s * roundGradSq n a) ≤ C) :
    clipRegionBudget n ρ A s a h ≤ 5*C * sobolevFormNorm n ρ A s h dh +
      2 * Real.sqrt (defectFormValue (weighted ρ) A a) * (C + sobolevFormNorm n ρ A s h dh) := by
  let hm := hh.1.aestronglyMeasurable
  let H := hm.mk h
  have e : h =ᵐ[round n] H := hm.ae_eq_mk
  have haW : weighted ρ ≪ round n := withDensity_absolutelyContinuous _ _
  have ew : h =ᵐ[weighted ρ] H := haW.ae_eq e
  have hGraph : VolumeHOne H dh := by
    obtain ⟨F,hF,hMass,hGrad⟩ := hh.2.2
    have hEq (j : ℕ) : (∫ x, (F j x-H x)^2 ∂round n) = ∫ x, (F j x-h x)^2 ∂round n :=
      integral_congr_ae (e.mono (fun x hx ↦ congrArg (fun z ↦ (F j x-z)^2) hx.symm))
    exact ⟨MemLp.ae_eq e (show MemLp h 2 (round n) from hh.1),hh.2.1,F,hF,by simpa only [hEq] using hMass,hGrad⟩
  have hS : {x | |a x| ≤ h x} =ᵐ[round n] {x | |a x| ≤ H x} :=
    e.mono fun x hx ↦ by simp only [Set.mem_ofPred_eq,hx]
  have hD : clipRegionBudget n ρ A s a h = clipRegionBudget n ρ A s a H := by
    unfold clipRegionBudget
    rw [Measure.restrict_congr_set hS,Measure.restrict_congr_set (haW.ae_le hS)]
  have hNorm : sobolevFormNorm n ρ A s h dh = sobolevFormNorm n ρ A s H dh := by
    have hMass : massSq (weighted ρ) h = massSq (weighted ρ) H :=
      integral_congr_ae (ew.mono fun _ hx ↦ congrArg (fun z : ℝ ↦ z^2) hx)
    unfold sobolevFormNorm
    rw [hMass]
  rw [hNorm,hD]
  exact sobolev_clipping_energy hn hp hs hC ha hb hm.measurable_mk hGraph
    hCenter hX hMassA hMassB hEnergyA hVolumeA

end YauGap.Geometry
