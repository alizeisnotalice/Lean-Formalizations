module

public import Gap.Geometry.CommonCurvatureParetoReal

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Recovery YauGap.Comparison
open scoped ContDiff InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 3400000 in
theorem common_w20_curvature_real (X : CommonPhysicalSources hn p pair s ι)
    {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b) (B : Transport.Range X (a/4) (96*b) T)
    (hCut : 4*cutoffTime T ≤ X.U)
    (hSmall₁ : (96*b)*(2^52:ℝ)*T^48 ≤ 1) (hSmall₂ : (96*b)*(2^196:ℝ)*T^36 ≤ 1)
    {h : ℝ → ℝ} (m : CommonMask X (a/4) (96*b) T 1 (commonProfileMask X h))
    (hRange : ∀ z, h z ∈ Icc (0:ℝ) 1) (hSupp : ∀ z ∉ Icc a b,h z = 0)
    {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] X.weight) (hLaw : raw (ρ*W) = X.law) :
    let G t := W*commonProfileMask X h t
    let H := commonRetainedWeight X W
    let I w := ∫ l in Ioo 0 (cutoffTime (Real.exp w)),timeKernel (Real.exp w) l*
      actualAngularCurvature (ρ := ρ) (A := A) hn l (G (Real.exp w)) (H (Real.exp w))
    let O := Iic (Real.log T)
    let K := 4*b*s*1*commonBandLength (a/4) (96*b)*(∑ i ∈ X.indices,
        X.c i*((X.component i).M^2*‖weightedH2Value p (X.component i).q‖^2))
    IntegrableOn I O ∧ (∫ w in O,|I w|) ≤ K := by
  intro G H I O K
  let μ := volume.restrict O
  let ν := volume.restrict (Ioi (1:ℝ))
  have hb := ha.trans_le hab
  have hs := B.hs
  have hK : 0 ≤ K := by
    have hL := commonBandLength_nonneg B.hc B.hcc
    have hS : 0 ≤ ∑ i ∈ X.indices,X.c i*((X.component i).M^2*‖weightedH2Value p (X.component i).q‖^2) :=
      Finset.sum_nonneg fun i hi => mul_nonneg (X.positive i hi).le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    unfold K
    positivity
  have hGm : Measurable (Function.uncurry G) := (hW.meas.comp measurable_snd).mul m.meas
  have hHm : Measurable (Function.uncurry H) := common_retained_charge_measurable X B.hs hW
  have hGmeas (t : ℝ) : Measurable (G t) := slice_measurable hGm t
  have hHmeas (t : ℝ) : Measurable (H t) := slice_measurable hHm t
  obtain ⟨M,hM⟩ := hW.bdd
  have hG (t : ℝ) : Charge (G t) := by
    refine ⟨hGmeas t,⟨M,?_⟩,?_⟩
    · intro x hx
      change |W x*h (scalePrimitive X.scale t x/s)| ≤ M
      rw [abs_mul,abs_of_nonneg (hRange _).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hRange _).2).trans (hM x hx)
    · intro x hx
      exact mul_nonneg (hW.pos _ hx) (hRange _).1
  have hH (t : ℝ) : Charge (H t) := by
    refine ⟨hHmeas t,⟨M,?_⟩,?_⟩
    · intro x hx
      have hχ := sharpHighScalarCutoff_mem_Icc (s/t^18) (X.scale t x)
      change |(1-sharpHighMovingCutoff s t (X.scale t) x)*W x| ≤ M
      simp only [sharpHighMovingCutoff,Function.comp_apply]
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hχ.2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hχ.1)).trans (hM x hx)
    · intro x hx
      exact mul_nonneg (sub_nonneg.mpr (sharpHighScalarCutoff_mem_Icc (s/t^18) (X.scale t x)).2)
        (hW.pos _ hx)
  have hInputs : ∀ᵐ t ∂logTime T, Charge (G t) ∧ Charge (H t) ∧ raw (ρ*H t) ≤ X.law ∧
      (∀ᵐ x ∂weighted ρ, G t x ≤ 1*X.weight x ∧
        (G t x ≠ 0 → x ∈ centralBand (a/4) (96*b) s X.scale t ∧ scalePrimitive X.scale t x ≤ b*s)) := by
    filter_upwards [ae_time T] with t ht
    have hSm : (96*b)*(2^52:ℝ)*t^48 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48) (by positivity)).trans hSmall₁
    refine ⟨hG _,hH _,(common_cutoff_charges X B.hs ht.1 hW hLaw).2.2.2.2.1,?_⟩
    filter_upwards [pair.2.2.1.2.1,hWL] with x hx hw
    constructor
    · change W x*h (scalePrimitive X.scale t x/s) ≤ 1*X.weight x
      rw [one_mul,← hw]
      exact mul_le_of_le_one_right (hW.pos _ hx) (hRange _).2
    · intro hz
      have hp : scalePrimitive X.scale t x/s ∈ Icc a b := by
        by_contra hOut
        apply hz
        change W x*h (scalePrimitive X.scale t x/s) = 0
        rw [hSupp _ hOut,mul_zero]
      exact ⟨common_time_active_band X B.hs ht.1 (B.time ht).1 hSm hx hp,
        (div_le_iff₀ B.hs).1 hp.2⟩
  have hBudget := actual_common_angular_curvature_budget B hCut hSmall₁ hSmall₂ hb.le zero_le_one G H hInputs
  rw [Components.time_map B.hT,Real.isOpenEmbedding_exp.measurableEmbedding.lintegral_map] at hBudget
  have hSet : {w : ℝ | Real.exp w ≤ T} = O := Set.ext fun _ => (Real.le_log_iff_exp_le B.hT).symm
  rw [hSet] at hBudget
  let Z w z := (96/z^97)*physicalAngularCurvature hn ρ A 0 (min (z*Real.exp w) (cutoffTime (Real.exp w)))
    (G (Real.exp w)) (H (Real.exp w))
  let Q (z : ℝ × ℝ) := min (max 0 z.2*Real.exp z.1) (cutoffTime (Real.exp z.1))
  let Z₀ (q : ℝ × ℝ) := (96/q.2^97)*
    physicalAngularCurvature hn ρ A 0 (Q q) (G (Real.exp q.1)) (H (Real.exp q.1))
  have hQ : Measurable Q :=
    ((measurable_const.max measurable_snd).mul (Real.measurable_exp.comp measurable_fst)).min
      ((Real.measurable_exp.comp measurable_fst).pow_const (11/12:ℝ))
  have hQ₀ (q : ℝ × ℝ) : (0:ℝ) ≤ Q q :=
    le_min (mul_nonneg (le_max_left _ _) (Real.exp_nonneg _)) (Real.rpow_nonneg (Real.exp_nonneg _) _)
  let G' (q : ℝ × ℝ) := G (Real.exp q.1)
  let H' (q : ℝ × ℝ) := H (Real.exp q.1)
  let Tmap (q : (ℝ × ℝ) × Amb n) := (Real.exp q.1.1,q.2)
  have hMap : Measurable Tmap := (Real.measurable_exp.comp measurable_fst.fst).prodMk measurable_snd
  have hGe : Measurable (Function.uncurry G ∘ Tmap) := hGm.comp hMap
  have hHe : Measurable (Function.uncurry H ∘ Tmap) := hHm.comp hMap
  have hG' : Measurable (Function.uncurry G') := hGe
  have hH' : Measurable (Function.uncurry H') := hHe
  have hd : Measurable (Function.uncurry (fun (_ : ℝ × ℝ) (_ : Amb n) => (0:Amb n))) := measurable_const
  obtain ⟨hGs,_,hGt,_,_⟩ := physical_angular_sources_borel pair hG' hd
  obtain ⟨hHs,_,hHt,_,_⟩ := physical_angular_sources_borel pair hH' hd
  have hScalar := physicalRotationTimePair_borel _ angularScalarAction_continuous.measurable
    angularScalarAction_isometry hn hGs hHs measurable_const hQ hQ₀
    (fun q => charge_memLp ((rho_charge p pair).mul (hG (Real.exp q.1))))
    (fun q => charge_memLp ((rho_charge p pair).mul (hH (Real.exp q.1))))
  have hTensor := physicalRotationTimePair_borel _ angularTensorAction_continuous.measurable
    angularTensorAction_isometry hn hGt hHt measurable_const hQ hQ₀
    (fun q => normalChargeCoordinates_memLp hn pair p (hG (Real.exp q.1)))
    (fun q => normalChargeCoordinates_memLp hn pair p (hH (Real.exp q.1)))
  have hZm : Measurable Z₀ := (measurable_const.div (measurable_snd.pow_const 97)).mul
    ((hTensor.sub (hScalar.div_const _)).const_mul _)
  have hEq : ∀ᵐ w ∂μ, ∀ᵐ z ∂ν, Z₀ (w,z) = Z w z := ae_of_all _ fun w =>
    (ae_restrict_mem measurableSet_Ioi).mono fun z hz => by
      unfold Z₀ Z Q
      dsimp only
      rw [max_eq_right (zero_lt_one.trans hz).le]
  have hAbs : (∫⁻ w,∫⁻ z,ENNReal.ofReal |Z w z| ∂ν ∂μ) ≤ ENNReal.ofReal K := by
    refine le_trans (le_of_eq ?_) hBudget
    apply lintegral_congr
    intro w
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hZ : 0 ≤ 96/z^97 := div_nonneg (by norm_num) (pow_nonneg (zero_lt_one.trans hz).le _)
    unfold Z
    rw [abs_mul,abs_of_nonneg hZ,ENNReal.ofReal_mul hZ]
  obtain ⟨_,hI,hAbsI⟩ := logDouble_absolute hZm hEq hK hAbs
  have he (w : ℝ) : (∫ z,Z w z ∂ν) = I w := (physical_curvature_pareto_real hn p pair (Real.exp_pos w)
    (Real.rpow_pos_of_pos (Real.exp_pos w) _) (hG _) (hH _)).2
  have hIeq : (fun w => ∫ z,Z w z ∂ν) = I := funext he
  rw [hIeq] at hI
  refine ⟨hI,?_⟩
  exact (integral_congr_ae (ae_of_all _ fun w => congrArg abs (he w).symm)).trans_le hAbsI

end YauGap.Geometry
