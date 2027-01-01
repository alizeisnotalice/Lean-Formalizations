module

public import Gap.Geometry.CommonHighCutoffAngle
public import Gap.Moving.ClippedParetoPhysicalTime

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Heat YauGap.Comparison
open scoped ContDiff InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 900000 in
theorem common_cutoff_charges (X : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t : ℝ} (ht : 0 < t) {W : Amb n → ℝ} (hW : Charge W)
    (hLaw : raw (ρ*W) = X.law) :
    let χ := sharpHighMovingCutoff s t (X.scale t)
    let J x := χ x*W x
    let H x := (1-χ x)*W x
    Charge J ∧ Charge H ∧ W = H+J ∧ raw (ρ*J) ≤ X.law ∧ raw (ρ*H) ≤ X.law ∧
      (∀ᵐ x ∂raw (ρ*J),(t^18)⁻¹ ≤ X.scale t x/s) := by
  intro χ J H
  have hχm : Measurable χ := by
    have hm : Measurable (X.scale t) := slice_measurable (X.scale_joint_measurable hs.le) t
    exact ((sharpHighScalarCutoff_smooth (div_pos hs (pow_pos ht 18))).continuous.measurable.comp hm)
  have hχ (y : Amb n) : χ y ∈ Icc (0:ℝ) 1 := sharpHighScalarCutoff_mem_Icc _ _
  have hχJ : Charge χ := ⟨hχm,⟨1,fun y _ =>
    (abs_of_nonneg (hχ y).1).le.trans (hχ y).2⟩,fun y _ => (hχ y).1⟩
  have hχH : Charge (fun y => 1-χ y) :=
    ⟨measurable_const.sub hχm,⟨1,fun y _ => by
        rw [abs_of_nonneg (sub_nonneg.mpr (hχ y).2)]
        exact sub_le_self _ (hχ y).1⟩,fun y _ => sub_nonneg.mpr (hχ y).2⟩
  have hJ : Charge J := hχJ.mul hW
  have hH : Charge H := hχH.mul hW
  have hSplit : W = H+J := funext fun x => by
    change W x = (1-χ x)*W x+χ x*W x
    ring
  have hMass (f : Amb n → ℝ) (hf : ∀ x, ‖x‖ = Real.sqrt n → f x ≤ W x) :
      raw (ρ*f) ≤ X.law := by
    rw [← hLaw]
    apply withDensity_mono
    filter_upwards [round_support n] with x hx
    change ENNReal.ofReal (ρ x*f x) ≤ ENNReal.ofReal (ρ x*W x)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hf x hx) (pair.2.2.2 x hx).1.le)
  refine ⟨hJ,hH,hSplit,?_,?_,?_⟩
  · exact hMass J fun x hx => mul_le_of_le_one_left (hW.pos _ hx) (hχ x).2
  · exact hMass H fun x hx => mul_le_of_le_one_left (hW.pos _ hx) (sub_le_self _ (hχ x).1)
  · unfold raw
    apply (ae_withDensity_iff ((rho_charge p pair).mul hJ).meas.ennreal_ofReal).2
    filter_upwards with x hx
    apply le_of_not_gt
    intro h
    have hχ₀ : χ x = 0 := sharpHighMovingCutoff_low hs ht h.le
    apply hx
    change ENNReal.ofReal (ρ x*(χ x*W x)) = 0
    rw [hχ₀,zero_mul,mul_zero,ENNReal.ofReal_zero]

def commonCutoffNearCoeff (C : ℝ) := 192*C*Real.exp 1935000+bandHeatConstant C

set_option maxHeartbeats 1800000 in
theorem common_angular_cutoff_at_time (X : CommonPhysicalSources hn p pair s ι)
    {c C T t : ℝ} (B : Transport.Range X c C T)
    (ht : t ∈ Ioc 0 T) (ht₁ : t ≤ 1) (hCut : 2*cutoffTime t ≤ X.U)
    (hN : (10^9:ℝ)*((8:ℕ)+1) ≤ -Real.log t) (hLog : Real.log C ≤ 3*(-Real.log t))
    {F W : Amb n → ℝ} (m : MaskAt (centralBand c C s X.scale t) 1 F)
    (hW : Charge W) (hLaw : raw (ρ*W) = X.law) {P : ℝ}
    (hP : 0 ≤ P) (hMass : (X.law univ).toReal ≤ P) :
    let χ := sharpHighMovingCutoff s t (X.scale t)
    let H x := (1-χ x)*W x
    let I f l := RoundNormal.angularI n hn ρ A l ((W*F) ∘ radial n) (f ∘ radial n)
    movingPareto (fun z => ENNReal.ofReal (I W (z*t))) ≤
      movingPareto (fun z => ENNReal.ofReal (I H (min (z*t) (cutoffTime t))))+
      ENNReal.ofReal ((commonCutoffNearCoeff C+angularCutoffFarCoeff C)*s*P*t^7) := by
  intro χ H I
  let J x := χ x*W x
  let L := cutoffTime t
  let C₁ := commonCutoffNearCoeff C
  let C₂ := angularCutoffFarCoeff C
  let μ := raw (ρ*J)
  have hC := B.hc.trans_le B.hcc
  have hs := B.hs
  have ht₀ := ht.1
  have hC₁ : 0 ≤ C₁ := by unfold C₁ commonCutoffNearCoeff bandHeatConstant; positivity
  have hC₂ : 0 ≤ C₂ := by unfold C₂ angularCutoffFarCoeff; positivity
  have hL : t ≤ L := cutoffTime_ge ht.1 ht₁
  obtain ⟨hJ,hH,hSplit,hJle,_,hHigh⟩ := common_cutoff_charges X B.hs ht.1 hW hLaw
  let : IsFiniteMeasure μ := ((rho_charge p pair).mul hJ).finite
  let : IsFiniteMeasure X.law := ⟨(X.law_mass_sq_budget B.hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hJM : (μ univ).toReal ≤ P :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (hJle univ)).trans hMass
  have hBridge := pareto_angular_cutoff_le hn p pair ht.1 hL (hW.mul m.charge) hW hH hJ hSplit
  let u l := ENNReal.ofReal (movingHeatTimeDensity t l)
  have hu : Measurable u := by unfold u movingHeatTimeDensity; fun_prop
  have huMass : (∫⁻ l in Ioi t,u l) = 1 := by
    have hm := movingPareto_physical_time ht.1 (measurable_const (a := (1:ℝ≥0∞)))
    simp only [mul_one] at hm
    rw [← hm]
    unfold movingPareto
    simp only [mul_one]
    rw [← ofReal_integral_eq_lintegral_ofReal movingPareto_density_integrable
      ((ae_restrict_mem measurableSet_Ioi).mono fun z hz => by
        have hz₀ : 0 < z := zero_lt_one.trans hz
        positivity),movingPareto_density_mass,ENNReal.ofReal_one]
  have hNear : (∫⁻ l in Ioc t L,ENNReal.ofReal (movingHeatTimeDensity t l*I J l)) ≤
      ENNReal.ofReal (C₁*s*P*t^7) := by
    let K := C₁*s*P*t^7
    have hK : 0 ≤ K := by unfold K; positivity
    have hPt (l : ℝ) (hl : l ∈ Ioc t L) : I J l ≤ K := by
      have hl₀ := ht.1.trans hl.1
      have hI := (common_masked_angles_le_scalar_pairing X B ht hl₀ hW hJ hLaw m).1.2
      simp only [one_mul] at hI
      have h := actual_common_high_band_heat_source_mass X B.hs B.hc B.hcc ht.1 hl₀
        (B.time ht).1 (B.time ht).2 hl.2 hCut 8 hN hLog (raw_support (ρ*J)) hHigh
      rw [ite_eq_right (not_le_of_gt hl.1)] at h
      dsimp only at h
      rw [mul_one] at h
      refine hI.trans (h.trans ?_)
      change C₁*(s/t)*t^8*(μ univ).toReal ≤ _
      exact (mul_le_mul_of_nonneg_left hJM (by positivity)).trans_eq (by
        unfold K
        field_simp [ht.1.ne'])
    calc
      _ ≤ ∫⁻ l in Ioc t L, ENNReal.ofReal K*u l := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (s := Ioc t L) measurableSet_Ioc] with l hl
        have hl₀ := ht.1.trans hl.1
        rw [← ENNReal.ofReal_mul hK,mul_comm K]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hPt l hl)
          (by unfold movingHeatTimeDensity; positivity))
      _ ≤ ∫⁻ l in Ioi t, ENNReal.ofReal K*u l := lintegral_mono_set Ioc_subset_Ioi_self
      _ = _ := by rw [lintegral_const_mul _ hu,huMass,mul_one]
  have hFar : (∫⁻ l in Ioi L,ENNReal.ofReal (movingHeatTimeDensity t l*I W l)) ≤
      ENNReal.ofReal (C₂*s*P*t^7) := by
    let K := C₂*(s/t)*P
    have hK : 0 ≤ K := by unfold K; positivity
    calc
      _ ≤ ∫⁻ l in Ioi L, ENNReal.ofReal K*u l := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (s := Ioi L) measurableSet_Ioi] with l hl
        have hl₀ := ht.1.trans_le (hL.trans hl.le)
        have hb := (common_long_angular_tail X B ht (hL.trans hl.le) hW hW hLaw m).1.2
        have hh : I W l ≤ K := by
          rw [hLaw] at hb
          have hcoef : 0 ≤ C₂*(s/t) := mul_nonneg hC₂ (div_nonneg hs.le ht₀.le)
          have hBnd : I W l ≤ C₂*(s/t)*(X.law univ).toReal := by
            simpa only [one_mul,C₂,angularCutoffFarCoeff] using hb
          exact hBnd.trans (mul_le_mul_of_nonneg_left hMass hcoef)
        rw [← ENNReal.ofReal_mul hK,mul_comm K]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hh
          (by unfold movingHeatTimeDensity; positivity))
      _ = _ := by
        rw [lintegral_const_mul _ hu,moving_heat_density_tail ht.1 ht₁,← ENNReal.ofReal_mul hK]
        congr 1
        unfold K
        field_simp [ht.1.ne']
  have h := hBridge.trans (add_le_add (add_le_add_right hNear _) hFar)
  change movingPareto (fun z => ENNReal.ofReal (I W (z*t))) ≤
    movingPareto (fun z => ENNReal.ofReal (I H (min (z*t) L)))+ENNReal.ofReal (C₁*s*P*t^7)+
      ENNReal.ofReal (C₂*s*P*t^7) at h
  rw [add_assoc,← ENNReal.ofReal_add (by positivity) (by positivity)] at h
  exact h.trans_eq (by congr 2; ring)

end YauGap.Geometry
