module

public import Gap.Geometry.CommonAngleParetoComparison
public import Gap.Moving.ActualAngularTailBudget
public import Gap.Moving.ActualPositiveAngleBorel

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Heat YauGap.Comparison YauGap.Transfer
open scoped ContDiff InnerProductSpace ENNReal

namespace YauGap.Geometry

/-- Nonnegative true angular pairings have Borel representatives jointly
in the physical heat time and in the moving charge. -/
theorem common_angle_pair_borel {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {p : RoundDensityBounds ρ} {pair₀ : SmoothPair ρ A} {s T : ℝ} {ι : Type*}
    (X : CommonPhysicalSources hn p pair₀ s ι) (hW : Charge W)
    {F : ℝ → Amb n → ℝ} {D c C : ℝ} (m : CommonMask X c C T D F) :
    ∃ I J : ℝ × ℝ → ℝ≥0∞, Measurable I ∧ Measurable J ∧
      ∀ t ∈ Ioc 0 T, ∀ l,
        I (t,l) = ENNReal.ofReal (RoundNormal.angularI n hn ρ A l ((W*F t) ∘ radial n) (W ∘ radial n)) ∧
        J (t,l) = ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A l ((W*F t) ∘ radial n) (W ∘ radial n)) := by
  let G t := ρ*(W*F t)
  let V := ρ*W
  let X := (ℝ × ℝ) × Amb n
  have hV : Charge V := (rho_charge p pair₀).mul hW
  have hG : Measurable (uncurry G) :=
    (((rho_charge p pair₀).meas.comp measurable_snd).mul
      ((hW.meas.comp measurable_snd).mul m.meas))
  let P (D₀ : Test n) (p : ℝ × ℝ) := pair hn p.2 (G p.1) V D₀
  have hP (D₀ : Test n) (hD : Observable D₀) : Measurable (P D₀) := by
    have hR : Measurable (fun z : X => row hn z.1.2 V D₀ z.2) :=
      row_measurable hn hD measurable_fst.snd measurable_snd (hV.meas.comp measurable_snd)
    have hz : Measurable (fun z : X => G z.1.1 z.2) :=
      hG.comp (measurable_fst.fst.prodMk measurable_snd)
    have hj : Measurable (fun z : X => ENNReal.ofReal (G z.1.1 z.2)*ENNReal.ofReal (row hn z.1.2 V D₀ z.2)) :=
      hz.ennreal_ofReal.mul hR.ennreal_ofReal
    exact hj.lintegral_prod_right'
  refine ⟨P (tangentLoss A),P (exteriorLoss A),hP _ (tangent_obs hn pair₀),hP _ (exterior_obs hn pair₀),?_⟩
  intro t ht l
  exact actual_pair hn p pair₀ l (hW.mul (m.mask _ ht).charge) hW

set_option maxHeartbeats 900000 in
/-- The genuine angular forms against any band mask are bounded by its
scalar mixed heat envelope, using the original receiving law and the
original nonnegative source. -/
theorem common_masked_angles_le_of_heat_envelope {n : ℕ} {ρ F W H : Amb n → ℝ}
    {A : Amb n → End n} {hn : 0 < n} {pair : SmoothPair ρ A} {s c C : ℝ} {ι : Type*} {p : RoundDensityBounds ρ}
    (X : CommonPhysicalSources hn p pair s ι) {t l D K : ℝ}
    (hs : 0 < s) (hl : 0 < l) (hW : Charge W) (hH : Charge H)
    (hLaw : raw (ρ*W) = X.law) (m : MaskAt (centralBand c C s X.scale t) D F)
    (hK : ∀ᵐ y ∂raw (ρ*H), measureHeat (X.law.restrict (centralBand c C s X.scale t)) l y ≤ K) :
    let C₁ := D*K*((raw (ρ*H)) univ).toReal
    RoundNormal.angularI n hn ρ A l ((W*F) ∘ radial n) (H ∘ radial n) ∈ Icc 0 C₁ ∧
    RoundNormal.angularIHat n hn ρ A l ((W*F) ∘ radial n) (H ∘ radial n) ∈ Icc 0 C₁ := by
  let ν := raw (ρ*H)
  let μ := raw (ρ*(W*F))
  let σ := X.law.restrict (centralBand c C s X.scale t)
  have hμ : Charge (ρ*(W*F)) := (rho_charge p pair).mul (hW.mul m.charge)
  have hν : Charge (ρ*H) := (rho_charge p pair).mul hH
  let : IsFiniteMeasure ν := hν.finite
  let : IsFiniteMeasure μ := hμ.finite
  have hb : (∫ x, measureHeat ν l x ∂μ) ≤ D*K*(ν univ).toReal := by
    apply integral_measureHeat_le_of_density hn (raw_support _) (raw_support _) hl
    filter_upwards [hK,raw_support (ρ*H)] with y hy hY
    have hSet := Transport.band_measurable X hs.le c C t
    have hh := heat_mask hSet ((rho_charge p pair).mul hW) m hn hl hY
    rw [hLaw] at hh
    rw [mul_assoc,heat_raw hμ hl] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hy m.hd)
  obtain ⟨h₁,h₂⟩ := actual_angles_le_scalar hn p pair hl (hW.mul m.charge) hH
  have hE := actual_scalar_pairing_raw p pair hl (hW.mul m.charge) hH
  change _ = (∫ x, measureHeat ν l x ∂μ) at hE
  exact ⟨⟨h₁.1,h₁.2.trans (hE.trans_le hb)⟩,⟨h₂.1,h₂.2.trans (hE.trans_le hb)⟩⟩

/-- Exact large-time pointwise cost for both angles, before averaging the
Pareto tail. Its absolute coefficient is independent of the dimension. -/
theorem common_long_angular_tail {n : ℕ} {ρ F W H : Amb n → ℝ}
    {A : Amb n → End n} {hn : 0 < n} {pair : SmoothPair ρ A} {s c C T : ℝ} {ι : Type*} {p : RoundDensityBounds ρ}
    (X : CommonPhysicalSources hn p pair s ι) {t l D : ℝ}
    (B : Transport.Range X c C T)
    (ht : t ∈ Ioc 0 T) (htl : t ≤ l) (hW : Charge W) (hH : Charge H)
    (hLaw : raw (ρ*W) = X.law) (m : MaskAt (centralBand c C s X.scale t) D F) :
    let C₁ := D*((24*C*Real.exp 1935000)*(s/t))*((raw (ρ*H)) univ).toReal
    RoundNormal.angularI n hn ρ A l ((W*F) ∘ radial n) (H ∘ radial n) ∈ Icc 0 C₁ ∧
    RoundNormal.angularIHat n hn ρ A l ((W*F) ∘ radial n) (H ∘ radial n) ∈ Icc 0 C₁ := by
  apply common_masked_angles_le_of_heat_envelope X B.hs (ht.1.trans_le htl) hW hH hLaw m
  filter_upwards [raw_support (ρ*H)] with y hy
  have hl := ht.1.trans_le htl
  have hh := common_band_heat_uniform X B.hs B.hc B.hcc ht.1 hl (B.time ht).1 (B.time ht).2 hy
  have he : max 1 ((t/l)^(3/4:ℝ)) = 1 := max_eq_left
    (Real.rpow_le_one (div_nonneg ht.1.le hl.le) ((div_le_one hl).2 htl) (by norm_num))
  exact hh.trans_eq (by rw [he,mul_one])

set_option maxHeartbeats 1000000 in
/-- Both large-time angular errors in (W:3) have total logarithmic
cost of order (s times the source mass). -/
theorem common_angular_tail_log_budget {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s c C T : ℝ} {ι : Type*} {p : RoundDensityBounds ρ}
    (X : CommonPhysicalSources hn p pair s ι) (B : Transport.Range X c C T) (hT₁ : T ≤ 1)
    {D P : ℝ} {F H : ℝ → Amb n → ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P)
    (hW : Charge W) (hLaw : raw (ρ*W) = X.law) (m : CommonMask X c C T D F)
    (hH : ∀ t ∈ Ioc 0 T, Charge (H t))
    (hMass : ∀ t ∈ Ioc 0 T, ((raw (ρ*H t)) univ).toReal ≤ P) :
    let I := fun t l => RoundNormal.angularI n hn ρ A l ((W*F t) ∘ radial n) ((H t) ∘ radial n)
    let J := fun t l => RoundNormal.angularIHat n hn ρ A l ((W*F t) ∘ radial n) ((H t) ∘ radial n)
    (∫⁻ a in Iic (Real.log T), ∫⁻ l in Ioi (cutoffTime (Real.exp a)),
      ENNReal.ofReal (movingHeatTimeDensity (Real.exp a) l*(I (Real.exp a) l+J (Real.exp a) l))) ≤
      ENNReal.ofReal (2*D*(24*C*Real.exp 1935000)*s*P*(T^7/7)) := by
  let I := fun t l => RoundNormal.angularI n hn ρ A l ((W*F t) ∘ radial n) ((H t) ∘ radial n)
  let J := fun t l => RoundNormal.angularIHat n hn ρ A l ((W*F t) ∘ radial n) ((H t) ∘ radial n)
  let R := 2*D*(24*C*Real.exp 1935000)*s*P
  have hR : 0 ≤ R := by
    have := B.hc.trans_le B.hcc
    have := B.hs
    dsimp only [R]
    positivity
  have hPoint (a : ℝ) (ha : a ≤ Real.log T) :
      (∫⁻ l in Ioi (cutoffTime (Real.exp a)),
        ENNReal.ofReal (movingHeatTimeDensity (Real.exp a) l*(I (Real.exp a) l+J (Real.exp a) l))) ≤
        ENNReal.ofReal (R*(Real.exp a)^7) := by
    let t := Real.exp a
    have ht : t ∈ Ioc 0 T := ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp ha⟩
    have ht₁ := ht.2.trans hT₁
    have hL := cutoffTime_ge ht.1 ht₁
    have hR₁ : 0 ≤ R/t := div_nonneg hR ht.1.le
    have hP₁ : Measurable (fun l : ℝ => ENNReal.ofReal (movingHeatTimeDensity t l)) := by
      apply ENNReal.measurable_ofReal.comp
      unfold movingHeatTimeDensity
      fun_prop
    calc
      _ ≤ ∫⁻ l in Ioi (cutoffTime t), ENNReal.ofReal (R/t)*ENNReal.ofReal (movingHeatTimeDensity t l) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
        have htl := hL.trans hl.le
        have hb := common_long_angular_tail X B ht htl hW (hH _ ht) hLaw (m.mask _ ht)
        have hC := B.hc.trans_le B.hcc
        have hS := B.hs
        have hM : D*((24*C*Real.exp 1935000)*(s/t))*((raw (ρ*H t)) univ).toReal ≤
            D*((24*C*Real.exp 1935000)*(s/t))*P :=
          mul_le_mul_of_nonneg_left (hMass _ ht) (by positivity)
        have hb' : I t l+J t l ≤ R/t := by
          apply (add_le_add (hb.1.2.trans hM) (hb.2.2.trans hM)).trans_eq
          dsimp only [R]
          ring
        rw [← ENNReal.ofReal_mul hR₁,mul_comm (R/t)]
        apply ENNReal.ofReal_le_ofReal
        refine mul_le_mul_of_nonneg_left hb' ?_
        unfold movingHeatTimeDensity
        have hl₀ := ht.1.trans_le htl
        positivity
      _ = _ := by
        rw [lintegral_const_mul _ hP₁,moving_heat_density_tail ht.1 ht₁,← ENNReal.ofReal_mul hR₁]
        congr 1
        field_simp [ht.1.ne']
        rfl
  calc
    _ ≤ ∫⁻ a in Iic (Real.log T), ENNReal.ofReal (R*(Real.exp a)^7) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Iic] with a ha
      exact hPoint a ha
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul hR]
      rw [lintegral_const_mul _ ((Real.continuous_exp.measurable.pow_const 7).ennreal_ofReal)]
      have h := log_time_power_lintegral (a := 7) (by norm_num) B.hT
      norm_cast at h
      rw [h,← ENNReal.ofReal_mul hR]

end YauGap.Geometry
