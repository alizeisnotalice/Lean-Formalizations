module

public import Gap.Geometry.CommonM6TimeSetup
public import Gap.Moving.ActualW3Absorb

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Recovery YauGap.Comparison
open scoped ContDiff InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonM6TailCoeff (C : ℝ) : ℝ := 2*(24*C*Real.exp 1935000)

set_option maxHeartbeats 1800000 in
theorem common_m6_angles (X : CommonPhysicalSources hn p pair s ι)
    {a b T : ℝ} (ha : 0 < a) (B : Transport.Range X (a/4) (96*b) T) (hT₁ : T ≤ 1)
    {h : ℝ → ℝ} (m : CommonMask X (a/4) (96*b) T 1 (commonProfileMask X h))
    (hSupp : ∀ z ∉ Icc a b,h z = 0)
    {W : Amb n → ℝ} (hW : Charge W) (hLaw : raw (ρ*W) = X.law)
    {K : ℝ} (hK : 0 ≤ K) (hMass : (X.law univ).toReal ≤ K) :
    let μ := volume.restrict (Iic (Real.log T))
    let I := ∫ w,commonFullAngle X h W w ∂μ
    let J := ∫ w,commonM6KeptAngle X h W w ∂μ
    let H := average T (fun q => ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A
      (q.2*Real.exp q.1) ((W*commonProfileMask X h (Real.exp q.1)) ∘ radial n) (W ∘ radial n)))
    let R := commonAngleParetoCost (1/6400) 1 (a/4) (96*b)
    let V := commonAngleParetoCost 1 1 (a/4) (96*b)
    let S := commonM6TailCoeff (96*b)
    Integrable (commonM6KeptAngle X h W) μ →
    0 ≤ I ∧ ENNReal.ofReal J ≤ H ∧ H ≤ ENNReal.ofReal J+ENNReal.ofReal (S*(s*K)) ∧
      H ≤ ENNReal.ofReal (1+(1/6400:ℝ))*ENNReal.ofReal I+ENNReal.ofReal (R*(s*K)) ∧
      ENNReal.ofReal I ≤ ENNReal.ofReal (2:ℝ)*H+ENNReal.ofReal (V*(s*K)) := by
  intro μ I J H R V S hJ
  have hC := B.hc.trans_le B.hcc
  have hQ : Measurable (uncurry (fun t (z : ℝ) => z*t)) := measurable_snd.mul measurable_fst
  let P := (X.law univ).toReal
  obtain ⟨hP,hI⟩ := common_angular_pareto_log_integrable X B m
    (common_profile_early_zero X B.hs ha hSupp) hW hLaw
    (H := fun _ => W) (fun _ _ => hW) (hW.meas.comp measurable_snd)
    (ENNReal.toReal_nonneg : 0 ≤ P) (fun _ _ => by rw [hLaw]) hQ
    (fun t ht z hz => by simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hz.le ht.1.le : 1*t ≤ z*t))
  have hI₀ : 0 ≤ᵐ[μ] commonFullAngle X h W :=
    (ae_restrict_mem measurableSet_Iic).mono fun w hw => (hP w hw).1
  have hIi : Integrable (commonFullAngle X h W) μ := hI
  have hIeq : ENNReal.ofReal I = average T (fun q => ENNReal.ofReal (RoundNormal.angularI n hn ρ A
      (q.2*Real.exp q.1) ((W*commonProfileMask X h (Real.exp q.1)) ∘ radial n) (W ∘ radial n))) := by
    unfold I Comparison.average
    rw [ofReal_integral_eq_lintegral_ofReal hIi hI₀]
    exact lintegral_congr_ae ((ae_restrict_mem measurableSet_Iic).mono fun w hw => (hP w hw).2)
  have hLawU : X.law univ = ENNReal.ofReal P :=
    ENNReal.ofReal_toReal ((X.law_mass_sq_budget B.hs.le).trans_lt ENNReal.ofReal_lt_top).ne
      |>.symm
  obtain ⟨hKJ,hT⟩ := common_bivector_tail_bridge X B hT₁ hW hLaw m hK
    (by rw [hLaw]; exact hMass) hJ
  have hR : 0 ≤ R := commonAngleParetoCost_nonneg (by norm_num) zero_le_one B.hc B.hcc
  have hV : 0 ≤ V := commonAngleParetoCost_nonneg (by norm_num : (0:ℝ) < 1) zero_le_one B.hc B.hcc
  have hS : 0 ≤ S := by unfold S commonM6TailCoeff; positivity
  have hT₇ : T^7/7 ≤ 1 :=
    (div_le_div_of_nonneg_right (pow_le_one₀ B.hT.le hT₁) (by norm_num)).trans (by norm_num)
  have hTail : H ≤ ENNReal.ofReal J+ENNReal.ofReal (S*(s*K)) := by
    refine hT.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    change S*s*K*(T^7/7) ≤ _
    rw [mul_assoc S s K]
    exact mul_le_of_le_one_right (mul_nonneg hS (mul_nonneg B.hs.le hK)) hT₇
  have hEnn (r : ℝ) (hr : 0 ≤ r) :
      ENNReal.ofReal (r*s)*X.law univ ≤ ENNReal.ofReal (r*(s*K)) := by
    rw [hLawU,← ENNReal.ofReal_mul (mul_nonneg hr B.hs.le),mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMass B.hs.le) hr)
  refine ⟨integral_nonneg_of_ae hI₀,hKJ,hTail,?_,?_⟩
  · have hF := (common_angle_pareto_comparison X m hW hLaw (η := 1/6400) (by norm_num)).1
    rw [← hIeq] at hF
    exact hF.trans (add_le_add le_rfl (hEnn R hR))
  · have hRev := (common_angle_pareto_comparison X m hW hLaw (η := 1) (by norm_num)).2
    rw [← hIeq] at hRev
    exact (hRev.trans (add_le_add le_rfl (hEnn V hV))).trans_eq (by unfold H; norm_num)

end YauGap.Geometry
