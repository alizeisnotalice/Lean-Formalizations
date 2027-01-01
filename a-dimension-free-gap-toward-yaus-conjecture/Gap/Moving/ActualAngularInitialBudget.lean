module

public import Gap.Moving.ActualAngularInitial
public import Gap.Moving.LogBandLength

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Selection YauGap.Geometry YauGap.Comparison YauGap.Transfer

def movingBandResidence (c C : ℝ) : ℝ :=
  8*Real.log (C/c)+Real.log ((2^52:ℝ)*C/c)/48

theorem movingBandResidence_nonneg {c C : ℝ} (hc : 0 < c) (hcc : c ≤ C) :
    0 ≤ movingBandResidence c C := by
  have h₀ : c ≤ (2^52 : ℝ)*C :=
    hcc.trans (le_mul_of_one_le_left (hc.trans_le hcc).le (by norm_num))
  unfold movingBandResidence
  exact add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hc).mpr hcc)))
    (div_nonneg (Real.log_nonneg ((one_le_div hc).mpr h₀)) (by norm_num))

set_option maxHeartbeats 1100000 in
/-- The actual mask spends at most the original fixed band length at
every point, against any finite physical source. -/
theorem actual_mask_log_integral {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M c C T) {D : ℝ} {F : ℝ → Amb n → ℝ} (m : MovingMask B D F)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∫⁻ w in Iic (Real.log T), ENNReal.ofReal (F (Real.exp w) x)) ≤
      ENNReal.ofReal D*ENNReal.ofReal (movingBandResidence c C) := by
  let J := Iic (Real.log T)
  let S := {w : ℝ | Real.exp w ≤ T ∧ c*s ≤ B.scale (Real.exp w) x ∧ B.scale (Real.exp w) x ≤ C*s}
  have hS₀ : S ⊆ J := fun w hw => (Real.le_log_iff_exp_le B.hT).mpr hw.1
  have hS : MeasurableSet S := by
    have h₁ : ∀ a ∈ J, 0 < Real.exp a ∧ Real.exp a < ε^2/32 := by
      intro a ha
      have h₀ : Real.exp a ≤ T := (Real.le_log_iff_exp_le B.hT).mp ha
      exact ⟨Real.exp_pos _,by linarith only [B.hTU,h₀,Real.exp_pos a]⟩
    have hv : ContinuousOn (fun w => B.scale (Real.exp w) x) J := by
      intro w hw
      have hh := actual_moving_scale_hasDerivAt hn B.p pair B.hs B.hε B.hb B.hM B.u B.q
        B.hq B.hu (h₁ w hw).1 (h₁ w hw).2 hx
      exact (hh.continuousAt.comp Real.continuous_exp.continuousAt).continuousWithinAt
    let V := J.piecewise (fun w => B.scale (Real.exp w) x) (fun _ => 0)
    have hV : Measurable V := hv.measurable_piecewise continuous_const.continuousOn measurableSet_Iic
    have hEq : S = J ∩ {w : ℝ | c*s ≤ V w ∧ V w ≤ C*s} := by
      ext w
      change (Real.exp w ≤ T ∧ c*s ≤ B.scale (Real.exp w) x ∧ B.scale (Real.exp w) x ≤ C*s) ↔
        w ∈ J ∧ (c*s ≤ V w ∧ V w ≤ C*s)
      by_cases hw : w ∈ J
      · rw [show V w = B.scale (Real.exp w) x from piecewise_eq_of_mem J _ _ hw]
        simp only [hw,true_and,show Real.exp w ≤ T from (Real.le_log_iff_exp_le B.hT).mp hw]
      · have h' : ¬ Real.exp w ≤ T := fun hl => hw ((Real.le_log_iff_exp_le B.hT).mpr hl)
        simp only [hw,h',false_and]
    rw [hEq]
    exact measurableSet_Iic.inter ((measurableSet_le measurable_const hV).inter
      (measurableSet_le hV measurable_const))
  have hB : (∫⁻ w in J, ENNReal.ofReal (F (Real.exp w) x)) ≤
      ∫⁻ w in J, S.indicator (fun _ => ENNReal.ofReal D) w := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    have ht : Real.exp w ∈ Ioc 0 T := ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
    by_cases hws : w ∈ S
    · rw [indicator_of_mem hws]
      exact ENNReal.ofReal_le_ofReal ((m.bd _ ht).sup x hx)
    · have hxc : x ∉ B.central (Real.exp w) := fun hh => hws ⟨ht.2,hh.1,hh.2⟩
      rw [indicator_of_notMem hws,(m.bd _ ht).van x hx hxc,ENNReal.ofReal_zero]
  rw [lintegral_indicator hS,Measure.restrict_restrict hS,inter_eq_left.mpr hS₀,
    lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter] at hB
  have hR : volume S ≤ ENNReal.ofReal (movingBandResidence c C) :=
    actual_log_band_length hn B.p pair B.hs B.hε B.hb B.hM B.u B.q B.hq B.hq₀ B.hu B.hc B.hcc B.hTU hx
  exact hB.trans (mul_le_mul_right hR _)

set_option maxHeartbeats 1900000 in
/-- The initial angular boundary term for the actual weak obstacle costs
at most (sK), retaining the fixed band occupation and amplitude constants. -/
theorem actual_angular_initial_log_budget {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M c C T) {D K : ℝ} {F H : ℝ → Amb n → ℝ}
    (hD : 0 ≤ D) (hW : Charge W)
    (hWL : W =ᵐ[weighted ρ] obstacleWeight b (weightedH2Value B.p B.u))
    (m : MovingMask B D F)
    (hH : ∀ t ∈ Ioc 0 T, Charge (H t))
    (hHW : ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n → H t x ≤ W x)
    (y : RoundDomain n) (hq : weightedH2Value B.p B.q = weightedH2X B.p pair.1.continuous s y)
    (hK : ⟪weightedH2Value B.p y,weightedH2L B.p A pair.2.1.continuous y⟫_ℝ +
      ⟪weightedH2Value B.p B.q,weightedH2L B.p A pair.2.1.continuous B.q⟫_ℝ ≤ K) :
    (∫⁻ w in Iic (Real.log T), ENNReal.ofReal
      (RoundNormal.angularI n hn ρ A 0 ((W*F (Real.exp w)) ∘ radial n) ((H (Real.exp w)) ∘ radial n))) ≤
      ENNReal.ofReal (M^6*D*movingBandResidence c C*s*K) := by
  let τ := weighted ρ
  let q := weightedH2Value B.p B.q
  let δ := fun x : Amb n => 1-hsSq (complement A x)
  have hδ : Continuous δ := by
    have hC : Continuous (fun x => Geometry.tensorCoordinates (complement A x)) :=
      (LinearMap.continuous_of_finiteDimensional Geometry.tensorCoordinates).comp
        (continuous_complement pair.2.1.continuous)
    exact continuous_const.sub (hC.norm.pow 2)
  have hδ₀ (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ δ x :=
    sub_nonneg.mpr (complement_hsSq_le_one hn hx (pair.2.2.2 x hx).2.1)
  have hQ := (Lp.aestronglyMeasurable q).aemeasurable
  let Q := fun x => min (|hQ.mk q x|) M
  have hQ₀ (x : Amb n) : 0 ≤ Q x := le_min (abs_nonneg _) B.hM
  have hQM : Charge Q :=
    ⟨(continuous_abs.measurable.comp hQ.measurable_mk).min measurable_const,⟨M,fun x _ =>
      (abs_of_nonneg (hQ₀ x)).le.trans (min_le_right _ _)⟩,fun x _ => hQ₀ x⟩
  have hqAE : Q =ᵐ[τ] fun x => |q x| := by
    filter_upwards [hQ.ae_eq_mk,B.hq] with x he hb
    unfold Q
    rw [← he,min_eq_left hb]
  have hQround : Q =ᵐ[round n] fun x => |q x| :=
    (Measure.absolutelyContinuous_of_le_smul B.p.le_weighted) hqAE
  have hWτ : ∀ᵐ x ∂τ, W x ≤ M^3*Q x := by
    filter_upwards [hWL,hqAE,B.hq,obstacle_solution_below hn B.p pair B.hs.le B.hε.le B.hu] with
      x hW₀ hQ' hQb huq
    rw [hW₀,hQ']
    let z := max (weightedH2Value B.p B.u x-b) 0
    have hz : z ≤ |q x| := max_le ((sub_le_self _ B.hb).trans (huq.trans (le_abs_self _))) (abs_nonneg _)
    have hz₀ : 0 ≤ z := le_max_right _ _
    have hzM := hz.trans hQb
    change z^4 ≤ M^3*|q x|
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hz₀ hzM _) hz hz₀ (pow_nonneg B.hM _)
  have hWR : ∀ᵐ x ∂round n, W x ≤ M^3*Q x :=
    (Measure.absolutelyContinuous_of_le_smul B.p.le_weighted) hWτ
  let P := fun x => (ρ x*Q x)*(ρ x*Q x)*δ x
  have hP : Measurable P := by
    have hG := pair.1.continuous.measurable.mul hQM.meas
    exact (hG.mul hG).mul hδ.measurable
  have hP₀ (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ P x := by
    have hδx := hδ₀ x hx
    simpa only [P,← pow_two] using mul_nonneg (sq_nonneg (ρ x*Q x)) hδx
  have hPI : Integrable P (round n) := angularDefect_integrable hn pair B.p hQM hQM
  have hPv : (∫ x, P x ∂round n) = normalDefect ρ A q := by
    unfold normalDefect
    apply integral_congr_ae
    filter_upwards [hQround] with x hx
    change (ρ x*Q x)*(ρ x*Q x)*δ x = (ρ x*q x)^2*δ x
    rw [hx,← pow_two,mul_pow,sq_abs,← mul_pow]
  have hPM : (∫⁻ x, ENNReal.ofReal (P x) ∂round n) ≤ ENNReal.ofReal (s*K) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hPI ((round_support n).mono hP₀),hPv]
    exact ENNReal.ofReal_le_ofReal (weighted_normal_defect_charge_budget hn B.p pair B.hs y B.q hq hK)
  have hPt (w : ℝ) (hw : w ≤ Real.log T) :
      ENNReal.ofReal (RoundNormal.angularI n hn ρ A 0 ((W*F (Real.exp w)) ∘ radial n)
        ((H (Real.exp w)) ∘ radial n)) ≤
        ∫⁻ x, ENNReal.ofReal (M^6)*ENNReal.ofReal (P x)*ENNReal.ofReal (F (Real.exp w) x) ∂round n := by
    let t := Real.exp w
    have ht : t ∈ Ioc 0 T := ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
    have hG := hW.mul ((m.bd _ ht).charge)
    have hI := angularDefect_integrable hn pair B.p hG (hH _ ht)
    rw [actual_rotation_angle_zero hn B.p pair hG (hH _ ht)]
    have hNonneg : ∀ᵐ x ∂round n, 0 ≤ (ρ x*(W*F t) x)*(ρ x*H t x)*δ x := by
      filter_upwards [round_support n] with x hx
      have hr := (pair.2.2.2 x hx).1.le
      exact mul_nonneg (mul_nonneg (mul_nonneg hr (hG.pos _ hx))
        (mul_nonneg hr ((hH _ ht).pos _ hx))) (hδ₀ _ hx)
    rw [ofReal_integral_eq_lintegral_ofReal hI hNonneg]
    apply lintegral_mono_ae
    filter_upwards [hWR,round_support n] with x hxw hx
    have hρ := (pair.2.2.2 x hx).1.le
    have hF := (m.bd _ ht).pos _ hx
    have hMW := mul_nonneg (pow_nonneg B.hM 3) (hQ₀ x)
    rw [← ENNReal.ofReal_mul (pow_nonneg B.hM 6),
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg B.hM 6) (hP₀ x hx))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (ρ x*((M^3*Q x)*F t x))*(ρ x*(M^3*Q x))*δ x := by
        apply mul_le_mul_of_nonneg_right _ (hδ₀ _ hx)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxw hF) hρ)
          (mul_le_mul_of_nonneg_left ((hHW _ ht _ hx).trans hxw) hρ)
          (mul_nonneg hρ ((hH _ ht).pos _ hx))
          (mul_nonneg hρ (mul_nonneg hMW hF))
      _ = M^6*P x*F t x := by unfold P; ring
  let I := Iic (Real.log T)
  let U := fun z : ℝ × Amb n => ENNReal.ofReal (M^6)*ENNReal.ofReal (P z.2)*
    ENNReal.ofReal (F (Real.exp z.1) z.2)
  have hU : Measurable U :=
    (measurable_const.mul (hP.ennreal_ofReal.comp measurable_snd)).mul
      ((m.hm.comp ((Real.continuous_exp.measurable.comp measurable_fst).prodMk
        measurable_snd)).ennreal_ofReal)
  refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Iic).mono hPt)).trans ?_
  change (∫⁻ w in I, (∫⁻ x, U (w,x) ∂round n)) ≤ _
  rw [lintegral_lintegral_swap (f := fun w x => U (w,x)) hU.aemeasurable]
  have hR := movingBandResidence_nonneg B.hc B.hcc
  have hI (x : Amb n) : Measurable (fun w => ENNReal.ofReal (F (Real.exp w) x)) :=
    (m.hm.comp (Real.continuous_exp.measurable.prodMk measurable_const)).ennreal_ofReal
  have hUp : (∫⁻ x, (∫⁻ w in I, U (w,x)) ∂round n) ≤
      (∫⁻ x, ENNReal.ofReal (M^6)*ENNReal.ofReal (D*movingBandResidence c C)*ENNReal.ofReal (P x) ∂round n) := by
    apply lintegral_mono_ae
    filter_upwards [round_support n] with x hx
    change (∫⁻ w in I, (ENNReal.ofReal (M^6)*ENNReal.ofReal (P x))*ENNReal.ofReal (F (Real.exp w) x)) ≤ _
    rw [lintegral_const_mul _ (hI x),ENNReal.ofReal_mul hD]
    calc
      _ ≤ (ENNReal.ofReal (M^6)*ENNReal.ofReal (P x))*
          (ENNReal.ofReal D*ENNReal.ofReal (movingBandResidence c C)) :=
        mul_le_mul_right (actual_mask_log_integral B m hx) _
      _ = _ := by ring
  refine hUp.trans ?_
  rw [lintegral_const_mul _ hP.ennreal_ofReal]
  apply (mul_le_mul_right hPM _).trans_eq
  rw [← ENNReal.ofReal_mul (pow_nonneg B.hM 6),← ENNReal.ofReal_mul
    (mul_nonneg (pow_nonneg B.hM 6) (mul_nonneg hD hR))]
  congr 1
  ring

end YauGap.Moving
