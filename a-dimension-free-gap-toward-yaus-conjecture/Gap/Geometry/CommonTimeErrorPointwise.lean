module

public import Gap.Geometry.CommonTimeErrorSplit
public import Gap.Geometry.CommonEarlyTangentBudget
public import Gap.Geometry.CommonTailGradientBudget

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace TensorProduct YauGap.Moving YauGap.Endpoint YauGap.Heat
open scoped ContDiff Topology TensorProduct InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

private theorem norm_add_add_sq_le {H : Type*} [NormedAddCommGroup H] (a b c : H) :
    ‖a+b+c‖^2 ≤ 3*(‖a‖^2+‖b‖^2+‖c‖^2) := by
  have h := (norm_add_le (a+b) c).trans (add_le_add_left (norm_add_le a b) ‖c‖)
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [h',sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖b‖-‖c‖),sq_nonneg (‖a‖-‖c‖)]

private theorem projected_bivector_sq_le {n : ℕ} (hn : 0<n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {e : Amb n ⊗[ℝ] Amb n} (he : ‖e‖ = 1) (z : Amb n) :
    ‖lineComplement e (sphereBivector n x z)‖^2 ≤ ‖z‖^2 := by
  have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hr : ‖(Real.sqrt (n:ℝ))⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hs.le),hx,inv_mul_cancel₀ hs.ne']
  rw [Endpoint.norm_lineComplement_arbitrary_sq he,sphereBivector,Endpoint.bivector_norm_sq_gram,
    hr,one_pow,one_mul]
  nlinarith only [sq_nonneg (⟪(Real.sqrt (n:ℝ))⁻¹ • x,z⟫_ℝ),
    sq_nonneg (⟪e,bivector ((Real.sqrt (n:ℝ))⁻¹ • x) z⟫_ℝ)]

theorem common_movingHeatTimeDensity_eq {t l : ℝ} (ht : 0 < t) (hlt : t ≤ l) :
    movingHeatTimeDensity t l = 96*(timeKernel t l/l) := by
  have hl := ht.trans_le hlt
  rw [movingHeatTimeDensity,timeKernel_eq_power ht.le hl hlt,div_pow]
  field_simp


set_option maxHeartbeats 1400000 in
theorem common_time_error_pointwise (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t L C₀ : ℝ} (ht : 0 < t) (hC : 0 < C₀) (htL : t ≤ L) (hL : L ≤ 2*cutoffTime t)
    (htU : 2*t ≤ Q.U) (hCut : 4*cutoffTime t ≤ Q.U)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {e : Amb n ⊗[ℝ] Amb n} (he : ‖e‖ = 1)
    (hv : Q.scale t x ≤ C₀*s) :
    let τ := weighted ρ
    let R := commonHeatedCorrection Q
    let E := commonRelativeStrain Q
    ‖movingBivectorError n τ A Q.weight Q.scale t L x e‖^2 ≤
      3*(C₀*s)*(96^2*48*(∫ l in Ioc L Q.U,timeKernel t l/l*Q.raw l x)+
        (∫ l in Ioc t L,movingHeatTimeDensity t l*l*stressHeatApply τ E l x)+
        96^2*10*(∫ l in Ioc t L,(t/l)^96*R l x/l)) := by
  let U := Q.U
  let τ := weighted ρ
  let W := Q.weight
  let v := Q.scale
  let H := Q.raw
  let m := activeSaturation s H
  let R := commonHeatedCorrection Q
  let E := commonRelativeStrain Q
  let w := movingHeatTimeDensity t
  let P := (lineComplement e).comp (sphereBivectorCLM n x)
  let I := Ioc L U
  let J := Ioc t L
  let X := ∫ l in I, (timeKernel t l/l) • gradS (m l) x
  let Y := ∫ l in J, (w l*l) • lineComplement e (commonTangentialHeat Q l x)
  let Z := ∫ l in J, ((t/l)^96:ℝ) • gradS (R l) x
  let F := ∫ l in I, timeKernel t l/l*H l x
  let B := ∫ l in J, w l*l*stressHeatApply τ E l x
  let N := ∫ l in J, (t/l)^96*R l x/l
  change ‖movingBivectorError n τ A W v t L x e‖^2 ≤
    3*(C₀*s)*(96^2*48*F+B+96^2*10*N)
  have hLU : L ≤ U := by dsimp only [U]; linarith only [hCut,hL,ht,htL]
  have hEq := common_moving_time_error_split Q hs
    ht hC htL hL htU hCut htSmall hSmall hx e hv
  change movingBivectorError n τ A W v t L x e =
    P (∫ l in I, w l • gradS (m l) x)+Y+
    P (∫ l in J, (w l*l) • gradS (R l) x) at hEq
  have hXeq : (∫ l in I, w l • gradS (m l) x) = (96:ℝ) • X := by
    rw [← integral_smul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro l hl
    change w l • gradS (m l) x = (96:ℝ) • ((timeKernel t l/l) • gradS (m l) x)
    rw [show w l = 96*(timeKernel t l/l) from common_movingHeatTimeDensity_eq ht (htL.trans hl.1.le),
      mul_smul]
  have hZeq : (∫ l in J, (w l*l) • gradS (R l) x) = (96:ℝ) • Z := by
    rw [← integral_smul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro l hl
    have hl₀ := ht.trans hl.1
    let g := gradS (R l) x
    change (w l*l) • g = (96:ℝ) • (((t/l)^96:ℝ) • g)
    rw [show w l = 96*(timeKernel t l/l) from common_movingHeatTimeDensity_eq ht hl.1.le,
      timeKernel_eq_power ht.le hl₀ hl.1.le, mul_assoc, div_mul_cancel₀ _ hl₀.ne',mul_smul]
  have hP (z : Amb n) : ‖P z‖^2 ≤ ‖z‖^2 := projected_bivector_sq_le hn hx he z
  have hF : 0 ≤ F := by
    apply setIntegral_nonneg measurableSet_Ioc
    intro l hl
    have hl₀ := ht.trans_le (htL.trans hl.1.le)
    exact mul_nonneg (by rw [timeKernel_eq_power ht.le hl₀ (htL.trans hl.1.le)]; positivity)
      (Q.raw_pos hs hx ⟨hl₀,hl.2⟩).le
  have hR : 0 ≤ N := by
    apply setIntegral_nonneg measurableSet_Ioc
    intro l hl
    have hl₀ := ht.trans hl.1
    have hh : 0 ≤ R l x := (common_auxiliary_score Q hl₀ (hl.2.trans hLU) hx).2.1
    positivity
  have hX : ‖X‖^2 ≤ 48*v t x*F :=
    common_tail_gradient_budget Q hs ht htL hLU hx
  have hY : ‖Y‖^2 ≤ C₀*s*B :=
    common_early_tangential_budget Q hs
      ht hC hL htU hCut htSmall hSmall hx he hv
  have hZ : ‖Z‖^2 ≤ 10*v t x*N :=
    common_early_auxiliary_gradient_budget Q hs
      ht hC htL hL htU hCut htSmall hSmall hx hv
  have hX' : ‖P ((96:ℝ) • X)‖^2 ≤ 96^2*48*(C₀*s)*F := by
    apply (hP _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (96:ℝ)),mul_pow]
    exact (mul_le_mul_of_nonneg_left (hX.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num)) hF))
      (sq_nonneg _)).trans_eq (by ring)
  have hZ' : ‖P ((96:ℝ) • Z)‖^2 ≤ 96^2*10*(C₀*s)*N := by
    apply (hP _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (96:ℝ)),mul_pow]
    exact (mul_le_mul_of_nonneg_left (hZ.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num)) hR))
      (sq_nonneg _)).trans_eq (by ring)
  rw [hEq,hXeq,hZeq]
  exact (norm_add_add_sq_le _ _ _).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hX' hY) hZ') (by norm_num)).trans_eq (by ring))

end YauGap.Geometry
