module

public import Gap.Selection.PotentialGradientTensor
public import Gap.Recovery.PositiveTraceVector

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Recovery YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem potential_gradient_charge_exact (hn : 0 < n) (hPair : SmoothPair ρ A)
    {s : ℝ} (hs : 0 < s) {a b : Amb n → ℝ} (ha : ContDiff ℝ ∞ a)
    (hab : ∀ x, ‖x‖ = Real.sqrt n → Xop s ρ a x = b x) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) :
    let v := Real.sqrt s • a
    let p := gradS v x
    let Z := (Real.sqrt s)⁻¹ • correctedTensor ρ A s a b x
    hessS v x p - lapS v x • p = Z p + (ρ x*b x) • A x (gradS a x) := by
  let r := Real.sqrt s
  let v := r • a
  let p := gradS v x
  let Z := r⁻¹ • correctedTensor ρ A s a b x
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have hrr : r*r = s := by simpa only [pow_two] using Real.sq_sqrt hs.le
  have hR : r⁻¹*s = r := by rw [← hrr,← mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
  have he : lapS v x = r*lapS a x := by
    change LinearMap.trace ℝ (Amb n) (hessS v x).toLinearMap =
      r*LinearMap.trace ℝ (Amb n) (hessS a x).toLinearMap
    rw [show hessS v x = r • hessS a x from congrFun (hessS_smul r ha) x]
    rw [ContinuousLinearMap.toLinearMap_smul,map_smul,smul_eq_mul]
  have hC : -(lapS v x) = r⁻¹*(ρ x*b x) := by
    rw [he,potential_charge_of_chain hPair hab hx]
    calc
      _ = -(r*lapS a x) := rfl
      _ = -(r⁻¹*s)*lapS a x := by rw [hR]; ring
      _ = _ := by ring
  have hP : p = r • gradS a x := congrFun (gradS_smul r ha) x
  have hPT : proj x p = p := proj_eq_self_of_tangent (proj_tangent hn hx _)
  have hZ : Z = hessS v x + (r⁻¹*(ρ x*b x)) • (proj x-A x) := by
    unfold Z correctedTensor complement v
    rw [hessS_smul r ha, smul_add,smul_smul,hR,smul_smul]
    rfl
  have hAP : A x p = r • A x (gradS a x) := by rw [hP,map_smul]
  have hCoef : (r⁻¹*(ρ x*b x))*r = ρ x*b x := by
    rw [mul_comm (r⁻¹ * (ρ x*b x)) r, ← mul_assoc]
    simp [hr.ne']
  change hessS v x p - lapS v x • p = Z p + (ρ x*b x) • A x (gradS a x)
  rw [hZ]
  change hessS v x p - lapS v x • p =
    hessS v x p + (r⁻¹*(ρ x*b x)) • (proj x p-A x p) + (ρ x*b x) • A x (gradS a x)
  rw [hPT,hAP,smul_sub,smul_smul,hCoef,← hC,neg_smul]
  abel

theorem potential_stressDiv_add {T U : Amb n → End n} {Y : Amb n → Amb n} (x : Amb n) :
    stressDivTest (fun y => T y+U y) Y x = stressDivTest T Y x+stressDivTest U Y x := by
  unfold stressDivTest
  rw [ContinuousLinearMap.add_comp,ContinuousLinearMap.toLinearMap_add,map_add]

theorem potential_hs_apply_sq_le (T : End n) (u : Amb n) :
    ‖T u‖^2 ≤ hsSq T*‖u‖^2 := by
  calc
    _ ≤ (‖T‖*‖u‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm u) 2
    _ = ‖T‖^2*‖u‖^2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (round_opNorm_sq_le_hsSq T) (sq_nonneg _)

theorem potential_norm_sum_three_sq {V : Type*} [NormedAddCommGroup V] (u v w : V) :
    ‖u+v+w‖^2 ≤ 3*(‖u‖^2+‖v‖^2+‖w‖^2) := by
  have h₁ : ‖u+v+w‖ ≤ ‖u‖+‖v‖+‖w‖ :=
    (norm_add_le (u+v) w).trans (add_le_add_left (norm_add_le u v) _)
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  nlinarith only [h₂,sq_nonneg (‖u‖-‖v‖),sq_nonneg (‖u‖-‖w‖),sq_nonneg (‖v‖-‖w‖)]

theorem potential_compensated_stress (hn : 0 < n) (hPair : SmoothPair ρ A) {s : ℝ} (hs : 0 < s)
    {a b : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hab : ∀ x, ‖x‖ = Real.sqrt n → Xop s ρ a x = b x) :
    let v := Real.sqrt s • a
    let p := gradS v
    let U := potentialGradientTensor v
    let q (x : Amb n) := a x^2+b x^2
    let m (x : Amb n) := ‖p x‖^2+ρ x*q x
    let T (x : Amb n) := U x+(ρ x*q x) • A x
    let Z (x : Amb n) := (Real.sqrt s)⁻¹ • correctedTensor ρ A s a b x
    let H (x : Amb n) := Z x (p x) + (ρ x*(b x+2*a x)) • A x (gradS a x) +
      (2*ρ x*b x) • A x (gradS b x)
    let G (x : Amb n) := 3*(hsSq (Z x) + 5*ρ x*‖A x (gradS a x)‖^2 +
      4*ρ x*‖A x (gradS b x)‖^2)
    HasFirstVariationStress (weighted m) (fun x => (m x)⁻¹ • T x) (fun x => (m x)⁻¹ • H x)
      ((∫ x, m x ∂round n)+∫ x, G x ∂round n) := by
  let v := Real.sqrt s • a
  let p := gradS v
  let U := potentialGradientTensor v
  let q (x : Amb n) := a x^2+b x^2
  let m₀ (x : Amb n) := ρ x*q x
  let m (x : Amb n) := ‖p x‖^2+m₀ x
  let T₀ (x : Amb n) := m₀ x • A x
  let T (x : Amb n) := U x+T₀ x
  let Z (x : Amb n) := (Real.sqrt s)⁻¹ • correctedTensor ρ A s a b x
  let u (x : Amb n) := A x (gradS a x)
  let w (x : Amb n) := A x (gradS b x)
  let H₁ (x : Amb n) := Z x (p x)
  let H₂ (x : Amb n) := (ρ x*(b x+2*a x)) • u x
  let H₃ (x : Amb n) := (2*ρ x*b x) • w x
  let H (x : Amb n) := H₁ x+H₂ x+H₃ x
  let G (x : Amb n) := 3*(hsSq (Z x)+5*ρ x*‖u x‖^2+4*ρ x*‖w x‖^2)
  have hv : ContDiff ℝ ∞ v := ha.const_smul (Real.sqrt s)
  have hp := contDiff_gradS hv
  have hq : ContDiff ℝ ∞ q := (ha.pow 2).add (hb.pow 2)
  have hm₀ : ContDiff ℝ ∞ m₀ := hPair.1.mul hq
  have hm : Continuous m := (hp.continuous.norm.pow 2).add hm₀.continuous
  have hT₀ : ContDiff ℝ ∞ T₀ := hm₀.smul hPair.2.1
  have hT : Continuous T := (potentialGradientTensor_continuous hv).add hT₀.continuous
  have hZ : ContDiff ℝ ∞ Z := ((contDiff_covD (contDiff_gradS ha)).const_smul s |>.add
    ((hPair.1.mul hb).smul (contDiff_proj.sub hPair.2.1))).const_smul _
  have hu := hPair.2.1.clm_apply (contDiff_gradS ha)
  have hw := hPair.2.1.clm_apply (contDiff_gradS hb)
  have hH₂ : ContDiff ℝ ∞ H₂ := (hPair.1.mul (hb.add (contDiff_const.mul ha))).smul hu
  have hH₃ : ContDiff ℝ ∞ H₃ := ((contDiff_const.mul hPair.1).mul hb).smul hw
  have hH : ContDiff ℝ ∞ H := ((hZ.clm_apply hp).add hH₂).add hH₃
  have hC : Continuous (Geometry.tensorCoordinates : End n →ₗ[ℝ] TensorCoordinates n) :=
    LinearMap.continuous_of_finiteDimensional _
  have hG : Continuous G := (((hC.comp hZ.continuous).norm.pow 2).add
    ((hPair.1.continuous.const_mul 5).mul (hu.continuous.norm.pow 2)) |>.add
    ((hPair.1.continuous.const_mul 4).mul (hw.continuous.norm.pow 2))).const_mul 3
  have hNonneg₀ (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ m₀ x :=
    mul_nonneg (hPair.2.2.2 x hx).1.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hNonneg (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ m x :=
    add_nonneg (sq_nonneg _) (hNonneg₀ x hx)
  have hSource (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      H x = hessS v x (p x) - lapS v x • p x + ρ x • A x (gradS q x) := by
    rw [potential_gradient_charge_exact hn hPair hs ha hab hx]
    unfold q
    rw [show (fun x => a x^2+b x^2) = (fun x => a x^2)+(fun x => b x^2) from rfl,
      gradS_add_potential (ha.pow 2) (hb.pow 2),potential_grad_sq ha,potential_grad_sq hb,
      map_add, map_smul,map_smul,smul_add,smul_smul,smul_smul]
    change H₁ x+H₂ x+H₃ x =
      H₁ x+(ρ x*b x) • u x + ((ρ x*(2*a x)) • u x + (ρ x*(2*b x)) • w x)
    unfold H₂ H₃
    rw [mul_add,add_smul,show ρ x*(2*b x) = 2*ρ x*b x by ring]
    abel
  refine cone_firstVariation hn hm hG hT hH.continuous hNonneg
    (fun x hx => (potentialGradientTensor_cone hn hx).add
      (Smoothing.Cone.of_admissible (hPair.2.2.2 x hx).2.1 (hNonneg₀ x hx))) ?_ ?_ ?_ ?_
  · intro x hx hz
    change m x = 0 at hz
    have h0 := hNonneg₀ x hx
    have h1 : ‖p x‖^2+m₀ x = 0 := hz
    have hpZ : p x = 0 := by
      apply norm_eq_zero.mp
      nlinarith only [h1,h0,sq_nonneg ‖p x‖]
    have hmZ : m₀ x = 0 := by
      rw [hpZ,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at h1
      exact h1
    have hρ := (hPair.2.2.2 x hx).1.ne'
    have hfg := (mul_eq_zero.mp (show ρ x*(a x^2+b x^2)=0 from hmZ)).resolve_left hρ
    have haZ : a x = 0 := by nlinarith only [hfg,sq_nonneg (b x),sq_nonneg (a x)]
    have hbZ : b x = 0 := by nlinarith only [hfg,sq_nonneg (a x),sq_nonneg (b x)]
    change U x+T₀ x = 0 ∧ H₁ x+H₂ x+H₃ x = 0
    unfold U potentialGradientTensor T₀ H₁ H₂ H₃
    change ‖p x‖^2 • proj x - (innerSL ℝ (p x)).smulRight (p x) + m₀ x • A x = 0 ∧ _
    simp [hpZ,hmZ,haZ,hbZ]
    rw [zero_smul ℝ (proj x),zero_smul ℝ (A x),add_zero]
  · intro x hx
    change ⟪H x,x⟫_ℝ = 0
    rw [hSource x hx,inner_add_left,inner_sub_left,real_inner_smul_left,
      real_inner_smul_left,show ⟪p x,x⟫_ℝ = 0 from proj_tangent hn hx _,
      show ⟪hessS v x (p x),x⟫_ℝ = 0 from proj_tangent hn hx _]
    have hA := (hPair.2.2.2 x hx).2.1
    rw [hA.2.1,hA.1,inner_zero_right]
    ring
  · intro x hx
    change m x*‖(m x)⁻¹ • H x‖^2 ≤ G x
    have hρ := (hPair.2.2.2 x hx).1.le
    have hm₁ : ‖p x‖^2 ≤ m x := le_add_of_nonneg_right (hNonneg₀ x hx)
    have hm₂ : m₀ x ≤ m x := le_add_of_nonneg_left (sq_nonneg _)
    have h1 : ‖H₁ x‖^2 ≤ m x*hsSq (Z x) :=
      (potential_hs_apply_sq_le (Z x) (p x)).trans (by
        rw [mul_comm (m x)]
        exact mul_le_mul_of_nonneg_left hm₁ (sq_nonneg _))
    have h2 : ‖H₂ x‖^2 ≤ m x*(5*ρ x*‖u x‖^2) := by
      unfold H₂
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      have h₂a : (b x+2*a x)^2 ≤ 5*q x := by unfold q; nlinarith only [sq_nonneg (a x-2*b x)]
      have h₂b : (ρ x*(b x+2*a x))^2 ≤ m₀ x*(5*ρ x) := by
        rw [mul_pow]
        exact (mul_le_mul_of_nonneg_left h₂a (sq_nonneg _)).trans_eq (by unfold m₀; ring)
      exact (mul_le_mul_of_nonneg_right h₂b (sq_nonneg _)).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hm₂ (by positivity))
    have h3 : ‖H₃ x‖^2 ≤ m x*(4*ρ x*‖w x‖^2) := by
      unfold H₃
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_pow]
      have h₃a : b x^2 ≤ q x := le_add_of_nonneg_left (sq_nonneg _)
      have h₃b : (2*ρ x)^2*b x^2 ≤ m₀ x*(4*ρ x) :=
        (mul_le_mul_of_nonneg_left h₃a (sq_nonneg _)).trans_eq (by unfold m₀; ring)
      exact (mul_le_mul_of_nonneg_right h₃b (sq_nonneg _)).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hm₂ (by positivity))
    apply potential_norm_division (hNonneg x hx) (by unfold G hsSq; positivity)
    exact (potential_norm_sum_three_sq (H₁ x) (H₂ x) (H₃ x)).trans
      ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) (by norm_num)).trans_eq
        (by unfold G; ring))
  · intro Y hY hYT
    let y₁ := fun x => hessS v x (p x)-lapS v x • p x
    let y₂ := fun x => ρ x • A x (gradS q x)
    have hU := potential_gradient_weak_divergence hn hv hY hYT
    have hM := potential_weak_charge hn hPair hq hY hYT
    have hcont (S : Amb n → End n) (hS : Continuous S) :
        Continuous (stressDivTest S Y) := by
      unfold stressDivTest
      simp_rw [← Hodge.traceCLM_apply]
      exact (Hodge.traceCLM n).continuous.comp (hS.clm_comp (hY.continuous_fderiv (by simp)))
    have hL : (∫ x, stressDivTest T Y x ∂round n) =
        (∫ x, stressDivTest U Y x ∂round n)+(∫ x, stressDivTest T₀ Y x ∂round n) := by
      rw [← integral_add ((Smoothing.round_param n).integrable
        (hcont U (potentialGradientTensor_continuous hv)))
        ((Smoothing.round_param n).integrable (hcont T₀ hT₀.continuous))]
      exact integral_congr_ae (ae_of_all _ fun x => potential_stressDiv_add x)
    have hy₁ : Continuous y₁ := ((contDiff_covD hp).continuous.clm_apply hp.continuous).sub
      ((Geometry.contDiff_lapS hv).continuous.smul hp.continuous)
    have hy₂ : Continuous y₂ := hPair.1.continuous.smul
      (hPair.2.1.continuous.clm_apply (contDiff_gradS hq).continuous)
    have hR : (∫ x, ⟪H x,Y x⟫_ℝ ∂round n) =
      (∫ x, ⟪y₁ x,Y x⟫_ℝ ∂round n)+(∫ x, ⟪y₂ x,Y x⟫_ℝ ∂round n) := by
      have h1 : Integrable (fun x => ⟪y₁ x,Y x⟫_ℝ) (round n) :=
        (Smoothing.round_param n).integrable (hy₁.inner hY.continuous)
      have h2 : Integrable (fun x => ⟪y₂ x,Y x⟫_ℝ) (round n) :=
        (Smoothing.round_param n).integrable (hy₂.inner hY.continuous)
      rw [← integral_add h1 h2]
      apply integral_congr_ae
      filter_upwards [round_support n] with x hx
      change ⟪H x,Y x⟫_ℝ = _
      rw [hSource x hx,inner_add_left]
    change -(∫ x, stressDivTest T Y x ∂round n) = ∫ x, ⟪H x,Y x⟫_ℝ ∂round n
    rw [hL,hR,neg_add]
    exact congrArg₂ (·+·) hU hM

end YauGap.Selection
