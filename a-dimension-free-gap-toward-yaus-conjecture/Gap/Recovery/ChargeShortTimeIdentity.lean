module

public import Gap.Recovery.ChargePrimitiveProfile
public import Gap.Recovery.FixedBivectorHeat
public import Gap.Moving.MovingBivector

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint Selection Moving InnerProductSpace TensorProduct
open scoped ContDiff Topology InnerProductSpace TensorProduct

variable {n : ℕ}

/-- The pointwise semigroup addition formula for genuine smooth
representatives of the scalar heat primitive. -/
theorem round_heat_primitive_addition_of_representatives (hn : 0 < n)
    {F : Amb n → ℝ} (hF : ContDiff ℝ ∞ F)
    (J : ℝ → Amb n → ℝ) (hJ : ∀ w, ContDiff ℝ ∞ (J w))
    (hRep : ∀ w > 0, ∀ x, ‖x‖ = Real.sqrt n → J w x = Endpoint.roundHeatPrimitive n w F x)
    {t q : ℝ} (ht : 0 < t) (hq : 0 < q) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    J (t+q) x = J q x + heatApply (kernel n) q (J t) x := by
  let c := ∫ y,F y ∂round n
  have hM : (∫ y,F y-c ∂round n) = 0 := by
    rw [integral_sub ((isotropic_round_stress hn).integrable hF.continuous) (integrable_const c)]
    simp [c,measureReal_def]
  obtain ⟨v,hv,hEq⟩ := smooth_poisson hn (hF.sub (contDiff_const (c := c))) hM
  have hLap (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : lapS v y = c-F y := by
    have he := hEq y hy
    change -lapS v y = F y-c at he
    linarith only [he]
  let P := heatApply (kernel n)
  have hForm {w : ℝ} (hw : 0 < w) {y : Amb n} (hy : ‖y‖ = Real.sqrt n) :
      J w y = v y-P w v y+w*c := by
    rw [hRep w hw y hy,round_heat_primitive_charge hn hw hv hF.continuous hLap hy,
      scalarRotationHeat_eq_heatApply hn hw hv.continuous hy]
  let j := (v-P t v) + (fun _ => t*c)
  have hP : ContDiff ℝ ∞ (P t v) := (heat_solves hn hv).2.1 t ht
  have hj : Continuous j := (hv.continuous.sub hP.continuous).add continuous_const
  have hPj : P q (J t) x = P q j x := by
    apply heat_apply_congr hn hq.le (hJ t).continuous hj _ hx
    intro y hy
    exact hForm ht hy
  rw [hForm (add_pos ht hq) hx,hForm hq hx]
  change _ = (v x-P q v x+q*c) + P q (J t) x
  rw [hPj]
  change _ = (v x-P q v x+q*c) + heatApply (kernel n) q ((v-P t v)+(fun _ => t*c)) x
  rw [heat_apply_add hn hq.le (hv.continuous.sub hP.continuous) continuous_const,
    round_heat_apply_const hn hq.le hx]
  have hSub : P q (v-P t v) x = P q v x-P q (P t v) x :=
    heatApply_sub hn (actual_heat_kernel hn) hv.continuous hP.continuous hq x
  change _ = v x-P q v x+q*c+(P q (v-P t v) x+t*c)
  have hC : P (q+t) v x = P q (P t v) x :=
    round_heatKernel_semigroup_smooth hn (actual_heat_kernel hn) (joint_laplacian hn) hv ht hq hx
  rw [hSub,← hC,add_comm q t]
  ring

/-- Exact short-time replacement formula of (M:35) in the fixed ambient
bivector coordinates, including the signed last-annulus term. -/
theorem actual_short_time_bivector_identity (hn : 0 < n)
    {F f : Amb n → ℝ} (hF : ContDiff ℝ ∞ F)
    (J : ℝ → Amb n → ℝ) (hJ : ∀ w, ContDiff ℝ ∞ (J w))
    (hRep : ∀ w > 0, ∀ x, ‖x‖ = Real.sqrt n → J w x = Endpoint.roundHeatPrimitive n w F x)
    (hDiff : ∀ a b : ℝ, 0 < a → a ≤ b → ∀ x, ‖x‖ = Real.sqrt n →
      gradS (J b) x-gradS (J a) x = gradS (fun y => ∫ w in a..b, heatApply (kernel n) w F y) x)
    {t q s : ℝ} (ht : 0 < t) (hq : 0 < q) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let z := fun y => (Real.sqrt t/s) • sphereBivector n y (gradS (J t) y)
    let y₀ := Real.sqrt t • sphereBivector n x (gradS f x) - z x
    let a := (Real.sqrt t/s) • sphereBivector n x
      (gradS (fun y => ∫ w in t..(t+q), heatApply (kernel n) w F y) x)
    Real.sqrt t • sphereBivector n x (gradS f x) -
      (Real.sqrt t/s) • sphereBivector n x (gradS (J q) x) =
        y₀ + fixedBivectorHeat n q z x - a := by
  let P := heatApply (kernel n) q
  let α := Real.sqrt t/s
  let B := sphereBivectorCLM n x
  let R := fun y => ∫ w in t..(t+q), heatApply (kernel n) w F y
  have hP : ContDiff ℝ ∞ (P (J t)) := (heat_solves hn (hJ t)).2.1 q hq
  have hGrad₁ : gradS (J (t+q)) x = gradS (J q) x + gradS (P (J t)) x := by
    rw [gradS_eqOn_round hn (hJ _) ((hJ q).add hP)
      (fun _ hy => round_heat_primitive_addition_of_representatives hn hF J hJ hRep ht hq hy) hx]
    change gradS (J q + P (J t)) x = _
    rw [gradS_add (hJ q) hP, Pi.add_apply]
  have hGrad₂ := hDiff t (t+q) ht (le_add_of_nonneg_right hq.le) x hx
  have hGrad₃ : gradS (J q) x = gradS (J t) x - gradS (P (J t)) x + gradS R x := by
    change gradS (J (t+q)) x - gradS (J t) x = gradS R x at hGrad₂
    rw [hGrad₁] at hGrad₂
    rw [← hGrad₂]
    abel
  have hBiv := round_heat_fixedBivector_gradient hn (hJ t) hq x
  change B (gradS (P (J t)) x) = _ at hBiv
  have hComm : (α • (fixedBivectorHeat n q (fun y => sphereBivector n y (gradS (J t) y)) x)) =
      fixedBivectorHeat n q (fun y => α • sphereBivector n y (gradS (J t) y)) x := by
    unfold fixedBivectorHeat
    simp_rw [smul_comm (kernel n q x _) α]
    rw [integral_smul]
  dsimp only
  change Real.sqrt t • B (gradS f x) - α • B (gradS (J q) x) =
    (Real.sqrt t • B (gradS f x) - α • B (gradS (J t) x)) +
      fixedBivectorHeat n q (fun y => α • sphereBivector n y (gradS (J t) y)) x - α • B (gradS R x)
  rw [hGrad₃,map_add,map_sub,smul_add,smul_sub,hBiv,hComm]
  abel

end YauGap.Recovery
