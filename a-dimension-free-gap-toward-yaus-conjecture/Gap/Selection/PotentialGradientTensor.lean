module

public import Gap.Selection.PotentialSquareVariation

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Recovery

variable {n : ℕ}

def potentialGradientTensor (v : Amb n → ℝ) (x : Amb n) : End n :=
  ‖gradS v x‖^2 • proj x - (innerSL ℝ (gradS v x)).smulRight (gradS v x)

theorem potentialGradientTensor_continuous {v : Amb n → ℝ} (hv : ContDiff ℝ ∞ v) :
    Continuous (potentialGradientTensor v) := by
  let p := gradS v
  have hp := (contDiff_gradS hv).continuous
  let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Amb n) (Amb n)
  have h := (L.continuous.comp ((innerSL ℝ).continuous.comp hp)).clm_apply hp
  exact (hp.norm.pow 2 |>.smul continuous_proj).sub h

private theorem rank_one_self_symm (p u v : Amb n) :
    ⟪(innerSL ℝ p).smulRight p u,v⟫_ℝ = ⟪u,(innerSL ℝ p).smulRight p v⟫_ℝ := by
  change ⟪⟪p,u⟫_ℝ • p,v⟫_ℝ = ⟪u,⟪p,v⟫_ℝ • p⟫_ℝ
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm u p]
  ring

theorem potentialGradientTensor_cone (hn : 0 < n) {v : Amb n → ℝ}
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    Smoothing.Cone x (‖gradS v x‖^2) (potentialGradientTensor v x) := by
  let p := gradS v x
  let P := proj x
  let U := (innerSL ℝ p).smulRight p
  have hP : ⟪p,x⟫_ℝ = 0 := proj_tangent hn hx _
  have hp : P p = p := proj_eq_self_of_tangent hP
  have hU (u : Amb n) : ⟪U u,u⟫_ℝ = ⟪p,u⟫_ℝ^2 := by
    change ⟪⟪p,u⟫_ℝ • p,u⟫_ℝ = _
    rw [real_inner_smul_left,pow_two]
  have hEq (u : Amb n) : ⟪potentialGradientTensor v x u,u⟫_ℝ =
      ‖p‖^2*‖P u‖^2 - ⟪p,u⟫_ℝ^2 := by
    change ⟪‖p‖^2 • P u-U u,u⟫_ℝ = _
    rw [inner_sub_left,real_inner_smul_left,hU,inner_proj_norm hn hx]
  refine ⟨?_,?_,?_,?_,?_⟩
  · change ‖p‖^2 • proj x x - ⟪p,x⟫_ℝ • p = 0
    rw [proj_position_zero hn hx,hP,smul_zero,zero_smul,sub_zero]
  · intro u w
    change ⟪‖p‖^2 • P u-U u,w⟫_ℝ = ⟪u,‖p‖^2 • P w-U w⟫_ℝ
    rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      proj_inner_swap,rank_one_self_symm]
  · intro u
    rw [hEq]
    have hI : ⟪p,u⟫_ℝ = ⟪p,P u⟫_ℝ := by
      change _ = ⟪p,proj x u⟫_ℝ
      rw [← proj_inner_swap,show proj x p = p from hp]
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p (P u)) 2
    rw [sq_abs, mul_pow, ← hI] at h
    linarith only [h]
  · intro u
    rw [hEq]
    have hProj := sq_nonneg ‖u-P u‖
    have he : ⟪u,P u⟫_ℝ = ‖P u‖^2 := (real_inner_comm _ _).trans (inner_proj_norm hn hx u)
    rw [norm_sub_sq_real, he] at hProj
    have h : ‖P u‖^2 ≤ ‖u‖^2 := by linarith only [hProj]
    exact (sub_le_self _ (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  · change LinearMap.trace ℝ (Amb n) (‖p‖^2 • P - U).toLinearMap = ‖p‖^2*n
    rw [ContinuousLinearMap.toLinearMap_sub,ContinuousLinearMap.toLinearMap_smul,map_sub,
      map_smul,smul_eq_mul,show LinearMap.trace ℝ (Amb n) P.toLinearMap = (n:ℝ)+1
        from trace_proj hn hx,show LinearMap.trace ℝ (Amb n) U.toLinearMap = ⟪p,p⟫_ℝ
        from trace_round_rankOne p p,real_inner_self_eq_norm_sq]
    ring

theorem potential_inner_gradient_rule (hn : 0 < n) {P Y : Amb n → Amb n}
    (hP : ContDiff ℝ ∞ P) (hY : ContDiff ℝ ∞ Y) {x : Amb n}
    (_hx : ‖x‖ = Real.sqrt n) (hPT : ⟪P x,x⟫_ℝ = 0) (hYT : ⟪Y x,x⟫_ℝ = 0) :
    ∀ z : Amb n,
      ⟪gradS (fun y => ⟪P y,Y y⟫_ℝ) x,z⟫_ℝ =
        ⟪P x,covD Y x z⟫_ℝ+⟪covD P x z,Y x⟫_ℝ := by
  intro z
  rw [gradS,proj_inner_swap,inner_gradient_left,fderiv_inner_apply ℝ
    (hP.differentiable (by simp) x) (hY.differentiable (by simp) x)]
  unfold covD
  change _ = ⟪P x,proj x (fderiv ℝ Y x (proj x z))⟫_ℝ +
    ⟪proj x (fderiv ℝ P x (proj x z)),Y x⟫_ℝ
  rw [← proj_inner_swap x (P x),proj_inner_swap x _ (Y x),proj_eq_self_of_tangent hPT,
    proj_eq_self_of_tangent hYT]

theorem potential_grad_gradient_sq (hn : 0 < n) {v : Amb n → ℝ} (hv : ContDiff ℝ ∞ v)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    gradS (fun y => ‖gradS v y‖^2) x = (2:ℝ) • hessS v x (gradS v x) := by
  let p := gradS v
  have hp := contDiff_gradS hv
  have hPT : ⟪p x,x⟫_ℝ = 0 := proj_tangent hn hx _
  have ho : (fun y => ‖p y‖^2) = fun y => ⟪p y,p y⟫_ℝ :=
    funext fun x => (real_inner_self_eq_norm_sq _).symm
  rw [ho]
  apply ext_inner_right ℝ
  intro z
  rw [potential_inner_gradient_rule hn hp hp hx hPT hPT,real_inner_smul_left]
  change ⟪p x,hessS v x z⟫_ℝ+⟪hessS v x z,p x⟫_ℝ =
    2*⟪hessS v x (p x),z⟫_ℝ
  have h : ⟪hessS v x z,p x⟫_ℝ = ⟪hessS v x (p x),z⟫_ℝ :=
    (hessS_symmetric hn hx hv z (p x)).trans (real_inner_comm _ _)
  simp only [← hessS_symmetric hn hx hv (p x) z,h]
  ring

theorem potential_gradient_weak_divergence (hn : 0 < n) {v : Amb n → ℝ}
    (hv : ContDiff ℝ ∞ v) {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hYT : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) :
    -(∫ x, stressDivTest (potentialGradientTensor v) Y x ∂round n) =
      ∫ x, ⟪hessS v x (gradS v x) - lapS v x • gradS v x,Y x⟫_ℝ ∂round n := by
  let p := gradS v
  let q := fun x => ‖p x‖^2
  let u := fun x => ⟪p x,Y x⟫_ℝ
  let H := fun x => hessS v x (p x)
  let l := lapS v
  let J := fun x => ⟪p x,covD Y x (p x)⟫_ℝ
  have hp := contDiff_gradS hv
  have hq : ContDiff ℝ ∞ q := by
    have he : q = fun x => ⟪p x,p x⟫_ℝ := funext fun x => (real_inner_self_eq_norm_sq _).symm
    rw [he]
    exact hp.inner ℝ hp
  have hu : ContDiff ℝ ∞ u := hp.inner ℝ hY
  have hJ : Continuous J := hp.continuous.inner ((contDiff_covD hY).continuous.clm_apply hp.continuous)
  have hH : Continuous H := (contDiff_covD hp).continuous.clm_apply hp.continuous
  have hL : Continuous l := (contDiff_lapS hv).continuous
  have h1 : Integrable (fun x => q x*divS Y x) (round n) :=
    (Smoothing.round_param n).integrable (hq.continuous.mul (contDiff_divS hY).continuous)
  have h2 : Integrable J (round n) := (Smoothing.round_param n).integrable hJ
  have h3 : Integrable (fun x => ⟪H x,Y x⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable (hH.inner hY.continuous)
  have h4 : Integrable (fun x => l x * u x) (round n) :=
    (Smoothing.round_param n).integrable (hL.mul hu.continuous)
  have ht (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ⟪p x,x⟫_ℝ = 0 := proj_tangent hn hx _
  have hTrace : stressDivTest (potentialGradientTensor v) Y =ᵐ[round n]
      fun x => q x * divS Y x - J x := by
    filter_upwards [round_support n] with x hx
    let U := (innerSL ℝ (p x)).smulRight (p x)
    have hQ : LinearMap.trace ℝ (Amb n) ((proj x).comp (fderiv ℝ Y x)).toLinearMap =
        divS Y x := by
      let P := proj x
      let D := fderiv ℝ Y x
      have hh : P.comp P = P := ContinuousLinearMap.ext (proj_idempotent hn hx)
      symm
      calc
        divS Y x = LinearMap.trace ℝ (Amb n) ((P.comp D).comp P).toLinearMap := rfl
        _ = LinearMap.trace ℝ (Amb n) (P.comp (P.comp D)).toLinearMap :=
          LinearMap.trace_comp_comm' _ _
        _ = LinearMap.trace ℝ (Amb n) ((P.comp P).comp D).toLinearMap := rfl
        _ = _ := by rw [hh]
    have hP : LinearMap.trace ℝ (Amb n) (U.comp (fderiv ℝ Y x)).toLinearMap = J x := by
      have he : U.comp (fderiv ℝ Y x) =
          ((innerSL ℝ (p x)).comp (fderiv ℝ Y x)).smulRight (p x) :=
        ContinuousLinearMap.ext fun _ => rfl
      rw [he]
      change LinearMap.trace ℝ (Amb n)
        (((innerSL ℝ (p x)).comp (fderiv ℝ Y x)).toLinearMap.smulRight (p x)) = J x
      rw [LinearMap.trace_smulRight]
      change ⟪p x, fderiv ℝ Y x (p x)⟫_ℝ = ⟪p x,proj x (fderiv ℝ Y x (proj x (p x)))⟫_ℝ
      rw [← proj_inner_swap x (p x),proj_eq_self_of_tangent (ht x hx)]
    change LinearMap.trace ℝ (Amb n) (((q x • proj x)-U).comp (fderiv ℝ Y x)).toLinearMap = _
    rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.toLinearMap_sub,map_sub,
      ContinuousLinearMap.smul_comp,ContinuousLinearMap.toLinearMap_smul,map_smul,
      hQ,hP,smul_eq_mul]
  have hQGreen := round_grad_div_green hn hq hY hYT
  have hQEq : (fun x => ⟪gradS q x,Y x⟫_ℝ) =ᵐ[round n] fun x => 2*⟪H x,Y x⟫_ℝ :=
    (round_support n).mono fun x hx => by
      change ⟪gradS q x,Y x⟫_ℝ = 2*⟪H x,Y x⟫_ℝ
      rw [potential_grad_gradient_sq hn hv hx,real_inner_smul_left]
  rw [integral_congr_ae hQEq,integral_const_mul] at hQGreen
  have hGreen := round_green hn hv hu
  have hUEq : (fun x => ⟪gradS v x,gradS u x⟫_ℝ) =ᵐ[round n] fun x => J x+⟪H x,Y x⟫_ℝ :=
    (round_support n).mono fun x hx => by
      change ⟪p x,gradS u x⟫_ℝ = _
      rw [real_inner_comm, potential_inner_gradient_rule hn hp hY hx (ht x hx) (hYT x hx)]
      rfl
  have hLzero : (∫ x, u x*lapS v x ∂round n) = ∫ x, l x*u x ∂round n :=
    integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  rw [integral_congr_ae hUEq,integral_add h2 h3,hLzero] at hGreen
  have hR : (∫ x, ⟪H x - l x • p x,Y x⟫_ℝ ∂round n) =
      (∫ x, ⟪H x,Y x⟫_ℝ ∂round n) - ∫ x,l x*u x ∂round n := by
    rw [← integral_sub h3 h4]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ⟪H x - l x • p x,Y x⟫_ℝ = ⟪H x,Y x⟫_ℝ-l x*u x
      rw [inner_sub_left,real_inner_smul_left]
  rw [integral_congr_ae hTrace,integral_sub h1 h2,hR]
  linarith only [hQGreen,hGreen]

end YauGap.Selection
