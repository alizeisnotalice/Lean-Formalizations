module
public import Gap.Recovery.ActualPhaseP31WeakTwoStress
public import Gap.Core.Transfer.Angle

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit Mixed InnerProductSpace Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {n : ℕ} {ρ b w : Amb n→ℝ} {A U : Amb n→End n} {M : ℝ}

theorem weak_transfer_tensor_skew
    {F L : Amb n→ℝ} {Z Zo : Amb n→TensorCoordinates n}
    (hZ : MemLp Z 2 (round n)) (hZo : MemLp Zo 2 (round n))
    (hF : ∀ᵐ x ∂round n,|F x|≤M) (hL : ∀ᵐ x∂round n,|L x|≤M) :
    |∫ x,⟪Z x,F x • Zo x-L x • Z x⟫_ℝ∂round n|≤
       2*M*((∫ x,‖Zo x‖^2∂round n)+(∫ x,‖Z x‖^2∂round n)) := by
  apply two_costs (hZo.integrable_norm_pow (by norm_num)) (hZ.integrable_norm_pow (by norm_num))
  filter_upwards [hF,hL] with x hx hy
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  exact skew_le (sq_nonneg _) (sq_nonneg _) (by simpa only [add_comm] using abs_pair (Z x) (Zo x)) hx hy

theorem weak_transfer_gradient_skew
    {F L : Amb n→ℝ} {G H : Amb n→Amb n}
    (hG : MemLp G 2 (round n)) (hH : MemLp H 2 (round n))
    (hF : ∀ᵐ x ∂round n,|F x|≤M) (hL : ∀ᵐ x∂round n,|L x|≤M) :
    |∫ x,⟪G x,F x • H x-L x • G x⟫_ℝ∂round n|≤
       2*M*((∫ x,‖H x‖^2∂round n)+(∫ x,‖G x‖^2∂round n)) := by
  apply two_costs (hH.integrable_norm_pow (by norm_num)) (hG.integrable_norm_pow (by norm_num))
  filter_upwards [hF,hL] with x hx hy
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  exact skew_le (sq_nonneg _) (sq_nonneg _) (by simpa only [add_comm] using abs_pair (G x) (H x)) hx hy

theorem weak_transfer_normal_skew (hn : 0<n) (pair : SmoothPair ρ A)
    {F L : Amb n→ℝ}
    (hb : MemLp b 2 (round n)) (hw : MemLp w 2 (round n))
    (hF : ∀ᵐ x ∂round n,|F x|≤M) (hL : ∀ᵐ x∂round n,|L x|≤M) :
    |∫ x,ρ x^2*b x*(F x*w x-L x*b x)*(1-hsSq (complement A x))∂round n|≤
       2*M*((∫ x,(ρ x*w x)^2*(1-hsSq (complement A x))∂round n)+
         (∫ x,(ρ x*b x)^2*(1-hsSq (complement A x))∂round n)) := by
  let μ:=round n
  have hρ:=norm_ae_bounded_round (round_support n) pair.1.continuous.continuousOn
  have hD : Continuous (fun x=>1-hsSq (complement A x)) :=
    continuous_const.sub (((tensorCoordinatesCLM n).continuous.comp (continuous_proj.sub pair.2.1.continuous)).norm.pow 2)
  have hDB:=norm_ae_bounded_round (round_support n) hD.continuousOn
  have hI {v : Amb n→ℝ} (hv : MemLp v 2 μ) :
      Integrable (fun x=>(ρ x*v x)^2*(1-hsSq (complement A x))) μ := by
    have h := memLp_round_bdd_smul pair.1.continuous.aestronglyMeasurable hv hρ.choose_spec
    apply ((h.integrable_norm_pow (p:=2) (by norm_num)).mul_bdd hD.aestronglyMeasurable hDB.choose_spec).congr
    exact Eventually.of_forall fun x=>by simp only [Real.norm_eq_abs,sq_abs,smul_eq_mul]
  apply two_costs (hI hw) (hI hb)
  filter_upwards [round_support n,hF,hL] with x hx hF hL
  exact scalar_skew (sub_nonneg.mpr (complement_hsSq_le_one hn hx (pair.2.2.2 x hx).2.1)) hF hL

/-- The exact M22 angular term with the original δ-resolvent scaling. -/
theorem weak_transfer_angle_absorb (pair : SmoothPair ρ A)
    (hU : IsRoundSymmetricTensor U) {p F G W : Amb n→ℝ} (hp : ContDiff ℝ ∞ p)
    {δ : ℝ} (hδ : 0<δ) (hM : 0≤M)
    (hF : MemLp F 2 (round n)) (hG : MemLp G 2 (round n)) (hb : MemLp b 2 (round n))
    (hW : MemLp W 2 (round n)) (heq : ∀ᵐ x∂round n,δ*b x=G x-F x)
    (hGW : ∀ᵐ x∂round n,(G x)^2≤M*W x)
    (hAng : ∀ᵐ x∂round n,0≤angle A U p x) :
    δ*(∫ x,F x*ρ x*b x*angle A U p x∂round n)+
      (1/2)*(∫ x,F x^2*ρ x*angle A U p x∂round n)≤
      M/2*(∫ x,W x*ρ x*angle A U p x∂round n) := by
  let μ:=round n
  let θ x:=ρ x*angle A U p x
  have hθ : Continuous θ := pair.1.continuous.mul (angle_cont pair hU hp)
  have hθB:=norm_ae_bounded_round (round_support n) hθ.continuousOn
  have hA : Integrable (fun x=>F x*ρ x*b x*angle A U p x) μ :=
    ((hF.integrable_mul hb).mul_bdd hθ.aestronglyMeasurable hθB.choose_spec).congr
      (Eventually.of_forall fun x=>by change F x*b x*θ x=F x*ρ x*b x*angle A U p x;unfold θ;ring)
  have hB : Integrable (fun x=>F x^2*ρ x*angle A U p x) μ :=
    ((hF.integrable_norm_pow (p:=2) (by norm_num)).mul_bdd hθ.aestronglyMeasurable hθB.choose_spec).congr
      (Eventually.of_forall fun x=>by simp only [θ,Real.norm_eq_abs,sq_abs];ring)
  have hC : Integrable (fun x=>W x*ρ x*angle A U p x) μ :=
    ((hW.integrable (by norm_num)).mul_bdd hθ.aestronglyMeasurable hθB.choose_spec).congr
      (Eventually.of_forall fun x=>by unfold θ;ring)
  rw [←integral_const_mul,←integral_const_mul,←integral_const_mul,←integral_add (hA.const_mul δ) (hB.const_mul (1/2))]
  apply integral_mono_ae ((hA.const_mul δ).add (hB.const_mul (1/2))) (hC.const_mul (M/2))
  filter_upwards [heq,hGW,hAng,round_support n] with x hx hy hz hr
  have hθ₀ : 0≤θ x:=mul_nonneg (pair.2.2.2 x hr).1.le hz
  change δ*(F x*ρ x*b x*angle A U p x)+(1/2)*(F x^2*ρ x*angle A U p x)≤
    M/2*(W x*ρ x*angle A U p x)
  have ht : 2*δ*(F x*b x)+F x^2≤M*W x := by
    nlinarith only [congrArg (fun t:ℝ=>2*F x*t) hx,hy,sq_nonneg (G x-F x)]
  have h := mul_le_mul_of_nonneg_right ht hθ₀
  unfold θ at h
  nlinarith only [h]

end YauGap.Recovery
