module
public import Gap.Recovery.ActualPhaseP31WeakTransferCosts

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit Mixed InnerProductSpace Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n : ℕ} {ρ b w : Amb n→ℝ} {A U : Amb n→End n} {M : ℝ}

/-- The exact M22 angular term with the original δ-resolvent scaling. -/
theorem weak_transfer_rough_angle_absorb (pair : SmoothPair ρ A)
    {p F G W : Amb n→ℝ}
    (hθ : AEStronglyMeasurable (fun x=>ρ x*angle A U p x) (round n))
    {Bθ : ℝ} (hθB : ∀ᵐ x∂round n,‖ρ x*angle A U p x‖≤Bθ)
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
  have hA : Integrable (fun x=>F x*ρ x*b x*angle A U p x) μ :=
    ((hF.integrable_mul hb).mul_bdd hθ hθB).congr
      (Eventually.of_forall fun x=>by change F x*b x*θ x=F x*ρ x*b x*angle A U p x;unfold θ;ring)
  have hB : Integrable (fun x=>F x^2*ρ x*angle A U p x) μ :=
    ((hF.integrable_norm_pow (p:=2) (by norm_num)).mul_bdd hθ hθB).congr
      (Eventually.of_forall fun x=>by simp only [θ,Real.norm_eq_abs,sq_abs];ring)
  have hC : Integrable (fun x=>W x*ρ x*angle A U p x) μ :=
    ((hW.integrable (by norm_num)).mul_bdd hθ hθB).congr
      (Eventually.of_forall fun x=>by change W x*(ρ x*angle A U p x)=W x*ρ x*angle A U p x;ring)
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
