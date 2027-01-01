module
public import Gap.Recovery.ActualPhaseP31CommonJet
public import Gap.Core.Transfer.ChargePair
public import Gap.Recovery.ActualPhaseP31BorelProjection

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transfer Comparison
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

theorem actual_heatAngle_congr (hn:0<n)(l:ℝ)
    {w g : Amb n→ℝ}(he:w=ᵐ[round n]g) :
    heatAngle hn l ρ A w=ᵐ[round n] heatAngle hn l ρ A g := by
  filter_upwards [rotation_ae hn l.toNNReal he] with x hx
  have hp:scalarRotationHeat hn l.toNNReal (ρ*w) x=scalarRotationHeat hn l.toNNReal (ρ*g) x := by
    unfold scalarRotationHeat
    apply integral_congr_ae
    filter_upwards [hx] with u hu
    change ρ ((u:End n) x)*w ((u:End n) x)=ρ ((u:End n) x)*g ((u:End n) x)
    rw [hu]
  have hU:tensorRotationHeat hn l.toNNReal (roundChargeTensor ρ A w) x=
      tensorRotationHeat hn l.toNNReal (roundChargeTensor ρ A g) x := by
    unfold tensorRotationHeat
    apply integral_congr_ae
    filter_upwards [hx] with u hu
    unfold rotateTensor roundChargeTensor
    rw [hu]
  unfold heatAngle angle
  rw [hp,hU]

variable {s c C T : ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {X:CommonPhysicalSources hn p pair s ι}

theorem actual_common_P31_angle_cost_at (B:Transport.Range X c C T)
    {f:ℝ→ℝ}(hf:Measurable f)(hF:∀x,|f x|≤1)
    (W:ActualP31CommonJet B f)(W₀:Amb n→ℝ)(hW₀:Charge W₀)
    (hW:W₀=ᵐ[weighted ρ]X.weight)
    {t h:ℝ}(ht:t∈Ioc 0 T)(hh:0<h) :
    let U:=tensorRotationHeat hn (h*t).toNNReal (normalChargeTensor ρ A (W.val t))
    let q:=scalarRotationHeat hn (h*t).toNNReal (ρ*(W.val t))
    (∫x,X.weight x*ρ x*angle A U q x∂round n)=
      RoundNormal.angularI n hn ρ A (h*t)
        (W₀ ∘ radial n) ((W₀*(commonScaleFactor X (f^2) t)) ∘ radial n) := by
  intro U q
  let g:=W₀*(commonScaleFactor X (f^2) t)
  have hg:Measurable g:=by
    unfold g commonScaleFactor
    apply hW₀.meas.mul
    change Measurable (fun x => f (X.scale t x/s)^2)
    exact (hf.comp (((X.scale_joint_measurable B.hs.le).comp
        (measurable_const.prodMk measurable_id : Measurable (fun x:Amb n=>(t,x)))).div_const s)).pow_const 2
  obtain ⟨M,hM⟩:=hW₀.bdd
  have hgb:Bounded M g:=by
    intro x hx
    unfold g
    change |W₀ x*(f (X.scale t x/s))^2|≤M
    rw [abs_mul,abs_of_nonneg (a:= (f (X.scale t x/s))^2) (sq_nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hF (X.scale t x/s)) 2)).trans (hM x hx)
  have he:W.val t=ᵐ[weighted ρ]g:=by
    filter_upwards [W.val_eq t ht,hW] with x hx hy
    rw [hx]
    change X.weight x*(f (X.scale t x/s))^2=W₀ x*(f (X.scale t x/s))^2
    rw [hy]
  have hAt:=heatAngle_pair hn pair (mul_pos hh ht.1) hW₀.meas hM hg hgb
  rw [←hAt,weighted_integral_eq_mul pair]
  apply integral_congr_ae
  filter_upwards [(Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le hW,
    actual_heatAngle_congr hn (h*t) (ρ:=ρ) (A:=A)
      ((Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le he)] with x hx hy
  change X.weight x*ρ x*heatAngle hn (h*t) ρ A (W.val t) x=ρ x*(W₀ x*heatAngle hn (h*t) ρ A g x)
  rw [hy,hx]
  ring

end YauGap.Recovery
