module
public import Gap.Recovery.Section10.PhaseTransportWeakPrimitive
public import Gap.Geometry.WeakVolumeKilling
public import Gap.Recovery.AnnulusTimeActual
public import Gap.Recovery.AnnulusWeakDual

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Heat Endpoint InnerProductSpace Moving TensorProduct
open scoped ContDiff Topology InnerProductSpace ENNReal TensorProduct
variable {n:ℕ}

theorem phase_weighted_integral_smul {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {ρ:Amb n→ℝ}{A:Amb n→End n}(pair:SmoothPair ρ A)(F:Amb n→E):
    (∫x,F x∂weighted ρ)=∫x,ρ x•F x∂round n:=by
  have hm:Measurable (fun x=>ENNReal.ofReal (ρ x)):=ENNReal.measurable_ofReal.comp pair.1.continuous.measurable
  rw [weighted,integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  rw [ENNReal.toReal_ofReal (pair.2.2.2 x hx).1.le]

theorem phase_weak_killing_heat_split (hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}
    (pair:SmoothPair ρ A)(p:RoundDensityBounds ρ)
    {g:Amb n→ℝ}{dg:Amb n→Amb n}(hg:VolumeHOne g dg){l:ℝ}(hl:0<l)(x:Amb n):
    sphereBivector n x (gradS (heatApply (kernel n) l (fun y=>ρ y*g y)) x)=
      fixedSpaceHeat n l (killingCurrent (weakChargeCurrent ρ A dg)) x+
        normalScoreVector n (weighted ρ) A g l x:=by
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  have hi:Integrable g τ:=((hg.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure p.weighted_le).integrable (by norm_num)
  have hd:Integrable dg τ:=((hg.2.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure p.weighted_le).integrable (by norm_num)
  have he:stressHeatApply τ g l=heatApply (kernel n) l (fun y=>ρ y*g y):=funext
    (stressHeatApply_eq_round_heatApply_weight hn pair g hl)
  rw [←he,stressHeatApply_weak_bivector hn pair hi hd hl x
    (fun a b _ hk=>weak_volume_Killing_IBP pair hg a b hk)]
  congr 1
  rw [phase_weighted_integral_smul pair]
  unfold fixedSpaceHeat killingCurrent weakChargeCurrent
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change ρ y • (kernel n l x y • sphereBivector n y (A y (dg y)))=
      kernel n l x y • sphereBivector n y (ρ y • A y (dg y))
  change _=kernel n l x y • (sphereBivectorCLM n y) (ρ y • A y (dg y))
  rw [map_smul,smul_comm]
  rfl
end YauGap.Recovery
