module
public import Gap.Core.Rough.Physical
public import Gap.Core.Transfer.Vector
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
 {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
 (Q:CommonPhysicalSources hn p pair s ι)
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]
 [MeasurableSpace E][BorelSpace E]
 {κ:Type*}[Fintype κ]
def M20Component (b:OrthonormalBasis κ ℝ E)(Y:ℝ→Amb n→E)(j:κ)(t:ℝ)(x:Amb n):ℝ:=⟪b j,Y t x⟫_ℝ

theorem M20Component.measurable (b:OrthonormalBasis κ ℝ E){Y:ℝ→Amb n→E}
    (hY:Measurable (Function.uncurry Y))(j:κ):
    Measurable (Function.uncurry (M20Component b Y j)):=(innerSL ℝ (b j)).continuous.measurable.comp hY

theorem M20Component.central (b:OrthonormalBasis κ ℝ E){Y:ℝ→Amb n→E}
    (hBand:centralSource Q c C T Y)(j:κ):
    centralSource Q c C T (M20Component b Y j):=by
  filter_upwards [hBand] with t ht
  filter_upwards [ht] with x hx
  intro he
  unfold M20Component
  rw [hx he,inner_zero_right]

set_option maxHeartbeats 1800000 in
theorem M20Component.cost_sum (hs:0<s)(b:OrthonormalBasis κ ℝ E){Y:ℝ→Amb n→E}
    (hY:Measurable (Function.uncurry Y)):
    (∑j,sourceCost Q T (M20Component b Y j))=sourceCost Q T Y:=by
  let τ:=weighted ρ
  let μ:=logTime T
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  have hW:Measurable Q.weight:=by
    unfold CommonPhysicalSources.weight commonWeight
    exact Finset.measurable_sum _ fun zz hi=>((continuous_posPow 4).measurable.comp
      ((Lp.stronglyMeasurable (weightedH2Value p (Q.component zz).u)).measurable.sub measurable_const)).const_mul _
  let F(j:κ)(t:ℝ)(x:Amb n):ℝ≥0∞:=‖M20Component b Y j t x‖ₑ^2/ENNReal.ofReal (Q.weight x)
  have hF(j:κ):Measurable (Function.uncurry (F j)):=
    ((M20Component.measurable b hY j).enorm.pow_const 2).div (hW.ennreal_ofReal.comp measurable_snd)
  unfold sourceCost
  change (∑j,∫⁻t,∫⁻x,F j t x∂τ∂μ)=_
  have hM (j:κ) : Measurable (fun t=>∫⁻x,F j t x∂τ):=(hF j).lintegral_prod_right'
  rw [←lintegral_finsetSum _ (fun j _=>hM j)]
  apply lintegral_congr
  intro t
  rw [←lintegral_finsetSum _ (fun j _=>Measurable.of_uncurry_left (hF j))]
  apply lintegral_congr
  intro x
  unfold F M20Component
  simp_rw [div_eq_mul_inv]
  rw [←Finset.sum_mul]
  congr 1
  simp_rw [←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _)]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>sq_nonneg ‖⟪b j,Y t x⟫_ℝ‖)]
  congr 1
  simpa only [Real.norm_eq_abs,sq_abs] using b.sum_sq_norm_inner_right (Y t x)
end YauGap.Recovery
