module
public import R532.LargeDiagonalNearPair
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function Finset
open scoped Classical ENNReal NNReal Topology ContDiff BigOperators InnerProductSpace ComplexConjugate SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

theorem largeDiagonalBumpedL2_sum_ae {ι:Type*}(I:Finset ι)(L l:ℝ)(k:ℤ)(a:ι→ℝ)
    (u:ι→Lp ℂ 2 (volume:Measure ℝ)):
    ((∑i∈I,a i•largeDiagonalBumpedL2 L l k (u i):Lp ℂ 2 (volume:Measure ℝ)):ℝ→ℂ)
      =ᵐ[volume]fun y=>((largeDiagonalBump L l k y:ℝ):ℂ)*(∑i∈I,a i•u i:Lp ℂ 2 (volume:Measure ℝ)) y:=by
  have h1:=Lp.coeFn_finsetSum I (fun i=>a i•largeDiagonalBumpedL2 L l k (u i))
  have h2:=Lp.coeFn_finsetSum I (fun i=>a i•u i)
  have h3:(∀ᵐy∂(volume:Measure ℝ),∀i∈I,largeDiagonalBumpedL2 L l k (u i) y=((largeDiagonalBump L l k y:ℝ):ℂ)*u i y):=
    (ae_ball_iff I.countable_toSet).mpr (fun i _=>largeDiagonalBumpedL2_ae L l k (u i))
  have h4:(∀ᵐy∂(volume:Measure ℝ),∀i∈I, ((a i)•largeDiagonalBumpedL2 L l k (u i):Lp ℂ 2 (volume:Measure ℝ)) y=(a i)•largeDiagonalBumpedL2 L l k (u i) y):=
    (ae_ball_iff I.countable_toSet).mpr (fun i _=>Lp.coeFn_smul _ _)
  have h5:(∀ᵐy∂(volume:Measure ℝ),∀i∈I, ((a i)•u i:Lp ℂ 2 (volume:Measure ℝ)) y=(a i)•u i y):=
    (ae_ball_iff I.countable_toSet).mpr (fun i _=>Lp.coeFn_smul _ _)
  filter_upwards[h1,h2,h3,h4,h5] with y hy hz hB hC hD
  rw[hy,hz,Finset.sum_apply,Finset.sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw[hC i hi,hD i hi,hB i hi]
  simp[Complex.real_smul] <;> ring
end
end R532
