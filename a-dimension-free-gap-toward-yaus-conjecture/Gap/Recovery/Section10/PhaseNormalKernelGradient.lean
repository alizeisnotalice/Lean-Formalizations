module
public import Gap.Moving.MovingScoreMeasurable
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Heat Endpoint Moving
open scoped InnerProductSpace
theorem phase_normal_kernel_gradient_borel {n:ℕ}(hn:0<n):
    ∃Q: (ℝ×Amb n)×Amb n→Amb n,Measurable Q∧
      ∀l>0,∀x y,Q ((l,x),y)=gradS (kernel n l x) y:=by
  let P:=fun z:(ℝ×Amb n)×Amb n=>roundGradKernel (kernel n z.1.1) (z.2,z.1.2)
  let J: Set ((ℝ×Amb n)×Amb n):={z|0<z.1.1}
  let Q:=J.piecewise P (fun _=>0)
  have hJ:MeasurableSet J:=measurableSet_lt measurable_const measurable_fst.fst
  let j: (ℝ×Amb n)×Amb n→Amb n×ℝ×Amb n:=fun z=>(z.2,z.1.1,z.1.2)
  have hj:Continuous j:=continuous_snd.prodMk (continuous_fst.fst.prodMk continuous_fst.snd)
  have hP:ContinuousOn P J:=by
    change ContinuousOn ((fun (r:Amb n×(ℝ×Amb n))=>roundGradKernel (kernel n r.2.1) (r.1,r.2.2))∘j) J
    exact (kernel_spatial_grad_smooth hn).continuousOn.comp hj.continuousOn (fun _ hz=>⟨mem_univ _,hz,mem_univ _⟩)
  refine ⟨Q,hP.measurable_piecewise continuous_const.continuousOn hJ,?_⟩
  intro l hl x y
  unfold Q
  rw [piecewise_eq_of_mem J P _ (show ((l,x),y)∈J from hl)]
  have hSym:(fun z=>kernel n l z x)=kernel n l x:=funext (fun z=>kernel_symm l z x)
  change gradS (fun z=>kernel n l z x) y=_
  rw [hSym]
end YauGap.Recovery
