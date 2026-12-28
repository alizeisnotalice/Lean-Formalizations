module
public import R545.ActualRectangularNormalization
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

/-- A genuine block Taylor remainder extends to the whole input space.
The finite-dimensional real extension multiplier is fixed by n alone,
and can be absorbed into the input box size. -/
theorem actual_local_block_taylor {d n:ℕ}(F:EVec d→EVec n)
    (DF:EVec d→EVec d→L[ℝ] EVec n) (p:EVec d){r B:ℝ}(hr:0<r) (hB:0≤B)
    (hDer:∀x∈ball p r,HasFDerivAt F (DF x) x)
    (hVar:∀x∈ball p r,‖DF x-DF p‖≤B*r)
    (L:EVec n≃L[ℝ] EVec n) (P:EVec d→L[ℝ] EVec n)
    (hFact:∀x,DF p x=L (P x)):
    ∃E:EVec d→EVec n,
      (∀x y,dist (E x) (E y)≤(lipschitzExtensionConstant (EVec n):ℝ)*‖L.symm.toContinuousLinearMap‖*B*r*dist x y) ∧
      ∀x∈ball p r,F x=(F p-DF p p)+L (P x+E x):=by
  let J:=L.symm.toContinuousLinearMap
  let E₀:EVec d→EVec n:=fun x=>J (F x-F p-DF p (x-p))
  let K:NNReal:=⟨‖J‖*B*r,by positivity⟩
  have hE₀:LipschitzOnWith K E₀ (ball p r):=by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hD (z:EVec d) (hz:z∈ball p r):HasFDerivAt E₀ (J.comp (DF z-DF p)) z:=by
      have hh:HasFDerivAt (fun x=>DF p (x-p)) (DF p) z:=by
        simpa only[Function.comp_def,ContinuousLinearMap.comp_id,id_eq] using (DF p).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const p)
      exact J.hasFDerivAt.comp z (((hDer z hz).sub_const (F p)).sub hh)
    have hBd (z:EVec d) (hz:z∈ball p r):‖J.comp (DF z-DF p)‖≤(K:ℝ):=by
      change ‖J.comp (DF z-DF p)‖≤‖J‖*B*r
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by simpa only[mul_assoc] using mul_le_mul_of_nonneg_left (hVar z hz) (norm_nonneg J))
    simpa only[dist_eq_norm] using
      (convex_ball p r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz=>(hD z hz).hasFDerivWithinAt) hBd hy hx
  obtain ⟨E,hE,hEq⟩:=hE₀.extend_finite_dimension
  refine ⟨E,?_,?_⟩
  · intro x y
    have hh:=hE.dist_le_mul x y
    rw[NNReal.coe_mul] at hh
    change dist (E x) (E y)≤(lipschitzExtensionConstant (EVec n):ℝ)*(‖J‖*B*r)*dist x y at hh
    simpa only[mul_assoc] using hh
  · intro x hx
    have hh:=hEq hx
    rw[←hh]
    change _=(F p-DF p p)+L (P x+L.symm (F x-F p-DF p (x-p)))
    rw[map_add,L.apply_symm_apply,←hFact,map_sub]
    abel

/-- For actual good block data, these remainders are chosen before
receiving the whole independent probability. -/
theorem actual_good_block_extensions {d n b:ℕ}(F:EVec d→EVec n)
    (DF:EVec d→EVec d→L[ℝ] EVec n) (p:Fin b→EVec d){r B:ℝ}(hr:0<r) (hB:0≤B)
    (hDer:∀i x,x∈ball (p i) r→HasFDerivAt F (DF x) x)
    (hVar:∀i x,x∈ball (p i) r→‖DF x-DF (p i)‖≤B*r)
    (L:EVec n≃L[ℝ]EVec n) (P:Fin b→EVec d→L[ℝ] EVec n)
    (hFact:∀i x,DF (p i) x=L (P i x)):
    ∃E:Fin b→EVec d→EVec n,
      (∀i x y,dist (E i x) (E i y)≤(lipschitzExtensionConstant (EVec n):ℝ)*
        ‖L.symm.toContinuousLinearMap‖*B*r*dist x y) ∧
      ∀x:Fin b→EVec d,(∀i,x i∈ball (p i) r)→
        ∑i,F (x i)=(∑i,(F (p i)-DF (p i) (p i)))+L (blockSum P E x):=by
  choose E hLip hEq using (fun i:Fin b=>actual_local_block_taylor F DF (p i) hr hB
    (hDer i) (hVar i) L (P i) (hFact i))
  refine ⟨E,hLip,fun x hx=>?_⟩
  have hh:∑i,F (x i)=∑i,(F (p i)-DF (p i) (p i)+L (P i (x i)+E i (x i))):=
    Finset.sum_congr rfl (fun i _=>hEq i (x i) (hx i))
  rw[hh,Finset.sum_add_distrib,←map_sum]
  rfl

end
end R545.Actual
