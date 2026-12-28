module
public import R545.ActualParaboloidDerivatives
public import R545.ActualGlobalGraphTheorem
public import R545.ActualFejerFourier

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

theorem paraboloidHeight_uniform_graph_jet {d:ℕ}(hd:0 < d):
    uniformGraphJet (k:=2) (paraboloidHeight (d:=d)) hd 1:=by
  intro x
  let i:Fin d:=⟨0,hd⟩
  let w:CoordWord d 2:=⟨⟨1,by omega⟩,fun _=>i⟩
  let e:=EuclideanSpace.basisFun (Fin d) ℝ i
  have he:‖e‖=1:=(EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one i
  refine ⟨w,by dsimp[w];omega,?_⟩
  have hdir(j:ℕ):wordDirections hd w j=e:=by
    unfold wordDirections
    split <;> rfl
  change 1≤|iteratedFDeriv ℝ 2 (paraboloidHeight (d:=d)) x (reverseJetArgs (wordDirections hd w) 2)|
  rw[paraboloidHeight_hessian_apply]
  simp only[reverseJetArgs,hdir,real_inner_self_eq_norm_sq,he]
  norm_num

theorem actual_paraboloid_ANC_flattening {d:ℕ}(hd:0 < d)(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    {c r₀:ℝ}(hc:1 ≤ c)(hr₀:0 < r₀)(φ:ℝ → ℝ)(hφ:ancModulus φ)(hANC:supportedEuclideanANC μ c r₀ φ):
    actualEvenFlattening (μ.map (paraboloidMap (d:=d))) :=by
  apply actual_global_finite_type_graph hd (k:=2) (by norm_num) μ hc hr₀ φ hφ hANC
    (paraboloidHeight (d:=d)) paraboloidHeight_contDiff (B:=2) (m:=1) (by norm_num) zero_lt_one
    (fun j hj hj' x=>?_ ) paraboloidHeight_hessian_uniform (paraboloidHeight_uniform_graph_jet hd)
  have h:j=2:=by omega
  subst j
  exact paraboloidHeight_hessian_bound x

end
end R545.Actual
