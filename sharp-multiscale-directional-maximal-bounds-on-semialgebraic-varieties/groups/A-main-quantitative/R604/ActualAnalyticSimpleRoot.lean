module
public import R604.ActualBivariateAnalyticDerivative

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

def triangularRootEquiv (a b:ℝ)(hb:b≠0):(ℝ×ℝ)≃L[ℝ](ℝ×ℝ) where
  toLinearEquiv:={
    toFun:=fun z=>(z.1,a*z.1+b*z.2)
    invFun:=fun z=>(z.1,(z.2-a*z.1)/b)
    left_inv:=by intro z;rcases z with ⟨x,y⟩;simp;field_simp
    right_inv:=by intro z;rcases z with ⟨x,y⟩;simp;field_simp;ring
    map_add':=by intro x y;ext <;> simp <;> ring
    map_smul':=by intro k x;ext <;> simp [smul_eq_mul] <;> ring
  }
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop

def bivariateRootMap (p:RealBivariate)(z:ℝ×ℝ):ℝ×ℝ:=(z.1,bivariatePair p z)

theorem bivariateRootMap_analytic (p:RealBivariate)(z:ℝ×ℝ):
    AnalyticAt ℝ (bivariateRootMap p) z:=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt z).prod (bivariatePair_analytic p z)

theorem bivariateRootMap_derivative (p:RealBivariate)(z:ℝ×ℝ)
    (h:bivariateEval (bivariateDY p) z.1 z.2≠0):
    HasFDerivAt (bivariateRootMap p)
      ((triangularRootEquiv (bivariateEval (bivariateDX p) z.1 z.2)
        (bivariateEval (bivariateDY p) z.1 z.2) h):((ℝ×ℝ)→L[ℝ](ℝ×ℝ))) z:=by
  have H:= (hasFDerivAt_fst (𝕜:=ℝ) (p:=z)).prodMk (bivariatePair_hasFDerivAt p z)
  convert H using 1
  all_goals first | rfl | (apply ContinuousLinearMap.ext; intro x; rfl)

/-- A genuine analytic local branch and local uniqueness at every
simple real algebraic root. The inverse is produced by the actual
analytic inverse-function theorem on the triangular map, not by
assuming an analytic choice. -/
theorem actual_analytic_simple_root (p:RealBivariate)(t y:ℝ)
    (hRoot:bivariateEval p t y=0)(hSimple:bivariateEval (bivariateDY p) t y≠0):
    ∃g:ℝ→ℝ,g t=y∧AnalyticAt ℝ g t∧
      (∀ᶠu in 𝓝 t,bivariateEval p u (g u)=0)∧
      (∀ᶠz in 𝓝 (t,y),bivariateEval p z.1 z.2=0→z.2=g z.1):=by
  let z:ℝ×ℝ:=(t,y)
  let F:=bivariateRootMap p
  let A:=triangularRootEquiv (bivariateEval (bivariateDX p) t y)
    (bivariateEval (bivariateDY p) t y) hSimple
  have hF:AnalyticAt ℝ F z:=bivariateRootMap_analytic p z
  have hD:HasFDerivAt F (A:((ℝ×ℝ)→L[ℝ](ℝ×ℝ))) z:=bivariateRootMap_derivative p z hSimple
  have hStrict:HasStrictFDerivAt F (A:((ℝ×ℝ)→L[ℝ](ℝ×ℝ))) z:=by
    rw [←hD.fderiv]
    exact hF.hasStrictFDerivAt
  let G:=hStrict.localInverse F A z
  have hZ:F z=(t,0):=by simp [F,z,bivariateRootMap,bivariatePair,hRoot]
  have hG:AnalyticAt ℝ G (t,0):=by
    rw [←hZ]
    exact (hStrict.toOpenPartialHomeomorph F).analyticAt_symm'
      hStrict.mem_toOpenPartialHomeomorph_source hF hD.fderiv
  let g:ℝ→ℝ:=fun u=>(G (u,0)).2
  have hg0:g t=y:=by
    change (G (t,0)).2=y
    rw [←hZ]
    change (hStrict.localInverse F A z (F z)).2=y
    rw [hStrict.localInverse_apply_image]
  have hEmbed:AnalyticAt ℝ (fun u:ℝ=>(u,(0:ℝ))) t:=analyticAt_id.prod analyticAt_const
  have hGE:AnalyticAt ℝ (fun u:ℝ=>G (u,0)) t:=
    hG.comp (f:=fun u:ℝ=>(u,(0:ℝ))) hEmbed
  have hBranch:AnalyticAt ℝ g t:=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (G (t,0))).comp (f:=fun u:ℝ=>G (u,0)) hGE
  have hRight:=hStrict.eventually_right_inverse
  rw [hZ] at hRight
  have hLocal:∀ᶠu in 𝓝 t,F (G (u,0))=(u,0):=hEmbed.continuousAt.tendsto.eventually hRight
  refine ⟨g,hg0,hBranch,?_,?_⟩
  · filter_upwards [hLocal] with u hu
    have hfst: (G (u,0)).1=u:=congrArg Prod.fst hu
    have hs:bivariateEval p (G (u,0)).1 (G (u,0)).2=0:=congrArg Prod.snd hu
    rw [hfst] at hs
    exact hs
  · filter_upwards [hStrict.eventually_left_inverse] with w hw
    intro h
    have hFw:F w=(w.1,0):=by simp [F,bivariateRootMap,bivariatePair,h]
    rw [hFw] at hw
    exact (congrArg Prod.snd hw).symm

end
end R604
