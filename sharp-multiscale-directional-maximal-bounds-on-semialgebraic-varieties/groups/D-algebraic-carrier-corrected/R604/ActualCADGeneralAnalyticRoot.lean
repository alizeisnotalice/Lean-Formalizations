module
public import R604.ActualCADSetCover
public import R604.ActualAnalyticSimpleRoot

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def generalTriangularRootEquiv (a:E→L[ℝ]ℝ)(b:ℝ)(hb:b≠0):(E×ℝ)≃L[ℝ](E×ℝ) where
  toLinearEquiv:={
    toFun:=fun z=>(z.1,a z.1+b*z.2)
    invFun:=fun z=>(z.1,(z.2-a z.1)/b)
    left_inv:=by intro z;rcases z with ⟨x,y⟩;simp;field_simp
    right_inv:=by intro z;rcases z with ⟨x,y⟩;simp;field_simp;ring
    map_add':=by intro x y;ext <;> simp <;> ring
    map_smul':=by intro k x;ext <;> simp [smul_eq_mul] <;> ring
  }
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop

theorem generalRootLinear_decomposition (d:(E×ℝ)→L[ℝ]ℝ)(z:E×ℝ):
    d z=d (z.1,0)+d (0,1)*z.2:=by
  have h:z=(z.1,0)+z.2 • (0,1):=by ext <;> simp
  conv_lhs=>rw [h,map_add,map_smul]
  simp [smul_eq_mul,mul_comm]

theorem generalRootMap_derivative {p:E×ℝ→ℝ}{z:E×ℝ}
    {d:(E×ℝ)→L[ℝ]ℝ}(hD:HasFDerivAt p d z)(hb:d (0,1)≠0):
    HasFDerivAt (fun z=>(z.1,p z))
      ((generalTriangularRootEquiv
        (d.comp (ContinuousLinearMap.inl ℝ E ℝ)) (d (0,1)) hb):((E×ℝ)→L[ℝ](E×ℝ))) z:=by
  have H:=(hasFDerivAt_fst (𝕜:=ℝ) (p:=z)).prodMk hD
  convert H using 1
  apply ContinuousLinearMap.ext
  intro x
  apply Prod.ext
  · rfl
  · exact (generalRootLinear_decomposition d x).symm

/-- Analytic simple root continuation on an arbitrary real Banach
parameter space, with local uniqueness and no assumed analytic selector. -/
theorem actual_general_analytic_simple_root [CompleteSpace E]
    (p:E×ℝ→ℝ)(x:E)(t:ℝ)
    (hRoot:p (x,t)=0)(hA:AnalyticAt ℝ p (x,t))
    (hSimple:fderiv ℝ p (x,t) (0,1)≠0):
    ∃g:E→ℝ,g x=t∧AnalyticAt ℝ g x∧
      (∀ᶠy in 𝓝 x,p (y,g y)=0)∧
      (∀ᶠz in 𝓝 (x,t),p z=0→z.2=g z.1):=by
  let z:E×ℝ:=(x,t)
  let F:E×ℝ→E×ℝ:=fun z=>(z.1,p z)
  let d:=fderiv ℝ p z
  let A:=generalTriangularRootEquiv (d.comp (ContinuousLinearMap.inl ℝ E ℝ)) (d (0,1)) hSimple
  have hF:AnalyticAt ℝ F z:=((ContinuousLinearMap.fst ℝ E ℝ).analyticAt z).prod hA
  have hD:HasFDerivAt F (A:((E×ℝ)→L[ℝ](E×ℝ))) z:=
    generalRootMap_derivative hA.differentiableAt.hasFDerivAt hSimple
  have hStrict:HasStrictFDerivAt F (A:((E×ℝ)→L[ℝ](E×ℝ))) z:=by
    rw [←hD.fderiv]
    exact hF.hasStrictFDerivAt
  let G:=hStrict.localInverse F A z
  have hZ:F z=(x,0):=by simp [F,z,hRoot]
  have hG:AnalyticAt ℝ G (x,0):=by
    rw [←hZ]
    exact (hStrict.toOpenPartialHomeomorph F).analyticAt_symm'
      hStrict.mem_toOpenPartialHomeomorph_source hF hD.fderiv
  let g:E→ℝ:=fun y=>(G (y,0)).2
  have hg:g x=t:=by
    change (G (x,0)).2=t
    rw [←hZ]
    change (hStrict.localInverse F A z (F z)).2=t
    rw [hStrict.localInverse_apply_image]
  have hEmb:AnalyticAt ℝ (fun y:E=>(y,(0:ℝ))) x:=analyticAt_id.prod analyticAt_const
  have hGE:AnalyticAt ℝ (fun y:E=>G (y,0)) x:=
    hG.comp (f:=fun y:E=>(y,(0:ℝ))) hEmb
  have hBranch:AnalyticAt ℝ g x:=
    ((ContinuousLinearMap.snd ℝ E ℝ).analyticAt (G (x,0))).comp (f:=fun y:E=>G (y,0)) hGE
  have hRight:=hStrict.eventually_right_inverse
  rw [hZ] at hRight
  have hLocal:∀ᶠy in 𝓝 x,F (G (y,0))=(y,0):=hEmb.continuousAt.tendsto.eventually hRight
  refine ⟨g,hg,hBranch,?_,?_⟩
  · filter_upwards [hLocal] with y hy
    have hfst:(G (y,0)).1=y:=congrArg Prod.fst hy
    have hs:p (G (y,0))=0:=congrArg Prod.snd hy
    have H:G (y,0)=(y,g y):=Prod.ext hfst rfl
    rw [H] at hs
    exact hs
  · filter_upwards [hStrict.eventually_left_inverse] with w hw
    intro h
    have hFw:F w=(w.1,0):=by simp [F,h]
    rw [hFw] at hw
    exact (congrArg Prod.snd hw).symm

end
end R604
