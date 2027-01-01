module
public import R604.HelperParamBranch
public import R604.HelperParamScalarScale
public import R604.ActualCurveNormalizeColumn

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2500000

def paramRestrictedBudget (m n D:ℕ):ℕ:=D+paramBranchBudget m n D+1

def paramNormalizeBudget (m n D:ℕ):ℕ:=cadExistBlockBudget (m+2) 2 (2*paramRestrictedBudget m n D+4)
def paramWeightBudget (m n D:ℕ):ℕ:=cadQEBudget (m+2) (paramRestrictedBudget m n D+2)

def paramNormalized {m n:ℕ}(f:Fin n→Ambient (m+1)→ℝ)(i:Fin n)(b:Bool)(j:Fin n)(x:Ambient (m+1)):ℝ:=
  f j x/(paramPivotSign b*f i x)

def paramWeight {m n:ℕ}(f:Fin n→Ambient (m+1)→ℝ)(i:Fin n)(b:Bool)(x:Ambient (m+1)):ℝ:=
  paramPivotSign b*f i x

structure ParamNormalizedRecipe {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f)(i:Fin n)(b:Bool) where
  A:Fin n→SAExpr (m+2)
  hAS:∀j,(A j).size≤paramNormalizeBudget m n D
  hAD:∀j,(A j).degree≤paramNormalizeBudget m n D
  hA:∀j,ParamScalarFormula (P.branchExpr i b).denotation (paramNormalized f i b j) (A j)
  W:SAExpr (m+2)
  hWS:W.size≤paramWeightBudget m n D
  hWD:W.degree≤paramWeightBudget m n D
  hW:ParamScalarFormula (P.branchExpr i b).denotation (paramWeight f i b) W

theorem ParamPivotData.actual_normalized_recipe {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f)(i:Fin n)(b:Bool):Nonempty (ParamNormalizedRecipe P i b):=by
  let B:=P.branchExpr i b
  let E:=paramRestrictedBudget m n D
  let G:=fun j=>paramScalarRestrict (P.A j) B
  have hG:∀j,ParamScalarFormula B.denotation (f j) (G j):=by
    intro j
    have H:=paramScalarRestrict_exact (P.A j) B (P.hA j)
    have hEq:S∩B.denotation=B.denotation:=Set.inter_eq_right.mpr (P.branch_subset i b)
    rwa [hEq] at H
  have hGS:∀j,(G j).size≤E:=fun j=>(paramScalarRestrict_bound (P.A j) B (P.hAS j) (P.hAD j)
      (P.branchExpr_bound i b).1 (P.branchExpr_bound i b).2).1
  have hGD:∀j,(G j).degree≤E:=fun j=>(paramScalarRestrict_bound (P.A j) B (P.hAS j) (P.hAD j)
      (P.branchExpr_bound i b).1 (P.branchExpr_bound i b).2).2
  have hσ: paramPivotSign b≠0:=fun h=>by have H:=paramPivotSign_abs b;rw [h,abs_zero] at H;norm_num at H
  have hNZ:∀x∈B.denotation,f i x≠0:=by
    intro x hx hz
    obtain ⟨y,v,rfl⟩:=cadTuplePoint_surj (n:=m) (k:=1) x
    have hv:v=![v 0]:=by funext j;fin_cases j;rfl
    rw [hv] at hx hz
    have H:=((P.branchExpr_exact i b y (v 0)).mp hx).2.2.1
    rw [hz,mul_zero] at H
    exact (lt_irrefl _ H)
  choose C hCS hCD hC using fun j=>actual_param_scalar_ratio_formula (G j) (G i) (paramPivotSign b) hσ hNZ (hGS j) (hGD j) (hGS i) (hGD i) (hG j) (hG i)
  obtain ⟨W,hWS,hWD,hW⟩:=actual_param_scalar_scale_formula (G i) (paramPivotSign b) (hGS i) (hGD i) (hG i)
  exact ⟨⟨C,hCS,hCD,hC,W,hWS,hWD,hW⟩⟩

theorem ParamNormalizedRecipe.actual_values {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    {P:ParamPivotData m n D S f}{i:Fin n}{b:Bool}(R:ParamNormalizedRecipe P i b)(y:Ambient m)(t:ℝ)
    (ht:t∈paramFiber (P.branchExpr i b).denotation y):
    let x:=cadTuplePoint y ![t]
    let w:=paramWeight f i b x
    0<w∧paramNormalized f i b i x=paramPivotSign b∧
      (∀j,|paramNormalized f i b j x|≤1)∧
      curveCoordVector (fun j=>paramFiberFun (f j) y) t=w • curveCoordVector (fun j=>paramFiberFun (paramNormalized f i b j) y) t:=by
  intro x w
  have hs:=((P.branchExpr_exact i b y t).mp ht).2.2
  have hw:0<w:=hs.1
  have hσ:=paramPivotSign_abs b
  have hσsq:paramPivotSign b*paramPivotSign b=1:=by have H:=sq_abs (paramPivotSign b);rw [hσ] at H;nlinarith
  have hNZ:f i x≠0:=by
    intro h
    unfold w paramWeight at hw
    rw [h,mul_zero] at hw
    exact (lt_irrefl _ hw)
  refine ⟨hw,?_,?_,?_⟩
  · unfold paramNormalized
    apply (div_eq_iff hw.ne').mpr
    change f i x=paramPivotSign b*(paramPivotSign b*f i x)
    rw [←mul_assoc,hσsq,one_mul]
  · intro j
    rw [paramNormalized,abs_div,abs_mul,hσ,one_mul,div_le_iff₀ (abs_pos.mpr hNZ),one_mul]
    exact hs.2 j
  · ext j
    change f j x=w*(f j x/w)
    field_simp [hw.ne']

theorem ParamNormalizedRecipe.actual_analytic {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    {P:ParamPivotData m n D S f}{i:Fin n}{b:Bool}(R:ParamNormalizedRecipe P i b)(y:Ambient m)(t:ℝ)
    (ht:t∈paramFiber (P.branchExpr i b).denotation y):
    (∀j,AnalyticAt ℝ (paramFiberFun (paramNormalized f i b j) y) t)∧
    AnalyticAt ℝ (paramFiberFun (paramWeight f i b) y) t:=by
  have hs:=((P.branchExpr_exact i b y t).mp ht)
  obtain ⟨a,c,hac,hNo⟩:=paramOpen_interval_of_not_cut (P.cut.cuts y) hs.1
  have hI:Ioo a c⊆paramFiber S y:=fun u hu=>(P.domain_const y ordConnected_Ioo hNo hac hu).mp hs.2.1
  have hA:∀j,AnalyticAt ℝ (paramFiberFun (f j) y) t:=fun j=>(P.prepared y (hac.1.trans hac.2) hI hNo j).1 t hac
  have hw:AnalyticAt ℝ (paramFiberFun (paramWeight f i b) y) t:=(analyticAt_const.mul (hA i))
  refine ⟨fun j=>?_,hw⟩
  exact (hA j).div hw hs.2.2.1.ne'

end
end R604
