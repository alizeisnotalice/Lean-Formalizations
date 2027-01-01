module
public import R604.ActualLemma81Complete
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

def bivariatePair (p:RealBivariate)(z:ℝ×ℝ):ℝ:=bivariateEval p z.1 z.2

def bivariatePairDerivative (p:RealBivariate)(z:ℝ×ℝ):(ℝ×ℝ)→L[ℝ]ℝ:=
  bivariateEval (bivariateDX p) z.1 z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ+
    bivariateEval (bivariateDY p) z.1 z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem bivariatePair_analytic (p:RealBivariate)(z:ℝ×ℝ):AnalyticAt ℝ (bivariatePair p) z:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>
    convert hp.add hq using 1
    funext x; simp [bivariatePair,bivariateEval_add]
  | monomial n a=>
    have hf:AnalyticAt ℝ (fun x:ℝ×ℝ=>a.eval x.1) z:=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt z).aeval_polynomial a
    have hs:AnalyticAt ℝ (fun x:ℝ×ℝ=>x.2^n) z:=((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt z).pow n
    convert hf.mul hs using 1
    funext x; simp [bivariatePair,bivariateEval_monomial]

theorem bivariatePair_hasFDerivAt (p:RealBivariate)(z:ℝ×ℝ):
    HasFDerivAt (bivariatePair p) (bivariatePairDerivative p z) z:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>
    have H:bivariatePairDerivative (p+q) z=bivariatePairDerivative p z+bivariatePairDerivative q z:=by
      unfold bivariatePairDerivative bivariateDY
      rw [bivariateDX_add,derivative_add,bivariateEval_add,bivariateEval_add,add_smul,add_smul]
      abel
    rw [H]
    convert hp.add hq using 1
    funext x; simp [bivariatePair,bivariateEval_add]
  | monomial n a=>
    have hf:HasFDerivAt (fun x:ℝ×ℝ=>a.eval x.1)
      (a.derivative.eval z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z:=by
      convert (a.hasDerivAt z.1).hasFDerivAt.comp z (hasFDerivAt_fst (𝕜:=ℝ)) using 1
      all_goals first | rfl | (apply ContinuousLinearMap.ext; intro x; simp [ContinuousLinearMap.comp_apply,mul_comm])
    have hs:= (hasFDerivAt_snd (𝕜:=ℝ) (p:=z)).pow n
    convert hf.mul hs using 1
    · funext x
      simp [bivariatePair,bivariateEval_monomial]
    · apply ContinuousLinearMap.ext
      intro x
      simp [bivariatePairDerivative,bivariateDX_monomial,bivariateDY,derivative_monomial,
        bivariateEval_monomial]
      ring

end
end R604
