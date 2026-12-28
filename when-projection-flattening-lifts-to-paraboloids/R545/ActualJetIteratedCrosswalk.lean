module
public import R545.ActualExplicitVectorJets
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

def reverseJetArgs {d:ℕ}(e:ℕ → EVec d)(j:ℕ):Fin j → EVec d:=fun i=>e (j-1-i.val)

theorem reverseJetArgs_succ {d:ℕ}(e:ℕ → EVec d)(j:ℕ):
    reverseJetArgs e (j+1)=Fin.cons (e j) (reverseJetArgs e j):=by
  funext i
  refine Fin.cases ?_ (fun k=>?_) i
  · simp[reverseJetArgs]
  · rw[reverseJetArgs,Fin.cons_succ,reverseJetArgs]
    rw[show j+1-1-k.succ.val=j-1-k.val by change j+1-1-(k.val+1)=j-1-k.val;omega]

/-- Literal coordinate/directional-word derivatives equal iterated
Fréchet derivatives evaluated on the reverse ordered direction list. -/
theorem vectorJet_iteratedFDeriv {d n k:ℕ}(F:EVec d → EVec n)(hF:ContDiff ℝ k F)
    (e:ℕ → EVec d)(j:ℕ)(hj:j≤k):
    vectorJet F e j=(fun x=>iteratedFDeriv ℝ j F x (reverseJetArgs e j)):=by
  induction j with
  | zero => ext x;simp[vectorJet]
  | succ j ih =>
    have hdiff:Differentiable ℝ (iteratedFDeriv ℝ j F):=
      hF.differentiable_iteratedFDeriv (by exact_mod_cast (show j<k by omega))
    funext x
    rw[vectorJet,ih (by omega),reverseJetArgs_succ]
    have hh:iteratedFDeriv ℝ (j+1) F x (Fin.cons (e j) (reverseJetArgs e j))=
        fderiv ℝ (fun y=>iteratedFDeriv ℝ j F y (reverseJetArgs e j)) x (e j):=by
      simpa using (hdiff x).iteratedFDeriv_succ_apply_left' (m:=Fin.cons (e j) (reverseJetArgs e j))
    exact hh.symm

theorem vectorJetDerivative_apply_iterated {d n k:ℕ}(F:EVec d → EVec n)(hF:ContDiff ℝ k F)
    (e:ℕ → EVec d)(j:ℕ)(hj:j<k)(x v:EVec d):
    vectorJetDerivative F e j x v=iteratedFDeriv ℝ (j+1) F x (Fin.cons v (reverseJetArgs e j)):=by
  unfold vectorJetDerivative
  rw[vectorJet_iteratedFDeriv F hF e j hj.le]
  have hdiff:Differentiable ℝ (iteratedFDeriv ℝ j F):=
    hF.differentiable_iteratedFDeriv (by exact_mod_cast hj)
  simpa using ((hdiff x).iteratedFDeriv_succ_apply_left'
    (m:=Fin.cons v (reverseJetArgs e j))).symm

theorem vectorJetDerivative_difference_norm {d n k:ℕ}(F:EVec d → EVec n)(hF:ContDiff ℝ k F)
    (e:ℕ → EVec d)(he:∀j,‖e j‖=1)(j:ℕ)(hj:j<k)(x y:EVec d):
    ‖vectorJetDerivative F e j y-vectorJetDerivative F e j x‖≤
      ‖iteratedFDeriv ℝ (j+1) F y-iteratedFDeriv ℝ (j+1) F x‖:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖vectorJetDerivative F e j y v-vectorJetDerivative F e j x v‖≤_
  rw[vectorJetDerivative_apply_iterated F hF e j hj,
    vectorJetDerivative_apply_iterated F hF e j hj]
  let A:=iteratedFDeriv ℝ (j+1) F y-iteratedFDeriv ℝ (j+1) F x
  change ‖A (Fin.cons v (reverseJetArgs e j))‖≤‖A‖*‖v‖
  refine (A.le_opNorm _).trans_eq ?_
  rw[Fin.prod_univ_succ]
  simp[reverseJetArgs,he]

theorem vectorJetDerivative_norm_bound {d n k:ℕ}(F:EVec d → EVec n)(hF:ContDiff ℝ k F)
    (e:ℕ → EVec d)(he:∀j,‖e j‖=1)(j:ℕ)(hj:j<k)(x:EVec d):
    ‖vectorJetDerivative F e j x‖≤‖iteratedFDeriv ℝ (j+1) F x‖:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw[vectorJetDerivative_apply_iterated F hF e j hj]
  refine ((iteratedFDeriv ℝ (j+1) F x).le_opNorm _).trans_eq ?_
  rw[Fin.prod_univ_succ]
  simp[reverseJetArgs,he]

end
end R545.Actual
