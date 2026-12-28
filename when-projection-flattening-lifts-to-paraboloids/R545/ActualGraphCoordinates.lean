module
public import R545.ActualJetIteratedCrosswalk

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

def graphAppend {d:ℕ}(x:EVec d)(a:ℝ):EVec (d+1):=
  WithLp.toLp 2 (Fin.snoc (fun i=>x i) a)

theorem graphAppend_castSucc {d:ℕ}(x:EVec d)(a:ℝ)(i:Fin d):
    graphAppend x a i.castSucc=x i:=by simp[graphAppend]

theorem graphAppend_last {d:ℕ}(x:EVec d)(a:ℝ):graphAppend x a (Fin.last d)=a:=by simp[graphAppend]

theorem graphAppend_add {d:ℕ}(x y:EVec d)(a b:ℝ):
    graphAppend x a+graphAppend y b=graphAppend (x+y) (a+b):=by
  ext i
  refine Fin.lastCases ?_ (fun j=>?_) i <;> simp[graphAppend]

theorem graphAppend_smul {d:ℕ}(x:EVec d)(a c:ℝ):
    c•graphAppend x a=graphAppend (c•x) (c*a):=by
  ext i
  refine Fin.lastCases ?_ (fun j=>?_) i <;> simp[graphAppend]

theorem graphAppend_zero {d:ℕ}:graphAppend (0:EVec d) 0=0:=by
  ext i
  refine Fin.lastCases ?_ (fun j=>?_) i <;> simp[graphAppend]

theorem graphAppend_sub {d:ℕ}(x y:EVec d)(a b:ℝ):
    graphAppend x a-graphAppend y b=graphAppend (x-y) (a-b):=by
  ext i
  refine Fin.lastCases ?_ (fun j=>?_) i <;> simp[graphAppend]

theorem graphAppend_norm_sq {d:ℕ}(x:EVec d)(a:ℝ):
    ‖graphAppend x a‖^2=‖x‖^2+a^2:=by
  rw[EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_castSucc]
  simp[graphAppend]

def graphBase {d:ℕ}(x:EVec (d+1)):EVec d:=WithLp.toLp 2 (fun i=>x i.castSucc)
def graphHeight {d:ℕ}(x:EVec (d+1)):ℝ:=x (Fin.last d)

theorem graphAppend_decomp {d:ℕ}(x:EVec (d+1)):
    graphAppend (graphBase x) (graphHeight x)=x:=by
  ext i
  refine Fin.lastCases ?_ (fun j=>?_) i <;> simp[graphAppend,graphBase,graphHeight]

theorem graphAppend_base_norm_le {d:ℕ}(x:EVec d)(a:ℝ):‖x‖≤‖graphAppend x a‖:=by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw[graphAppend_norm_sq]
  nlinarith

theorem graphAppend_height_le {d:ℕ}(x:EVec d)(a:ℝ):|a|≤‖graphAppend x a‖:=by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw[sq_abs,graphAppend_norm_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

def graphBaseCLM (d:ℕ):EVec d→L[ℝ]EVec (d+1):=
  LinearMap.toContinuousLinearMap {
    toFun:=fun x=>graphAppend x 0
    map_add':=fun x y=>by rw[graphAppend_add,add_zero]
    map_smul':=fun c x=>by rw[graphAppend_smul,mul_zero];rfl}

def graphVerticalCLM (d:ℕ):ℝ→L[ℝ]EVec (d+1):=
  LinearMap.toContinuousLinearMap {
    toFun:=fun a=>graphAppend 0 a
    map_add':=fun a b=>by rw[graphAppend_add,zero_add]
    map_smul':=fun c a=>by rw[graphAppend_smul,smul_zero];rfl}

theorem graphBaseCLM_apply {d:ℕ}(x:EVec d):graphBaseCLM d x=graphAppend x 0:=rfl
theorem graphVerticalCLM_apply (d:ℕ)(t:ℝ):graphVerticalCLM d t=graphAppend 0 t:=rfl

theorem graphBaseCLM_norm (d:ℕ):‖graphBaseCLM d‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw[one_mul,graphBaseCLM_apply]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw[graphAppend_norm_sq]
  ring_nf;exact le_rfl

theorem graphVerticalCLM_norm (d:ℕ):‖graphVerticalCLM d‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro a
  rw[one_mul,graphVerticalCLM_apply,Real.norm_eq_abs]
  apply (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw[graphAppend_norm_sq,sq_abs,norm_zero]
  ring_nf;exact le_rfl

def graphMap {d:ℕ}(g:EVec d → ℝ)(x:EVec d):EVec (d+1):=graphAppend x (g x)

theorem graphMap_linear_sum {d:ℕ}(g:EVec d → ℝ):
    graphMap g=(fun x=>graphBaseCLM d x+graphVerticalCLM d (g x)):=by
  ext x i
  rw[graphBaseCLM_apply,graphVerticalCLM_apply,graphAppend_add,add_zero,zero_add]
  rfl

theorem graphMap_contDiff {d k:ℕ}(g:EVec d → ℝ)(hg:ContDiff ℝ k g):ContDiff ℝ k (graphMap g):=by
  rw[graphMap_linear_sum]
  exact (graphBaseCLM d).contDiff.add ((graphVerticalCLM d).contDiff.comp hg)

theorem graphMap_derivative {d:ℕ}(g:EVec d → ℝ)(x:EVec d)
    (h:DifferentiableAt ℝ g x):
    fderiv ℝ (graphMap g) x=graphBaseCLM d+(graphVerticalCLM d).comp (fderiv ℝ g x):=by
  rw[graphMap_linear_sum]
  exact ((graphBaseCLM d).hasFDerivAt.add ((graphVerticalCLM d).hasFDerivAt.comp x h.hasFDerivAt)).fderiv

theorem graphMap_difference {d:ℕ}(g:EVec d → ℝ)(x y:EVec d):
    graphMap g x-graphMap g y=graphAppend (x-y) (g x-g y):=
  graphAppend_sub _ _ _ _

end
end R545.Actual
