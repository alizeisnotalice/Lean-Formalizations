module
public import R587.ActualToeplitzPhysicalNorm
public import R587.ActualCirclePaperSeries
public import R587.ActualAmplifiedTraceAlgebra
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set
open scoped CStarAlgebra ComplexOrder
open CStarMatrix
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}

def physicalToeplitzLM (S:Set ℝ)(hS:IsCompact S)(hs:S⊆Ico 0 (2*Real.pi)):
    C(Circle,A)→ₗ[ℂ]CStarMatrix (Fin k) (Fin k) A where
  toFun:=physicalToeplitzMatrix S
  map_add' f g:=by
    apply CStarMatrix.ext;intro i j
    rw [CStarMatrix.add_apply,physicalToeplitzMatrix_entry S hS hs,physicalToeplitzMatrix_entry S hS hs,physicalToeplitzMatrix_entry S hS hs]
    simp only [ContinuousMap.add_apply,smul_add]
    have h₁:IntegrableOn (fun t=>toeplitzPhase ((((j:ℤ)-(i:ℤ):ℤ):ℝ)*t)•f (Circle.exp t)) S:=
      ((by unfold toeplitzPhase;fun_prop : Continuous (fun t:ℝ=>toeplitzPhase ((((j:ℤ)-(i:ℤ):ℤ):ℝ)*t))).smul (f.continuous.comp Circle.exp.continuous)).continuousOn.integrableOn_compact hS
    have h₂:IntegrableOn (fun t=>toeplitzPhase ((((j:ℤ)-(i:ℤ):ℤ):ℝ)*t)•g (Circle.exp t)) S:=
      ((by unfold toeplitzPhase;fun_prop : Continuous (fun t:ℝ=>toeplitzPhase ((((j:ℤ)-(i:ℤ):ℤ):ℝ)*t))).smul (g.continuous.comp Circle.exp.continuous)).continuousOn.integrableOn_compact hS
    rw [integral_add h₁ h₂,smul_add]
  map_smul' c f:=by
    apply CStarMatrix.ext;intro i j
    rw [CStarMatrix.smul_apply,physicalToeplitzMatrix_entry S hS hs,physicalToeplitzMatrix_entry S hS hs]
    simp only [ContinuousMap.smul_apply,RingHom.id_apply,smul_comm (toeplitzPhase _) c]
    rw [integral_smul,smul_comm]

def physicalToeplitzCLM (hk:0<k)(S:Set ℝ)(hS:IsCompact S)(hne:S.Nonempty)(hs:S⊆Ico 0 (2*Real.pi)):
    C(Circle,A)→L[ℂ]CStarMatrix (Fin k) (Fin k) A:=
  (physicalToeplitzLM S hS hs).mkContinuous 1 (fun f=>by
    change ‖physicalToeplitzMatrix (k:=k) S f‖≤1*‖f‖
    rw [one_mul]
    exact physicalToeplitzMatrix_infinity hk S hS hne f (norm_nonneg _) (fun t _=>f.norm_coe_le_norm _))

theorem physicalToeplitzCLM_apply (hk:0<k)(S:Set ℝ)(hS:IsCompact S)(hne:S.Nonempty)(hs:S⊆Ico 0 (2*Real.pi))(f:C(Circle,A)):
    physicalToeplitzCLM hk S hS hne hs f=physicalToeplitzMatrix S f:=rfl

def groupVNCoeffCLM {Γ:Type*}[Group Γ][DecidableEq Γ](g:Γ):GroupVNType Γ→L[ℂ]ℂ:=
  LinearMap.mkContinuous
    {toFun:=fun X=>((X:GroupOp Γ) deltaIdentity) g
     map_add':=by intro X Y;rfl
     map_smul':=by intro a X;rfl} 1 (fun X=>by
       change ‖((X:GroupOp Γ) deltaIdentity) g‖≤1*‖X‖
       rw [one_mul]
       have H:= lp.norm_apply_le_norm (by norm_num: (2:ENNReal)≠0) ((X:GroupOp Γ) deltaIdentity) g
       refine H.trans ?_
       have hn:‖(deltaIdentity:GroupHilbert Γ)‖=1:=by simp [deltaIdentity]
       change ‖(X:GroupOp Γ) deltaIdentity‖≤‖(X:GroupOp Γ)‖
       simpa only [hn,mul_one] using ((X:GroupOp Γ).le_opNorm deltaIdentity))

theorem groupVNCoeffCLM_apply {Γ:Type*}[Group Γ][DecidableEq Γ](g:Γ)(X:GroupVNType Γ):
    groupVNCoeffCLM g X=((X:GroupOp Γ) deltaIdentity) g:=rfl

theorem groupVNCoeffCLM_unitary {Γ:Type*}[Group Γ][DecidableEq Γ](g h:Γ):
    groupVNCoeffCLM g (groupLeftUnitary h:GroupVNType Γ)=if g=h then 1 else 0:=by
  change (deltaIdentity:GroupHilbert Γ) (h⁻¹*g)=_
  by_cases he:g=h
  · subst g;rw [inv_mul_cancel,if_pos rfl];simp [deltaIdentity]
  · rw [if_neg he]
    exact lp.single_apply_ne _ _ _ (fun h0=>he (inv_mul_eq_one.mp h0).symm)

end R587
