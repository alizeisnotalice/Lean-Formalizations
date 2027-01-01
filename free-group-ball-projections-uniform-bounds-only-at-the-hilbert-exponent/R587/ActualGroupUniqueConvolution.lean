module
public import R587.ActualGroupSupport
public import R587.ActualPhysicalToeplitzCLM
@[expose] public section
noncomputable section
namespace R587
open scoped Pointwise
open Set
variable {Γ:Type*}[Group Γ][DecidableEq Γ]

/-- On every genuinely injective support multiplication fiber, the coefficient
of a bounded VN product is the product of coefficients. The convolution
identity is the actual countable one, and no absolute convergence beyond
that justified by the Hilbert columns is added as a premise. -/
theorem groupVNCoeff_mul_unique (A B:GroupVNType Γ)(S T:Set Γ)
    (hA:groupColumnSupported A S)(hB:groupColumnSupported B T)
    (a b:Γ)(hu:∀ g ∈ T, a*b*g⁻¹ ∈ S → g = b):
    groupVNCoeffCLM (a*b) (A*B)=groupVNCoeffCLM a A*groupVNCoeffCLM b B:=by
  simp only [groupVNCoeffCLM_apply]
  rw [groupVN_product_coeff,tsum_eq_single b]
  · rw [mul_inv_cancel_right]
  · intro g hg
    by_cases ht:g∈T
    · have hs:a*b*g⁻¹∉S:=fun hs=>hg (hu g ht hs)
      rw [hA _ hs,zero_mul]
    · rw [hB _ ht,mul_zero]

theorem groupVNCoeff_unitary_left (g t:Γ)(A:GroupVNType Γ):
    groupVNCoeffCLM (g*t) ((groupLeftUnitary g:GroupVNType Γ)*A)=groupVNCoeffCLM t A:=by
  change ((A:GroupOp Γ) deltaIdentity) (g⁻¹*(g*t))=_
  rw [←mul_assoc,inv_mul_cancel,one_mul]
  rfl

theorem groupVNCoeff_unitary_left_support (g:Γ)(A:GroupVNType Γ)(S:Set Γ)(hA:groupColumnSupported A S):
    groupColumnSupported ((groupLeftUnitary g:GroupVNType Γ)*A) ({g}*S):=by
  apply groupColumnSupported_mul _ hA
  intro h hh
  have H:=groupVNCoeffCLM_unitary h g
  rw [if_neg (by simpa using hh)] at H
  exact H

end R587
