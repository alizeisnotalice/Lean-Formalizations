module
public import R587.ActualFreeTraceAlgebra
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder Ring
open Set

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

def freeResolvent (D:A)(s:ℝ):A:=(1+s•D)⁻¹ʳ

theorem freeResolvent_strict {D:A}(hD:0 ≤ D){s:ℝ}(hs:0 ≤ s):
    IsStrictlyPositive (1+s•D):=isStrictlyPositive_one.add_nonneg (smul_nonneg hs hD)

theorem freeResolvent_unit {D:A}(hD:0 ≤ D){s:ℝ}(hs:0 ≤ s):
    IsUnit (1+s•D):=(freeResolvent_strict hD hs).isUnit

theorem freeResolvent_cfc {D:A}(hD:0 ≤ D){s:ℝ}(hs:0 ≤ s):
    freeResolvent D s=cfc (fun x:ℝ=>(1+s*x)⁻¹) D:=by
  have he:∀x∈spectrum ℝ D,1+s*x≠0:=fun x hx=>
    (by positivity [spectrum_nonneg_of_nonneg hD hx] : 0<1+s*x).ne'
  rw [cfc_inv (fun x:ℝ=>1+s*x) D he,cfc_const_add 1 (fun x:ℝ=>s*x) D,cfc_const_mul_id s D]
  simp [freeResolvent]

theorem freeResolvent_nonneg {D:A}(hD:0 ≤ D){s:ℝ}(hs:0 ≤ s):0≤freeResolvent D s:=by
  rw [freeResolvent_cfc hD hs]
  have hN:∀x:ℝ,x∈spectrum ℝ D→0≤x:=fun x hx=>spectrum_nonneg_of_nonneg hD hx
  have hCont:ContinuousOn (fun x:ℝ=>(1+s*x)⁻¹) (spectrum ℝ D):=
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn.inv₀
      (fun x hx=>(by positivity [hN x hx]:0<1+s*x).ne'))
  exact (cfc_nonneg_iff _ _ hCont hD.isSelfAdjoint).mpr (fun x hx=>inv_nonneg.mpr (by positivity [hN x hx]))

theorem freeResolvent_selfAdjoint {D:A}(hD:0 ≤ D){s:ℝ}(hs:0 ≤ s):
    IsSelfAdjoint (freeResolvent D s):=(freeResolvent_nonneg hD hs).isSelfAdjoint

theorem freeResolvent_mem {D:A}(hD:0 ≤ D){s:ℝ}(hs:0 ≤ s)(P:StarSubalgebra ℂ A)
    (hP:IsClosed (P:Set A))(hDP:D∈P):freeResolvent D s∈P:=by
  rw [freeResolvent_cfc hD hs]
  letI:=hP
  exact cfc_mem _ hDP

theorem freeResolvent_mul_cancel {D:A}(hD:0 ≤ D){s:ℝ}(hs:0 ≤ s):
    freeResolvent D s*(1+s•D)=1 ∧ (1+s•D)*freeResolvent D s=1:=
  ⟨Ring.inverse_mul_cancel _ (freeResolvent_unit hD hs),Ring.mul_inverse_cancel _ (freeResolvent_unit hD hs)⟩

/-- The literal two-step resolvent identity, for arbitrary invertible
U and U+T. No commutativity is assumed. -/
theorem resolvent_two_step (U T:A)(hU:IsUnit U)(hV:IsUnit (U+T)):
    (U+T)⁻¹ʳ=U⁻¹ʳ-U⁻¹ʳ*T*U⁻¹ʳ+U⁻¹ʳ*T*(U+T)⁻¹ʳ*T*U⁻¹ʳ:=by
  have h₁:(U+T)⁻¹ʳ=U⁻¹ʳ-U⁻¹ʳ*T*(U+T)⁻¹ʳ:=by
    have H:U⁻¹ʳ*(U+T)*(U+T)⁻¹ʳ=U⁻¹ʳ:=by rw [mul_assoc,Ring.mul_inverse_cancel _ hV,mul_one]
    rw [mul_add,Ring.inverse_mul_cancel _ hU,add_mul,one_mul] at H
    exact eq_sub_of_add_eq H
  have h₂:(U+T)⁻¹ʳ=U⁻¹ʳ-(U+T)⁻¹ʳ*T*U⁻¹ʳ:=by
    have H:(U+T)⁻¹ʳ*(U+T)*U⁻¹ʳ=U⁻¹ʳ:=by rw [Ring.inverse_mul_cancel _ hV,one_mul]
    rw [mul_add,add_mul,mul_assoc ((U+T)⁻¹ʳ) U U⁻¹ʳ,Ring.mul_inverse_cancel _ hU,mul_one] at H
    exact eq_sub_of_add_eq H
  calc
    _=_:=h₁
    _=U⁻¹ʳ-U⁻¹ʳ*T*(U⁻¹ʳ-(U+T)⁻¹ʳ*T*U⁻¹ʳ):=by rw [←h₂]
    _=_:=by noncomm_ring

theorem scalar_inverse {U:A}(hU:IsUnit U){K:ℝ}(hK:0 < K):
    (K•U)⁻¹ʳ=K⁻¹•U⁻¹ʳ:=by
  have h₁:(K•U)*(K⁻¹•U⁻¹ʳ)=1:=by
    rw [smul_mul_assoc,mul_smul_comm,Ring.mul_inverse_cancel _ hU,smul_smul,mul_inv_cancel₀ hK.ne',one_smul]
  have h₂:(K⁻¹•U⁻¹ʳ)*(K•U)=1:=by
    rw [smul_mul_assoc,mul_smul_comm,Ring.inverse_mul_cancel _ hU,smul_smul,inv_mul_cancel₀ hK.ne',one_smul]
  let V:Aˣ:=⟨K•U,K⁻¹•U⁻¹ʳ,h₁,h₂⟩
  exact Ring.inverse_unit V

theorem freeResolvent_order {D E:A}(hD:0 ≤ D)(hE:0 ≤ E){s K:ℝ}
    (hs:0 ≤ s)(hK:1 ≤ K)(hDE:E ≤ K•D):
    K⁻¹•freeResolvent D s≤freeResolvent E s:=by
  have hKp:0 < K:=by linarith
  have hU:=freeResolvent_strict hD hs
  have hV:=freeResolvent_strict hE hs
  have hle:1+s•E ≤ K•(1+s•D):=by
    rw [smul_add,smul_smul,mul_comm K s,←smul_smul]
    apply add_le_add _ (smul_le_smul_of_nonneg_left hDE hs)
    exact (by simpa using (smul_le_smul_of_nonneg_right hK (show 0≤(1:A) from zero_le_one)))
  have H:=CStarAlgebra.ringInverse_le_ringInverse hle hV
  rw [scalar_inverse hU.isUnit hKp] at H
  exact H

end R587
