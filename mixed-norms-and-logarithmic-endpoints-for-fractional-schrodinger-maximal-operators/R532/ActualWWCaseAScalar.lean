module
public import R532.ActualWWGlobalCaseA
public import R532.ActualWWGridInductionInterface

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Exact cancellation of the actual terminal branching exponent
in Case A. The local transverse multiplicity and the original
coarse count are combined without dropping any scale factor. -/
theorem ww_actual_caseA_scalar {R α h s t Γ Γc M P Mc K₀ L₀ L₁ Jc L Lmass Cmul c e U:ℝ}
    (hR:0 < R)(hα:0 < α)(hh:0 < h)(hs:0 ≤ s)(ht:0 ≤ t)(ht2:t ≤ 2)
    (hΓ:0 < Γ)(hΓc:0 ≤ Γc)(hM:0 < M)(hP:0 ≤ P)(hMc:0 < Mc)
    (hL₀:0 ≤ L₀)(hL₁:0 ≤ L₁)(hJc:0 ≤ Jc)(hL:0 ≤ L)(hMass:0 ≤ Lmass)(hCmul:0 ≤ Cmul)(hc:0 < c)(hU:0 ≤ U)
    (hK:K₀=α^(-s))(hMret:M ≤ L₀*K₀*Mc)
    (w:ℕ)(hMesh:h=α/(2:ℝ)^w)
    (hData:M*P ≤ Lmass*(Cmul*(Jc/(c*R^e))*Real.sqrt (Γc*L₁/(Mc*R^t)))*L*h^((s-t)/2)*U):
    c*R^e*wwIncidenceQuantity (R*α) t Γ M P ≤ 
      (Lmass*Cmul*Jc*L*(2:ℝ)^w*Real.sqrt ((Γc/Γ)*L₁*L₀))*U:=by
  have hRpow:0 < R^t:=Real.rpow_pos_of_pos hR _
  have hαpow:0 < α^(-s):=Real.rpow_pos_of_pos hα _
  have hMco:0 < Mc*R^t:=mul_pos hMc hRpow
  have hcp:0 < c*R^e:=mul_pos hc (Real.rpow_pos_of_pos hR _)
  have hRoot:Real.sqrt (Γc*L₁/(Mc*R^t)) ≤ 
      Real.sqrt ((Γc/Γ)*L₁*L₀)*Real.sqrt (Γ/(M*(R*α)^t))*α^((t-s)/2):=by
    have hαt:0 < α^t:=Real.rpow_pos_of_pos hα _
    have hS:Γc*L₁/(Mc*R^t) ≤  ((Γc/Γ)*L₁*L₀)*(Γ/(M*(R*α)^t))*α^(t-s):=by
      rw[Real.mul_rpow hR.le hα.le,Real.rpow_sub hα]
      rw[hK] at hMret
      -- direct denominator cancellation with the real retained mass
      have hInv:1/Mc ≤ L₀*α^(-s)/M:=by
        apply (div_le_div_iff₀ hMc hM).mpr
        simpa[mul_comm,mul_assoc,mul_left_comm] using hMret
      have H:=mul_le_mul_of_nonneg_left hInv (show 0 ≤ Γc*L₁/R^t by positivity)
      rw[Real.rpow_neg hα.le] at H
      calc
        _ = (Γc*L₁/R^t)*(1/Mc):=by ring
        _  ≤  _:=H
        _ = _:=by field_simp [hΓ.ne',hM.ne',hRpow.ne',hαt.ne',(Real.rpow_pos_of_pos hα s).ne'] <;> ring
    have H:=Real.sqrt_le_sqrt hS
    rw[Real.sqrt_mul (by positivity : 0 ≤ (Γc/Γ)*L₁*L₀*(Γ/(M*(R*α)^t))),
      Real.sqrt_mul (by positivity : 0 ≤ (Γc/Γ)*L₁*L₀)] at H
    conv_rhs at H => rw[Real.sqrt_eq_rpow (α^(t-s)),←Real.rpow_mul hα.le,show (t-s)*(1/2:ℝ)=(t-s)/2 by ring]
    exact H
  have hMeshPow:h^((s-t)/2)*α^((t-s)/2) ≤ (2:ℝ)^w:=by
    have hP:0 < (2:ℝ)^w:=by positivity
    have he:h^((s-t)/2)*α^((t-s)/2)=((2:ℝ)^w)^((t-s)/2):=by
      rw[hMesh,Real.div_rpow hα.le hP.le,show (s-t)/2= -((t-s)/2) by ring,Real.rpow_neg hα.le,Real.rpow_neg hP.le]
      field_simp [(Real.rpow_pos_of_pos hα ((t-s)/2)).ne',(Real.rpow_pos_of_pos hP ((t-s)/2)).ne']
    rw[he]
    exact (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith : (t-s)/2 ≤ 1)).trans_eq (Real.rpow_one _)
  have hMain:M*P  ≤  Lmass*(Cmul*(Jc/(c*R^e))*Real.sqrt ((Γc/Γ)*L₁*L₀)*
        Real.sqrt (Γ/(M*(R*α)^t))*α^((t-s)/2))*L*h^((s-t)/2)*U:=by
    have hF:=mul_le_mul_of_nonneg_left hRoot (mul_nonneg hCmul (div_nonneg hJc hcp.le))
    exact hData.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hF.trans_eq (by ring)) hMass) hL) (Real.rpow_nonneg hh.le _)) hU)
  have hF:0 < Real.sqrt (Γ/(M*(R*α)^t)):=Real.sqrt_pos.2 (by positivity)
  have hF2:Real.sqrt (M^3*(R*α)^t/Γ)*Real.sqrt (Γ/(M*(R*α)^t))=M:=by
    rw[←Real.sqrt_mul (by positivity),show M^3*(R*α)^t/Γ*(Γ/(M*(R*α)^t))=M^2 by
      field_simp [hΓ.ne',hM.ne',(Real.rpow_pos_of_pos (mul_pos hR hα) t).ne'] <;> ring,Real.sqrt_sq hM.le]
  apply (le_of_mul_le_mul_right ?_ hF)
  have H:=mul_le_mul_of_nonneg_left hMain hcp.le
  have he:c*R^e*wwIncidenceQuantity (R*α) t Γ M P*Real.sqrt (Γ/(M*(R*α)^t))=(c*R^e)*(M*P):=by
    unfold wwIncidenceQuantity
    calc
      _=c*R^e*(Real.sqrt (M^3*(R*α)^t/Γ)*Real.sqrt (Γ/(M*(R*α)^t)))*P:=by ring
      _=_:=by rw[hF2];ring
  rw[he]
  refine H.trans ?_
  have hQ:0 ≤ Lmass*Cmul*Jc*L*Real.sqrt ((Γc/Γ)*L₁*L₀)*U*Real.sqrt (Γ/(M*(R*α)^t)):=by positivity
  have HE:=mul_le_mul_of_nonneg_left hMeshPow hQ
  calc
    _=Lmass*Cmul*Jc*L*Real.sqrt ((Γc/Γ)*L₁*L₀)*U*Real.sqrt (Γ/(M*(R*α)^t))*(h^((s-t)/2)*α^((t-s)/2)):=by field_simp [hc.ne',(Real.rpow_pos_of_pos hR e).ne'] <;> ring
    _ ≤ _:=HE.trans_eq (by ring)

end
end R532.OS29
