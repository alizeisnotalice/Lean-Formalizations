module
public import R532.ActualWWLocalFrameCases
public import R532.ActualWWStepOnePackage
public import R532.ActualWWReferenceGamma
public import R532.ActualWWFiniteSize

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- Explicit scalar costs of the actual StepOne choice. All fixed
constants and logarithms are treated individually and no geometric
estimate is buried in this scalar ledger. -/
theorem ww_actual_stepOne_budget {J L₀ B₁ B₂ Jbucket Step Branch Jmass Γfactor Jcol L₁ C wPow Γc Γ:ℝ}
    (hJ:1440  ≤  J)(hC:0  ≤  C)(hΓ:0  <  Γ)(hΓc:0  ≤  Γc)(hΓb:Γc  ≤  Γfactor*Γ)
    (hL0:1  ≤  L₀)(hL01:L₀  ≤  J)(hB1:1  ≤  B₁)(hB11:B₁  ≤  J)(hB2:1  ≤  B₂)(hB21:B₂  ≤  J)
    (hBucket:Jbucket=B₁*B₂)(hStep:1  ≤  Step)(hStep1:Step  ≤  J)
    (hBranch:1  ≤  Branch)(hBranch1:Branch  ≤  J)
    (hMass:Jmass=L₀*B₁*Step*B₂*Jbucket*Branch)
    (hJcol:0  ≤  Jcol)(hJcol1:Jcol ≤ J)(hL1:0  ≤  L₁)(hL11:L₁ ≤ J)
    (hΓf:0  ≤  Γfactor)(hΓf1:Γfactor+1 ≤ J)
    (hW:0  ≤  wPow)(hW1:wPow  ≤  J)(hC1:49*(11+4*C) ≤ J):
    1  ≤  Jmass  ∧  Jmass  ≤  J^7  ∧  Jmass*(12*J)  ≤  J^(10:ℝ)  ∧  Jbucket  ≤  J^2  ∧ 
    (Jmass*(12*J))*(49*(11+4*C))*Jcol*J*wPow*Real.sqrt ((Γc/Γ)*L₁*L₀) ≤ J^(30:ℝ):=by
  have hJ0:0 < J:=by linarith
  have hJ1:1 ≤ J:=by linarith
  have hb:1 ≤ Jbucket:=hBucket.symm ▸ one_le_mul_of_one_le_of_one_le hB1 hB2
  have hMass1:1 ≤ Jmass:=by
    rw[hMass]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL0 hB1) hStep) hB2) hb) hBranch
  have hBucket1:Jbucket ≤ J^2:=by rw[hBucket,pow_two];exact mul_le_mul hB11 hB21 (by linarith) hJ0.le
  have hM:Jmass ≤ J^7:=by
    rw[hMass]
    calc
      _  ≤  J*J*J*J*(J^2)*J:=by gcongr
      _=_:=by ring
  have hTot:Jmass*(12*J) ≤ J^(10:ℝ):=by
    calc
      _  ≤  J^7*(J*J):=mul_le_mul hM (mul_le_mul_of_nonneg_right (by linarith: (12:ℝ) ≤ J) hJ0.le) (by positivity) (by positivity)
      _ = J^9:=by ring
      _  ≤  _:=by rw[←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have hGamma:Γc/Γ  ≤  J:= ((div_le_iff₀ hΓ).2 (hΓb.trans (mul_le_mul_of_nonneg_right (by linarith) hΓ.le)))
  have hS:Real.sqrt ((Γc/Γ)*L₁*L₀) ≤ J^2:=by
    apply le_of_sq_le_sq _ (by positivity)
    rw[Real.sq_sqrt (by positivity)]
    calc
      _  ≤  J*J*J:=by gcongr
      _ = J^3:=by ring
      _  ≤  (J^2)^2:=by rw[show (J^2)^2=J^3*J by ring];exact le_mul_of_one_le_right (by positivity) hJ1
  refine ⟨hMass1,hM,hTot,hBucket1,?_⟩
  rw[show (10:ℝ)=((10:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hTot
  rw[show (30:ℝ)=((30:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  calc
    _  ≤  J^10*J*J*J*J*J^2:=by gcongr
    _=J^16:=by ring
    _ ≤ J^30:=pow_le_pow_right₀ hJ1 (by decide)

end
end R532.OS29
