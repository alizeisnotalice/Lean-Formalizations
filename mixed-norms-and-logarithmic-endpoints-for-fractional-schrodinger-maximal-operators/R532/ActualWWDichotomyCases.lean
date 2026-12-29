module
public import R532.ActualWWThickParent

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000

/-- The exact two scalar outcomes of WW Proposition 3.10, Case A.
The cutoff P<=delta^(-t+nu) is chosen from the true DW cardinal
inequality. It treats any real t without a separate exponent premise. -/
theorem ww_actual_DW_small_or_large {d s t ν e M P U B μ:ℝ}
    (hd:0 < d)(hM:0 < M)(hP:0 ≤ P)(hU:0 < U)(hB:0 ≤ B)
    (hMlow:d^(-s+e) ≤ M)
    (hCard:P ≤ d^(s-ν)*(U/M)^2)
    (hMult:μ ≤ B*M*P/U):
    μ ≤ B*d^((s-t)/2) ∨ d^(-(3*s+t)/2+e+ν) ≤ U:=by
  let A:=d^((s-ν)/2)
  have hA:0 < A:=Real.rpow_pos_of_pos hd _
  have hRoot:Real.sqrt P ≤ A*(U/M):=by
    have H:=Real.sqrt_le_sqrt hCard
    rw [Real.sqrt_mul (Real.rpow_nonneg hd.le _),Real.sqrt_sq (div_nonneg hU.le hM.le),Real.sqrt_eq_rpow (d^(s-ν)),
      ←Real.rpow_mul hd.le,show (s-ν)*(1/2:ℝ)=(s-ν)/2 by ring] at H
    exact H
  have h1:(M/U)*Real.sqrt P ≤ A:=by
    apply (mul_le_mul_iff_of_pos_right hU).1
    calc
      _=M*Real.sqrt P:=by field_simp [hU.ne'] <;> ring
      _ ≤ M*(A*(U/M)):=mul_le_mul_of_nonneg_left hRoot hM.le
      _=_:=by field_simp [hM.ne'] <;> ring
  by_cases hSmall:P ≤ d^(-t+ν)
  · left
    have hS:Real.sqrt P ≤ d^((-t+ν)/2):=by
      have H:=Real.sqrt_le_sqrt hSmall
      rw [Real.sqrt_eq_rpow (d^(-t+ν)),←Real.rpow_mul hd.le,show (-t+ν)*(1/2:ℝ)=(-t+ν)/2 by ring] at H
      exact H
    calc
      _ ≤ B*M*P/U:=hMult
      _=B*((M/U)*Real.sqrt P)*Real.sqrt P:=by
        rw [show B*((M/U)*Real.sqrt P)*Real.sqrt P = B*M/U*(Real.sqrt P)^2 by ring,Real.sq_sqrt hP];ring
      _ ≤ B*A*d^((-t+ν)/2):=mul_le_mul (mul_le_mul_of_nonneg_left h1 hB) hS (Real.sqrt_nonneg _) (mul_nonneg hB hA.le)
      _=_:=by dsimp[A];rw [mul_assoc,←Real.rpow_add hd,show (s-ν)/2+(-t+ν)/2=(s-t)/2 by ring]
  · right
    have hR:d^((-t+ν)/2) ≤ Real.sqrt P:=by
      have H:=Real.sqrt_le_sqrt (le_of_not_ge hSmall)
      rw [Real.sqrt_eq_rpow (d^(-t+ν)),←Real.rpow_mul hd.le,show (-t+ν)*(1/2:ℝ)=(-t+ν)/2 by ring] at H
      exact H
    have hL:d^((-t+ν)/2)*M ≤ A*U:=by
      have H:=mul_le_mul_of_nonneg_right (hR.trans hRoot) hM.le
      exact H.trans_eq (by field_simp [hM.ne'] <;> ring)
    apply (mul_le_mul_iff_of_pos_left hA).1
    calc
      _=d^((-t+ν)/2)*d^(-s+e):=by
        dsimp[A];rw [←Real.rpow_add hd,←Real.rpow_add hd];congr 1;ring
      _ ≤ _:= (mul_le_mul_of_nonneg_left hMlow (Real.rpow_nonneg hd.le _)).trans hL

end
end R532.OS29
