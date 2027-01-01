module
public import R604.ActualWallL2OperatorNorm

@[expose] public section
namespace R604
open Set Filter MeasureTheory
open scoped Classical ENNReal
noncomputable section

/-- The actual final square sum in Section 9 is bounded by the
maximum of the two cell-local L² operator norms, times the square
root of the genuine projection overlap constant. -/
theorem actual_wall_local_operator_norm {n:ℕ}{β:Type*}(I:Finset β)
    (M N:β→AmbientL2 n→Ambient n→ℝ≥0∞)(g:β→AmbientL2 n)(f:AmbientL2 n)
    (C:ℝ≥0∞)(B:ℝ)(hB:0≤B)
    (hM:∀i,ennL2Size volume (M i 0)=0)(hN:∀i,ennL2Size volume (N i 0)=0)
    (hEnergy:∑i∈I,‖g i‖^2≤B*‖f‖^2):
    (∑i∈I,(ennL2Size volume (M i (g i))+C*ennL2Size volume (N i (g i)))^2)^(1/2:ℝ)≤
      max 1 C*(⨆i∈I,wallL2OperatorNorm (M i)+wallL2OperatorNorm (N i))*
      (ENNReal.ofReal B)^(1/2:ℝ)*ENNReal.ofReal ‖f‖:=by
  let F:=max 1 C
  let K:ℝ≥0∞:=⨆i∈I,wallL2OperatorNorm (M i)+wallL2OperatorNorm (N i)
  have hEach:∀i∈I,ennL2Size volume (M i (g i))+C*ennL2Size volume (N i (g i))≤
      (F*K)*ENNReal.ofReal ‖g i‖:=by
    intro i hi
    have h1:=wallL2OperatorNorm_apply (M i) (hM i) (g i)
    have h2:=wallL2OperatorNorm_apply (N i) (hN i) (g i)
    have hK:wallL2OperatorNorm (M i)+wallL2OperatorNorm (N i)≤K:=
      le_iSup_of_le i (le_iSup_of_le hi le_rfl)
    calc
      _≤wallL2OperatorNorm (M i)*ENNReal.ofReal ‖g i‖+
          C*(wallL2OperatorNorm (N i)*ENNReal.ofReal ‖g i‖):=add_le_add h1 (mul_le_mul' le_rfl h2)
      _≤F*(wallL2OperatorNorm (M i)*ENNReal.ofReal ‖g i‖)+
          F*(wallL2OperatorNorm (N i)*ENNReal.ofReal ‖g i‖):=by
        have hA:=mul_le_mul' (show (1:ℝ≥0∞)≤F from le_max_left _ _) (le_refl (wallL2OperatorNorm (M i)*ENNReal.ofReal ‖g i‖))
        simpa only [one_mul] using add_le_add hA (mul_le_mul' (show C≤F from le_max_right _ _) le_rfl)
      _=F*(wallL2OperatorNorm (M i)+wallL2OperatorNorm (N i))*ENNReal.ofReal ‖g i‖:=by rw [mul_add,add_mul];simp only [mul_assoc]
      _≤_:=mul_le_mul' (mul_le_mul' le_rfl hK) le_rfl
  have hE:∑i∈I,(ENNReal.ofReal ‖g i‖)^2≤ENNReal.ofReal B*(ENNReal.ofReal ‖f‖)^2:=by
    have H:=ENNReal.ofReal_le_ofReal hEnergy
    rw [ENNReal.ofReal_sum_of_nonneg (fun i hi=>sq_nonneg ‖g i‖),ENNReal.ofReal_mul hB,
      ENNReal.ofReal_pow (norm_nonneg f)] at H
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _)] at H
    exact H
  have hSum:∑i∈I,(ennL2Size volume (M i (g i))+C*ennL2Size volume (N i (g i)))^2≤
      (F*K)^2*(ENNReal.ofReal B*(ENNReal.ofReal ‖f‖)^2):=by
    calc
      _≤∑i∈I,((F*K)*ENNReal.ofReal ‖g i‖)^2:=Finset.sum_le_sum (fun i hi=>pow_le_pow_left' (hEach i hi) 2)
      _=(F*K)^2*∑i∈I,(ENNReal.ofReal ‖g i‖)^2:=by simp_rw [mul_pow];rw [Finset.mul_sum]
      _≤_:=mul_le_mul' le_rfl hE
  have H:=ENNReal.rpow_le_rpow hSum (by norm_num:0≤(1/2:ℝ))
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(1/2:ℝ)),ennreal_half_square,mul_assoc,F,K] using H

end
end R604
