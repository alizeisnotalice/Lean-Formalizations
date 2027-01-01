module
public import R604.ActualJointDerivative

@[expose] public section
namespace R604
open Set Metric MeasureTheory FourierTransform
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap
noncomputable section

def jointCoord (d:ℕ) (i:Fin d):Ambient d→L[ℝ] ℝ:=PiLp.proj 2 (fun _:Fin d=>ℝ) i

theorem jointCoord_apply {d:ℕ} (i:Fin d) (x:Ambient d):jointCoord d i x=x i:=rfl

theorem jointCoord_norm {d:ℕ} (i:Fin d):‖jointCoord d i‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [jointCoord_apply,one_mul]
  exact PiLp.norm_apply_le x i

def jointFormalFactor {s d:ℕ} : Fin s⊕Fin d→LinePacket:=
  Sum.elim (fun _=>smoothMainCutoff) (fun _=>smoothExtraCutoff)

def jointFormalMap {s d:ℕ} (a:Fin s→Ambient d→L[ℝ] ℝ) (B:ℝ):
    Fin s⊕Fin d→Ambient d→L[ℝ] ℝ:=
  Sum.elim a (fun i=>B⁻¹ • jointCoord d i)

def jointFormalValue {s d:ℕ} (a:Fin s→Ambient d→L[ℝ] ℝ) (B:ℝ) (y:Ambient d):ℂ:=
  ∏i:Fin s⊕Fin d,jointFormalFactor i (jointFormalMap a B i y)

theorem jointFormalValue_apply {s d:ℕ} (a:Fin s→Ambient d→L[ℝ] ℝ)
    (B:ℝ) (y:Ambient d):
    jointFormalValue a B y=(∏i:Fin s,smoothMainCutoff (a i y))*
      (∏j:Fin d,smoothExtraCutoff (B⁻¹*y j)):=by
  rw [jointFormalValue,Fintype.prod_sum_type]
  rfl

theorem jointFormalValue_smooth {s d:ℕ} (a:Fin s→Ambient d→L[ℝ] ℝ) (B:ℝ):
    ContDiff ℝ ∞ (jointFormalValue a B):=by
  unfold jointFormalValue
  exact contDiff_prod (fun i _=>((jointFormalFactor i).smooth ⊤).comp (jointFormalMap a B i).contDiff)

theorem jointFormalValue_support {s d:ℕ} (a:Fin s→Ambient d→L[ℝ] ℝ)
    {B:ℝ} (hB:1≤B):
    tsupport (jointFormalValue a B)⊆closedBall (0:Ambient d) (2*((d:ℝ)+1)*B):=by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  have hBpos:0<B:=by linarith
  have hyC:∀i:Fin d,|y i|≤2*B:=by
    intro i
    by_contra! hi
    have H:2≤|B⁻¹*y i|:=by
      rw [abs_mul,abs_of_pos (inv_pos.mpr hBpos)]
      calc
        2=B⁻¹*(2*B):=by field_simp
        _≤B⁻¹*|y i|:=mul_le_mul_of_nonneg_left hi.le (inv_nonneg.mpr hBpos.le)
    apply hy
    rw [jointFormalValue_apply,Finset.prod_eq_zero (Finset.mem_univ i) (smoothExtraCutoff_zero H),mul_zero]
  have hNorm:‖y‖≤2*((d:ℝ)+1)*B:=by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _≤∑i:Fin d,(2*B)^2:=by
        apply Finset.sum_le_sum
        intro i hi
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (y i)) (hyC i) 2
      _=(d:ℝ)*(2*B)^2:=by simp [nsmul_eq_mul]
      _≤_:=by
        have H:(d:ℝ)≤((d:ℝ)+1)^2:=by nlinarith [sq_nonneg (d:ℝ)]
        nlinarith [mul_le_mul_of_nonneg_right H (sq_nonneg (2*B))]
  simpa [mem_closedBall,dist_zero_right] using hNorm

def jointFormalPacket {s d:ℕ} (a:Fin s→Ambient d→L[ℝ] ℝ) (B:ℝ) (hB:1≤B):
    AmbientPacket d:=
  (show HasCompactSupport (jointFormalValue a B) from IsCompact.of_isClosed_subset (isCompact_closedBall (0:Ambient d) (2*((d:ℝ)+1)*B))
      (isClosed_tsupport (jointFormalValue a B)) (jointFormalValue_support a hB)).toSchwartzMap (jointFormalValue_smooth a B)

theorem jointFormalPacket_apply {s d:ℕ} (a:Fin s→Ambient d→L[ℝ] ℝ) (B:ℝ) (hB:1≤B)
    (y:Ambient d):jointFormalPacket a B hB y=jointFormalValue a B y:=rfl

end
end R604
