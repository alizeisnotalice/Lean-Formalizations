module
public import R604.HelperJointPsiSymbol
public import R604.ActualSubstitutionKernel

@[expose] public section
namespace R604
open Set Metric MeasureTheory FourierTransform
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

def jointPsiLinearMap {s d:ℕ}(a:Fin s→Ambient d→L[ℝ] ℝ):Ambient d→L[ℝ] Ambient s:=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin s=>ℝ)).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi a)

theorem jointPsiLinearMap_coord {s d:ℕ}(a:Fin s→Ambient d→L[ℝ] ℝ)(x:Ambient d)(i:Fin s):
    jointPsiLinearMap a x i=a i x:=rfl

theorem jointPsiLinearMap_bound {s d:ℕ}(a:Fin s→Ambient d→L[ℝ] ℝ){Q:ℝ}(hQ:0≤Q)(ha:∀i,‖a i‖≤Q):
    ‖jointPsiLinearMap a‖≤((s:ℝ)+1)*Q:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _≤∑i:Fin s,(Q*‖x‖)^2:=by
      apply Finset.sum_le_sum
      intro i hi
      rw [jointPsiLinearMap_coord]
      have h:‖a i x‖≤Q*‖x‖:=(ContinuousLinearMap.le_opNorm (a i) x).trans (mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _))
      simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) h 2
    _=(s:ℝ)*(Q*‖x‖)^2:=by simp [nsmul_eq_mul]
    _≤_:=by
      have H:(s:ℝ)≤((s:ℝ)+1)^2:=by nlinarith [sq_nonneg (s:ℝ)]
      nlinarith [mul_le_mul_of_nonneg_right H (sq_nonneg (Q*‖x‖))]

def jointPsiFormalValue {s d:ℕ}(Ψ:AmbientPacket s)(a:Fin s→Ambient d→L[ℝ] ℝ)(B:ℝ)(y:Ambient d):ℂ:=
  Ψ (jointPsiLinearMap a y)*∏j:Fin d,smoothExtraCutoff (B⁻¹*y j)

theorem jointPsiFormalValue_smooth {s d:ℕ}(Ψ:AmbientPacket s)(a:Fin s→Ambient d→L[ℝ] ℝ)(B:ℝ):
    ContDiff ℝ ∞ (jointPsiFormalValue Ψ a B):=by
  apply ((Ψ.smooth ⊤).comp (jointPsiLinearMap a).contDiff).mul
  apply contDiff_prod
  intro i hi
  exact (smoothExtraCutoff.smooth ⊤).comp (((B⁻¹:ℝ) • jointCoord d i):Ambient d→L[ℝ]ℝ).contDiff

theorem jointPsiFormalValue_support {s d:ℕ}(Ψ:AmbientPacket s)(a:Fin s→Ambient d→L[ℝ] ℝ)
    {B:ℝ}(hB:1≤B):
    tsupport (jointPsiFormalValue Ψ a B)⊆closedBall (0:Ambient d) (2*((d:ℝ)+1)*B):=by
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
    rw [jointPsiFormalValue,Finset.prod_eq_zero (Finset.mem_univ i) (smoothExtraCutoff_zero H),mul_zero]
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

def jointPsiFormalPacket {s d:ℕ}(Ψ:AmbientPacket s)(a:Fin s→Ambient d→L[ℝ] ℝ)(B:ℝ)(hB:1≤B):
    AmbientPacket d:=
  (show HasCompactSupport (jointPsiFormalValue Ψ a B) from IsCompact.of_isClosed_subset (isCompact_closedBall (0:Ambient d) (2*((d:ℝ)+1)*B))
      (isClosed_tsupport _) (jointPsiFormalValue_support Ψ a hB)).toSchwartzMap (jointPsiFormalValue_smooth Ψ a B)

theorem jointPsiFormalPacket_apply {s d:ℕ}(Ψ:AmbientPacket s)(a:Fin s→Ambient d→L[ℝ] ℝ)(B:ℝ)(hB:1≤B)(y:Ambient d):
    jointPsiFormalPacket Ψ a B hB y=jointPsiFormalValue Ψ a B y:=rfl

end
end R604
