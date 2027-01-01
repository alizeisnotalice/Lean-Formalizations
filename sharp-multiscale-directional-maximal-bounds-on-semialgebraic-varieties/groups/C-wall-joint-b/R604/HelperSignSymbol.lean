module
public import R604.PublicPaperVocabulary
public import R604.ActualAlternativeMultiplier

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 1000000

-- Source declaration relocated unchanged to PublicPaperVocabulary: actualComplexSign

-- Source declaration relocated unchanged to PublicPaperVocabulary: actualComplexSign_measurable

-- Source declaration relocated unchanged to PublicPaperVocabulary: actualComplexSign_norm

theorem actualComplexSign_pos {x:ℝ}(h:0<x):actualComplexSign x=1:=by simp [actualComplexSign,h]
theorem actualComplexSign_neg {x:ℝ}(h:x<0):actualComplexSign x= -1:=by simp [actualComplexSign,h,not_lt_of_ge h.le]
theorem actualComplexSign_zero:actualComplexSign 0=0:=by simp [actualComplexSign]

-- Source declaration relocated unchanged to PublicPaperVocabulary: actualDirectionalSign

-- Source declaration relocated unchanged to PublicPaperVocabulary: actualDirectionalSignProduct

theorem actualDirectionalSignProduct_value {n q:ℕ}(u:Fin q→Ambient n)(ξ:Ambient n):
    (actualDirectionalSignProduct u).value ξ=∏j:Fin q,actualComplexSign ⟪ξ,u j⟫_ℝ:=rfl

theorem actualDirectionalSignProduct_contraction {n q:ℕ}(u:Fin q→Ambient n)(f:AmbientL2 n):
    ‖actualBoundedMultiplier (actualDirectionalSignProduct u) f‖≤‖f‖:=by
  simpa only [show (actualDirectionalSignProduct u).bound=1 from rfl,one_mul] using
    actualBoundedMultiplier_norm_le (actualDirectionalSignProduct u) f

theorem actualBoundedMultiplier_mul_comp {n:ℕ}(m l:BoundedFrequencySymbol n)(f:AmbientL2 n):
    actualBoundedMultiplier (m.mul l) f=actualBoundedMultiplier m (actualBoundedMultiplier l f):=by
  let F:=Lp.fourierTransformₗᵢ (Ambient n) ℂ
  apply F.injective
  apply Lp.ext
  filter_upwards [actualBoundedMultiplier_fourier_ae (m.mul l) f,
    actualBoundedMultiplier_fourier_ae m (actualBoundedMultiplier l f),
    actualBoundedMultiplier_fourier_ae l f] with ξ h₁ h₂ h₃
  change ((𝓕 (actualBoundedMultiplier (m.mul l) f)):AmbientL2 n) ξ=((𝓕 (actualBoundedMultiplier m (actualBoundedMultiplier l f))):AmbientL2 n) ξ
  rw [h₁,h₂,h₃]
  change (m.value ξ*l.value ξ)*(F f:AmbientL2 n) ξ=m.value ξ*(l.value ξ*(F f:AmbientL2 n) ξ)
  ring

theorem actualDirectionalSignProduct_stable {n q:ℕ}(u w:Fin q→Ambient n)(ξ:Ambient n)
    (h:∀j,actualComplexSign ⟪ξ,u j⟫_ℝ=actualComplexSign ⟪ξ,w j⟫_ℝ):
    (actualDirectionalSignProduct u).value ξ=(actualDirectionalSignProduct w).value ξ:=by
  simp_rw [actualDirectionalSignProduct_value,h]

end
end R604
