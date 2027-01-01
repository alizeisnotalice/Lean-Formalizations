module
public import R604.ActualAlternativeKernelSum

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section

theorem boundedSymbol_nonneg {n:ℕ} (m:BoundedFrequencySymbol n):0≤m.bound:=
  (norm_nonneg _).trans (m.bounded 0)

theorem actualBoundedMultiplier_norm_le {n:ℕ} (m:BoundedFrequencySymbol n) (f:AmbientL2 n):
    ‖actualBoundedMultiplier m f‖≤m.bound*‖f‖:=by
  let F:=Lp.fourierTransformₗᵢ (Ambient n) ℂ
  have H:‖boundedFrequencyMul m (F f)‖≤m.bound*‖F f‖:=by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [boundedFrequencyMul_ae m (F f)] with ξ hξ
    rw [hξ,norm_mul]
    exact mul_le_mul_of_nonneg_right (m.bounded ξ) (norm_nonneg _)
  simpa [actualBoundedMultiplier,F] using H

def actualBoundedMultiplierCLM {n:ℕ} (m:BoundedFrequencySymbol n):AmbientL2 n→L[ℂ] AmbientL2 n:=
  (actualBoundedMultiplier m).mkContinuous m.bound (actualBoundedMultiplier_norm_le m)

theorem actualBoundedMultiplierCLM_apply {n:ℕ} (m:BoundedFrequencySymbol n) (f:AmbientL2 n):
    actualBoundedMultiplierCLM m f=actualBoundedMultiplier m f:=rfl

def boundedSymbolSum {n:ℕ} {ι:Type*} (I:Finset ι) (a:ι→ℂ)
    (m:ι→BoundedFrequencySymbol n):BoundedFrequencySymbol n where
  value ξ:=∑i∈I,a i*(m i).value ξ
  measurable:=Finset.measurable_sum _ (fun i _=>measurable_const.mul (m i).measurable)
  bound:=∑i∈I,‖a i‖*(m i).bound
  bounded ξ:= (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _=>by rw [norm_mul];exact mul_le_mul_of_nonneg_left ((m i).bounded ξ) (norm_nonneg _)))

theorem ambientLp_coe_sum_smul {n:ℕ} {ι:Type*} (I:Finset ι) (a:ι→ℂ) (f:ι→AmbientL2 n):
    ((∑i∈I,a i • f i:AmbientL2 n):Ambient n→ℂ)=ᵐ[volume] fun x=>∑i∈I,a i*f i x:=by
  have h:∀ᵐx:Ambient n∂volume,∀i∈I,((a i • f i:AmbientL2 n):Ambient n→ℂ) x=a i*f i x:=
    (ae_ball_iff I.finite_toSet.countable).mpr (fun i _=>Lp.coeFn_smul _ _)
  filter_upwards [Lp.coeFn_finsetSum I (fun i=>a i • f i),h] with x hx h
  rw [hx,Finset.sum_apply]
  exact Finset.sum_congr rfl h

theorem boundedSymbolSum_actual {n:ℕ} {ι:Type*} (I:Finset ι) (a:ι→ℂ)
    (m:ι→BoundedFrequencySymbol n) (f:AmbientL2 n):
    actualBoundedMultiplier (boundedSymbolSum I a m) f=
      ∑i∈I,a i • actualBoundedMultiplier (m i) f:=by
  let F:=Lp.fourierTransformₗᵢ (Ambient n) ℂ
  apply F.injective
  rw [map_sum]
  simp only [map_smul]
  apply Lp.ext
  have hM:∀ᵐξ:Ambient n∂volume,∀i∈I,(F (actualBoundedMultiplier (m i) f):AmbientL2 n) ξ=(m i).value ξ*(F f:AmbientL2 n) ξ:=
    (ae_ball_iff I.finite_toSet.countable).mpr (fun i _=>actualBoundedMultiplier_fourier_ae (m i) f)
  filter_upwards [actualBoundedMultiplier_fourier_ae (boundedSymbolSum I a m) f,
    ambientLp_coe_sum_smul I a (fun i=>F (actualBoundedMultiplier (m i) f)),hM] with ξ hL hR hM
  change ((𝓕 (actualBoundedMultiplier (boundedSymbolSum I a m) f):AmbientL2 n):Ambient n→ℂ) ξ=_
  rw [hL,hR]
  change (∑i∈I,a i*(m i).value ξ)*(F f:AmbientL2 n) ξ=∑i∈I,a i*((F (actualBoundedMultiplier (m i) f):AmbientL2 n) ξ)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i hi=>by rw [hM i hi];ring)

def actualAlternativeOperator {n s d K:ℕ} (I:Fin K→Fin s→Finset (Fin d))
    (J:Fin d→Fin K) (B:ℝ) (hB:1≤B) (w:Fin d→Ambient n) (c:Fin d→ℝ):BoundedFrequencySymbol n:=
  boundedSymbolSum (alternativeTermFamily K) (fun S=>-((-1:ℂ)^S.card))
    (fun S=>alternativeTermOperator I J S B hB w c)

theorem actualAlternativeOperator_value {n s d K:ℕ} (I:Fin K→Fin s→Finset (Fin d))
    (J:Fin d→Fin K) (B:ℝ) (hB:1≤B)
    (w:Fin d→Ambient n) (c:Fin d→ℝ) (v:Fin s→Ambient n) (r:Fin s→ℝ) (ξ:Ambient n)
    (hPart:∀σ i j,j∈I σ i→J j=σ)
    (hExp:∀σ i,r i • v i=∑j∈I σ i,c j • w j):
    (actualAlternativeOperator I J B hB w c).value ξ=
      (∏i:Fin s,smoothMainCutoff (r i*⟪ξ,v i⟫_ℝ))*
        (1-∏σ:Fin K,(1-alternativeExtraProduct J B w c σ ξ)):=by
  rw [alternative_product_expansion,Finset.mul_sum]
  unfold actualAlternativeOperator
  change (∑S∈alternativeTermFamily K,-((-1:ℂ)^S.card)*(alternativeTermOperator I J S B hB w c).value ξ)=_
  apply Finset.sum_congr rfl
  intro S hS
  rw [alternativeTermOperator_value I J S B hB (alternativeTermFamily_nonempty hS) w c v r ξ hPart hExp]
  ring

theorem actualAlternativeOperator_physical {n s d K:ℕ} (I:Fin K→Fin s→Finset (Fin d))
    (J:Fin d→Fin K) (B:ℝ) (hB:1≤B) (w:Fin d→Ambient n) (c:Fin d→ℝ)
    (f:AmbientPacket n):
    (actualBoundedMultiplier (actualAlternativeOperator I J B hB w c) (f.toLp 2):Ambient n→ℂ)=ᵐ[volume]
      alternativePhysicalSum I J B hB w c f:=by
  unfold actualAlternativeOperator
  rw [boundedSymbolSum_actual]
  have hAll:∀ᵐx:Ambient n∂volume,∀S∈alternativeTermFamily K,
    (actualBoundedMultiplier (alternativeTermOperator I J S B hB w c) (f.toLp 2):Ambient n→ℂ) x=
       ∫t,substitutionKernel (alternativeTermList I S) B hB t*
          f (x-formalLinear (fun j=>alternativeTermCoeff J S c j • w j) t):=
    (ae_ball_iff (alternativeTermFamily K).finite_toSet.countable).mpr
      (fun S _=>substitutionCutoffOp_physical _ _ _ _ _ f)
  filter_upwards [ambientLp_coe_sum_smul (alternativeTermFamily K) (fun S=>-((-1:ℂ)^S.card))
    (fun S=>actualBoundedMultiplier (alternativeTermOperator I J S B hB w c) (f.toLp 2)),hAll] with x hx hAll
  rw [hx]
  unfold alternativePhysicalSum
  apply Finset.sum_congr rfl
  intro S hS
  rw [hAll S hS]

end
end R604
