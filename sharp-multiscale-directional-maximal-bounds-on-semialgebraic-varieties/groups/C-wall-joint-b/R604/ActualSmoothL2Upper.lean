module
public import R604.ActualFormalKernelL2Physical

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section

theorem actualBoundedMultiplier_congr {n:ℕ} (m k:BoundedFrequencySymbol n)
    (h:∀ξ,m.value ξ=k.value ξ) (f:AmbientL2 n):
    actualBoundedMultiplier m f=actualBoundedMultiplier k f:=by
  apply (Lp.fourierTransformₗᵢ (Ambient n) ℂ).injective
  apply Lp.ext
  filter_upwards [actualBoundedMultiplier_fourier_ae m f,actualBoundedMultiplier_fourier_ae k f] with ξ hm hk
  change ((𝓕 (actualBoundedMultiplier m f):AmbientL2 n):Ambient n→ℂ) ξ=((𝓕 (actualBoundedMultiplier k f):AmbientL2 n):Ambient n→ℂ) ξ
  rw [hm,hk,h ξ]

theorem actualSmoothGroup_L2_physical {n s:ℕ} (v:Fin s→Ambient (n+1)) (r:Fin s→ℝ)
    (f:AmbientL2 (n+1)):
    (actualBoundedMultiplier (actualSmoothGroupSymbol v r) f:Ambient (n+1)→ℂ)=ᵐ[volume]
      formalPhysicalConv (fun i=>r i • v i) (smoothTensorKernel s) f:=by
  rw [actualBoundedMultiplier_congr _ _ (smoothGroupSymbol_tensor v r)]
  exact formalKernel_L2_actual _ _ _

theorem actualSmoothGroup_L2_upper (n s:ℕ):
    ∃C:ℝ≥0∞,C≠⊤∧∀(v:Fin s→Ambient (n+1)) (r:Fin s→ℝ) (f:AmbientL2 (n+1)),
      ∀ᵐx:Ambient (n+1)∂volume,ENNReal.ofReal ‖actualBoundedMultiplier (actualSmoothGroupSymbol v r) f x‖≤
        C*groupMaximal ({()}:Finset Unit) (fun _=>v) f x:=by
  let C:=2*ENNReal.ofReal (kernelDyadicConstant (smoothTensorKernel s)*(2:ℝ)^s)
  have hC:C≠⊤:=by dsimp [C];finiteness
  refine ⟨C,hC,fun v r f=>?_⟩
  apply actual_group_comparison_density ({()}:Finset Unit) (fun _=>v)
    (actualBoundedMultiplierCLM (actualSmoothGroupSymbol v r)) C hC _ f
  intro p
  rw [actualBoundedMultiplierCLM_apply,actualBoundedMultiplier_congr _ _ (smoothGroupSymbol_tensor v r)]
  filter_upwards [formalKernel_actualMultiplier_ae (formalLinear (fun i=>r i • v i)) (smoothTensorKernel s) p] with x hx
  rw [hx]
  apply (formalKernel_group_majorant (fun i=>r i • v i) p (smoothTensorKernel s) x).trans
  exact mul_le_mul' le_rfl (groupMaximal_packet_scaled_le v r p x)

/-- The finite alternative construction extends with exactly the
same polynomial coefficient to unrestricted L² inputs, every fixed
original radius vector. Countable radius suprema use a single a.e.
set by ae_all. -/
theorem actualAlternative_L2_upper (n s d K:ℕ):
    ∃N:ℕ,∃C:ℝ,0<C∧∀(I:Fin K→Fin s→Finset (Fin d)) (J:Fin d→Fin K) (B:ℝ) (hB:1≤B)
      (w:Fin d→Ambient (n+1)) (c:Fin d→ℝ) (f:AmbientL2 (n+1)),
      ∀ᵐx:Ambient (n+1)∂volume,ENNReal.ofReal ‖actualBoundedMultiplier (actualAlternativeOperator I J B hB w c) f x‖≤
        ENNReal.ofReal (C*B^N)*groupMaximal ({()}:Finset Unit) (fun _=>w) f x:=by
  obtain ⟨N,C,hC,H⟩:=alternativePhysicalSum_majorant (n+1) s d K
  refine ⟨N,C,hC,fun I J B hB w c f=>?_⟩
  apply actual_group_comparison_density ({()}:Finset Unit) (fun _=>w)
    (actualBoundedMultiplierCLM (actualAlternativeOperator I J B hB w c)) (ENNReal.ofReal (C*B^N)) ENNReal.ofReal_ne_top _ f
  intro p
  rw [actualBoundedMultiplierCLM_apply]
  filter_upwards [actualAlternativeOperator_physical I J B hB w c p] with x hx
  rw [hx]
  exact H I J B hB w c p x

end
end R604
