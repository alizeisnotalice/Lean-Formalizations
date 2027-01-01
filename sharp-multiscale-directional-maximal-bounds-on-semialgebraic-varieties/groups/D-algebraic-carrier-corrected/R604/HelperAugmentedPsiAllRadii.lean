module
public import R604.HelperJointPsiAlternative
public import R604.ActualSmoothAllRadii

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal Topology InnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1400000

def augmentedPsiMaxRat {n s q:ℕ}{α:Type*}(Ψ:AmbientPacket s)(E:Finset α)
    (v:α→Fin s→Ambient n)(u:α→Fin q→Ambient n)(f:AmbientL2 n)(x:Ambient n):ℝ≥0∞:=
  ⨆z∈E,⨆r:Fin s→ℚ,⨆(_:∀i,0<r i),ENNReal.ofReal ‖actualBoundedMultiplier
    (actualAugmentedPsiSymbol Ψ (v z) (u z) (fun i=>(r i:ℝ))) f x‖

theorem augmentedPsiMaxRat_measurable {n s q:ℕ}{α:Type*}(Ψ:AmbientPacket s)(E:Finset α)
    (v:α→Fin s→Ambient n)(u:α→Fin q→Ambient n)(f:AmbientL2 n):
    Measurable (augmentedPsiMaxRat Ψ E v u f):=by
  unfold augmentedPsiMaxRat
  apply Measurable.biSup (E:Set α) E.finite_toSet.countable
  intro z hz
  apply Measurable.iSup;intro r
  apply Measurable.iSup;intro hr
  exact (Lp.stronglyMeasurable _).measurable.norm.ennreal_ofReal

theorem jointPsiPacket_radius_continuous {n s:ℕ}(Ψ:AmbientPacket s)(v:Fin s→Ambient n)(p:AmbientPacket n)(x:Ambient n):
    Continuous (fun r:Fin s→ℝ=>formalPhysicalConv (fun i=>r i • v i) (𝓕⁻ Ψ) p x):=by
  simp only [formalPhysicalConv,formalLinear_apply]
  apply continuous_of_dominated (bound:=fun t:Ambient s=>‖(𝓕⁻ Ψ) t‖*SchwartzMap.seminorm ℝ 0 0 p)
  · intro r
    exact (show Continuous (fun t:Ambient s=>(𝓕⁻ Ψ) t*p (x-∑i:Fin s,t i • (r i • v i))) by fun_prop).aestronglyMeasurable
  · intro r
    filter_upwards [] with t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ p _) (norm_nonneg _)
  · exact (𝓕⁻ Ψ).integrable.norm.mul_const _
  · filter_upwards [] with t
    fun_prop

theorem actual_jointPsi_radius_continuous_rep {n s:ℕ}(Ψ:AmbientPacket s)(v:Fin s→Ambient (n+1))(f:AmbientL2 (n+1)):
    ∃R:(Fin s→ℝ)→Ambient (n+1)→ℂ,
      (∀r,(actualBoundedMultiplier (actualJointPsiSymbol Ψ v r) f:Ambient (n+1)→ℂ)=ᵐ[volume]R r)∧
      ∀ᵐx:Ambient (n+1)∂volume,Continuous (fun r=>R r x):=by
  let A:=fun r:Fin s→ℝ=>actualBoundedMultiplierCLM (actualJointPsiSymbol Ψ v r)
  let U:=fun (r:Fin s→ℝ)(p:AmbientPacket (n+1)) x=>formalPhysicalConv (fun i=>r i • v i) (𝓕⁻ Ψ) p x
  let C:ℝ≥0∞:=2*ENNReal.ofReal (kernelDyadicConstant (𝓕⁻ Ψ)*(2:ℝ)^s)
  apply actual_uniform_group_continuous_family ({()}:Finset Unit) (fun _=>v) A U C (by unfold C;finiteness)
  · intro r p
    dsimp [A,U]
    rw [actualBoundedMultiplierCLM_apply,actualBoundedMultiplier_symbol_congr _ _ (actualJointPsiSymbol_as_formal Ψ v r)]
    exact formalKernel_actualMultiplier_ae _ _ _
  · intro r p q x
    dsimp [U]
    unfold formalPhysicalConv
    simp only [SchwartzMap.sub_apply,mul_sub]
    exact integral_sub (packetPhysicalKernel_integrable _ _ _ _) (packetPhysicalKernel_integrable _ _ _ _)
  · intro r p x
    exact (formalKernel_group_majorant (fun i=>r i • v i) p (𝓕⁻ Ψ) x).trans
      (mul_le_mul' le_rfl (groupMaximal_packet_scaled_le v r p x))
  · exact jointPsiPacket_radius_continuous Ψ v

theorem actual_augmentedPsi_radius_continuous_rep {n s q:ℕ}(Ψ:AmbientPacket s)(v:Fin s→Ambient (n+1))
    (u:Fin q→Ambient (n+1))(f:AmbientL2 (n+1)):
    ∃R:(Fin s→ℝ)→Ambient (n+1)→ℂ,
      (∀r,(actualBoundedMultiplier (actualAugmentedPsiSymbol Ψ v u r) f:Ambient (n+1)→ℂ)=ᵐ[volume]R r)∧
      ∀ᵐx:Ambient (n+1)∂volume,Continuous (fun r=>R r x):=by
  simpa only [actualAugmentedPsiSymbol,actualBoundedMultiplier_mul_comp] using
    actual_jointPsi_radius_continuous_rep Ψ v (actualBoundedMultiplier (actualDirectionalSignProduct u) f)

theorem actual_augmentedPsi_all_real_radii {n s q:ℕ}{α:Type*}(Ψ:AmbientPacket s)(E:Finset α)
    (v:α→Fin s→Ambient (n+1))(u:α→Fin q→Ambient (n+1))(f:AmbientL2 (n+1)):
    ∃R:α→(Fin s→ℝ)→Ambient (n+1)→ℂ,
      (∀z r,(actualBoundedMultiplier (actualAugmentedPsiSymbol Ψ (v z) (u z) r) f:Ambient (n+1)→ℂ)=ᵐ[volume]R z r)∧
      ∀ᵐx:Ambient (n+1)∂volume,(∀z∈E,Continuous (fun r=>R z r x))∧
      (⨆z∈E,⨆r:Fin s→ℝ,⨆(_:∀i,0<r i),ENNReal.ofReal ‖R z r x‖)=augmentedPsiMaxRat Ψ E v u f x:=by
  choose R hR hCont using fun z:α=>actual_augmentedPsi_radius_continuous_rep Ψ (v z) (u z) f
  refine ⟨R,hR,?_⟩
  have hContAll:∀ᵐx:Ambient (n+1)∂volume,∀z∈E,Continuous (fun r=>R z r x):=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun z _=>hCont z)
  have hRatAll:∀ᵐx:Ambient (n+1)∂volume,∀z∈E,∀r:Fin s→ℚ,
    actualBoundedMultiplier (actualAugmentedPsiSymbol Ψ (v z) (u z) (fun i=>(r i:ℝ))) f x=R z (fun i=>(r i:ℝ)) x:=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun z _=>ae_all_iff.mpr (fun r=>hR z (fun i=>(r i:ℝ))))
  filter_upwards [hContAll,hRatAll] with x hC hRat
  refine ⟨hC,?_⟩
  unfold augmentedPsiMaxRat
  congr 1;funext z
  congr 1;funext hz
  rw [actual_continuous_radius_sup_rat _ (hC z hz)]
  congr 1;funext r
  congr 1;funext _
  rw [hRat z hz r]

end
end R604
