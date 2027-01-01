module
public import R604.HelperAugmentedPsiAllRadii
public import R604.ActualGroupScaleL2

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

def jointPsiKernelBound {s:ℕ}(Ψ:AmbientPacket s):ℝ≥0∞:=
  2*ENNReal.ofReal (kernelDyadicConstant (𝓕⁻ Ψ)*(2:ℝ)^s)

theorem jointPsiKernelBound_ne_top {s:ℕ}(Ψ:AmbientPacket s):jointPsiKernelBound Ψ≠⊤:=by
  unfold jointPsiKernelBound
  finiteness

theorem actual_augmentedPsi_singleton_pointwise {n s q:ℕ}(Ψ:AmbientPacket s)
    (v:Fin s→Ambient (n+1))(u:Fin q→Ambient (n+1))(f:AmbientL2 (n+1)):
    ∀ᵐx:Ambient (n+1)∂volume,augmentedPsiMaxRat Ψ ({()}:Finset Unit) (fun _=>v) (fun _=>u) f x≤
      jointPsiKernelBound Ψ*groupMaximal ({()}:Finset Unit) (fun _=>v)
        (actualBoundedMultiplier (actualDirectionalSignProduct u) f) x:=by
  let g:=actualBoundedMultiplier (actualDirectionalSignProduct u) f
  have hAll:∀ᵐx:Ambient (n+1)∂volume,∀r:Fin s→ℚ,
      ENNReal.ofReal ‖actualBoundedMultiplier (actualAugmentedPsiSymbol Ψ v u (fun i=>(r i:ℝ))) f x‖≤
      jointPsiKernelBound Ψ*groupMaximal ({()}:Finset Unit) (fun _=>v) g x:=by
    apply ae_all_iff.mpr
    intro r
    let w:=fun i=>(r i:ℝ) • v i
    have hScale:=actual_group_labels_scaled_le ({()}:Finset Unit) (fun _=>w) (fun _=>v) (fun _ i=>(r i:ℝ))
      (fun z hz i=>rfl) g
    filter_upwards [actualAugmentedPsi_physical Ψ v u (fun i=>(r i:ℝ)) f,
      formalKernel_l2_integrable_bound w (𝓕⁻ Ψ) g,hScale] with x hx hK hScale
    rw [hx]
    exact hK.2.trans (mul_le_mul' le_rfl hScale)
  filter_upwards [hAll] with x hx
  unfold augmentedPsiMaxRat
  apply iSup_le;intro z
  apply iSup_le;intro hz
  apply iSup_le;intro r
  apply iSup_le;intro hr
  exact hx r

theorem actual_augmentedPsi_singleton_square {n s q:ℕ}(Ψ:AmbientPacket s)
    (v:Fin s→Ambient (n+1))(u:Fin q→Ambient (n+1))(f:AmbientL2 (n+1)):
    (∫⁻x,(augmentedPsiMaxRat Ψ ({()}:Finset Unit) (fun _=>v) (fun _=>u) f x)^2∂volume)≤
      (jointPsiKernelBound Ψ)^2*24^s*ENNReal.ofReal ‖f‖^2:=by
  let g:=actualBoundedMultiplier (actualDirectionalSignProduct u) f
  apply (lintegral_mono_ae ((actual_augmentedPsi_singleton_pointwise Ψ v u f).mono (fun x h=>pow_le_pow_left' h 2))).trans
  simp only [mul_pow]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (jointPsiKernelBound_ne_top Ψ))]
  have H:=groupMaximalL2_integral_square ({()}:Finset Unit) (fun _=>v) g
  have hg:ENNReal.ofReal ‖g‖≤ENNReal.ofReal ‖f‖:=ENNReal.ofReal_le_ofReal (actualDirectionalSignProduct_contraction u f)
  calc
    _≤(jointPsiKernelBound Ψ)^2*((({()}:Finset Unit).card:ℝ≥0∞)*24^s*ENNReal.ofReal ‖g‖^2):=mul_le_mul' le_rfl H
    _≤_:=by simp only [Finset.card_singleton,Nat.cast_one,one_mul,mul_assoc];gcongr

/-- Universal finite-list bound; independent of the directions,
dependent or repeated vectors, all sign orientations, and the
full independent positive radii through the continuous representatives. -/
theorem actual_augmentedPsi_finite_square {n s q:ℕ}{α:Type*}(Ψ:AmbientPacket s)(E:Finset α)
    (v:α→Fin s→Ambient (n+1))(u:α→Fin q→Ambient (n+1))(f:AmbientL2 (n+1)):
    (∫⁻x,(augmentedPsiMaxRat Ψ E v u f x)^2∂volume)≤
      (E.card:ℝ≥0∞)*(jointPsiKernelBound Ψ)^2*24^s*ENNReal.ofReal ‖f‖^2:=by
  let M:=fun z x=>augmentedPsiMaxRat Ψ ({()}:Finset Unit) (fun _=>v z) (fun _=>u z) f x
  have hPt:∀x,(augmentedPsiMaxRat Ψ E v u f x)^2≤∑z∈E,(M z x)^2:=by
    intro x
    have hS:augmentedPsiMaxRat Ψ E v u f x=⨆z∈E,M z x:=by
      unfold M
      simp only [augmentedPsiMaxRat,Finset.mem_singleton,iSup_unique,iSup_pos]
    rw [hS]
    have hM:(⨆z∈E,M z x)≤(∑z∈E,(M z x)^2)^(1/2:ℝ):=by
      apply iSup_le;intro z
      apply iSup_le;intro hz
      have hB:=Finset.single_le_sum (f:=fun z=>(M z x)^2) (fun _ _=>zero_le) hz
      have hR:=ENNReal.rpow_le_rpow hB (by norm_num:0≤(1/2:ℝ))
      rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul] at hR
      simpa using hR
    have HH:=ENNReal.rpow_le_rpow hM (by norm_num:0≤(2:ℝ))
    rw [←ENNReal.rpow_mul,show (1/2:ℝ)*2=1 by norm_num,ENNReal.rpow_one] at HH
    simpa using HH
  apply (lintegral_mono hPt).trans
  rw [lintegral_finsetSum' E (fun z _=>(augmentedPsiMaxRat_measurable Ψ ({()}:Finset Unit) (fun _=>v z) (fun _=>u z) f).aemeasurable.pow_const 2)]
  calc
    _≤∑z∈E,(jointPsiKernelBound Ψ)^2*24^s*ENNReal.ofReal ‖f‖^2:=
      Finset.sum_le_sum (fun z _=>actual_augmentedPsi_singleton_square Ψ (v z) (u z) f)
    _=_:=by rw [Finset.sum_const,nsmul_eq_mul];ac_rfl

end
end R604
