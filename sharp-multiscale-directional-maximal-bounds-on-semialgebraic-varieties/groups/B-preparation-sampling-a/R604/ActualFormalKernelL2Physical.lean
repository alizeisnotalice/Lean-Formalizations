module
public import R604.ActualFormalKernelL2Bound

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology FourierTransform SchwartzMap
noncomputable section

def formalPhysicalConv {n s:ℕ} (v:Fin s→Ambient n) (K:AmbientPacket s) (f:Ambient n→ℂ)
    (x:Ambient n):ℂ:=∫t,K t*f (x-formalLinear v t)

theorem formalPhysicalConv_ae_eq {n s:ℕ} (v:Fin s→Ambient n) (K:AmbientPacket s)
    {f g:Ambient n→ℂ} (hfg:f=ᵐ[volume]g):
    formalPhysicalConv v K f=ᵐ[volume]formalPhysicalConv v K g:=by
  filter_upwards [group_shift_ae v hfg] with x hx
  apply integral_congr_ae
  filter_upwards [hx] with t ht
  rw [formalLinear_apply,ht]

theorem formalPhysicalConv_sub_ae {n s:ℕ} (v:Fin s→Ambient (n+1)) (K:AmbientPacket s)
    (f g:AmbientL2 (n+1)):
    formalPhysicalConv v K (f-g:AmbientL2 (n+1))=ᵐ[volume]
      fun x=>formalPhysicalConv v K f x-formalPhysicalConv v K g x:=by
  filter_upwards [formalPhysicalConv_ae_eq v K (Lp.coeFn_sub f g),
    formalKernel_l2_integrable_bound v K f,formalKernel_l2_integrable_bound v K g] with x hx hf hg
  rw [hx]
  unfold formalPhysicalConv
  simp_rw [Pi.sub_apply,mul_sub]
  exact integral_sub hf.1 hg.1

/-- Exact physical convolution representation on all L², established
by genuine Schwartz density and the original pointwise finite-group
bound. No full-rank assumption on the pushforward. -/
theorem formalKernel_L2_actual {n s:ℕ} (v:Fin s→Ambient (n+1)) (K:AmbientPacket s)
    (f:AmbientL2 (n+1)):
    (actualBoundedMultiplier (formalKernelSymbol (formalLinear v) K) f:Ambient (n+1)→ℂ)=ᵐ[volume]
      formalPhysicalConv v K f:=by
  let A:=actualBoundedMultiplierCLM (formalKernelSymbol (formalLinear v) K)
  let C:ℝ≥0∞:=2*ENNReal.ofReal (kernelDyadicConstant K*(2:ℝ)^s)
  let E:Finset Unit:={()}
  let V:Unit→Fin s→Ambient (n+1):=fun _=>v
  obtain ⟨p,hp⟩:=ambientPacket_dense_seq (n+1) f
  let g:ℕ→AmbientL2 (n+1):=fun j=>(p j).toLp 2
  have hg:Tendsto g atTop (𝓝 f):=hp
  have hA:Tendsto (fun j=>A (g j)) atTop (𝓝 (A f)):=A.continuous.continuousAt.tendsto.comp hg
  obtain ⟨a,ha,hAae⟩:=(tendstoInMeasure_of_tendsto_Lp hA).exists_seq_tendsto_ae
  have hE:Tendsto (fun j=>g (a j)-f) atTop (𝓝 0):=by
    simpa using (hg.comp ha.tendsto_atTop).sub (tendsto_const_nhds (x:=f) (f:=atTop))
  have hG:=groupMaximalL2_tendsto_zero E V hE
  obtain ⟨b,hb,hGae⟩:=(tendstoInMeasure_of_tendsto_Lp hG).exists_seq_tendsto_ae
  have hAll:∀ᵐx:Ambient (n+1)∂volume,∀j,
    ENNReal.ofReal ‖A (g j) x-formalPhysicalConv v K f x‖≤C*ENNReal.ofReal ‖groupMaximalL2 E V (g j-f) x‖:=by
    apply ae_all_iff.mpr
    intro j
    have hP: (A (g j):Ambient (n+1)→ℂ)=ᵐ[volume]formalPhysicalConv v K (p j):=
      formalKernel_actualMultiplier_ae (formalLinear v) K (p j)
    have he:formalPhysicalConv v K (g j)=ᵐ[volume]formalPhysicalConv v K (p j):=
      formalPhysicalConv_ae_eq v K ((p j).coeFn_toLp (p:=2) (μ:=volume) (by norm_num))
    filter_upwards [hP,he,formalPhysicalConv_sub_ae v K (g j) f,
      formalKernel_l2_integrable_bound v K (g j-f),groupMaximalL2_norm_ae E V (g j-f)] with x hP he hSub hB hN
    rw [hP,←he,←hSub,hN]
    exact hB.2
  have hz:∀ᵐx:Ambient (n+1)∂volume,(0:AmbientL2 (n+1)) x=0:=Lp.coeFn_zero ℂ 2 volume
  filter_upwards [hAae,hGae,hAll,hz] with x hAae hGae hAll hz
  have hL:Tendsto (fun j=>ENNReal.ofReal ‖A (g (a (b j))) x-formalPhysicalConv v K f x‖) atTop
    (𝓝 (ENNReal.ofReal ‖A f x-formalPhysicalConv v K f x‖)):=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hAae.comp hb.tendsto_atTop).sub
      (tendsto_const_nhds (x:=formalPhysicalConv v K f x) (f:=atTop))).norm
  have hR0:Tendsto (fun j=>ENNReal.ofReal ‖groupMaximalL2 E V (g (a (b j))-f) x‖) atTop (𝓝 0):=by
    rw [hz] at hGae
    simpa only [norm_zero,ENNReal.ofReal_zero,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hGae.norm
  have hC:C≠⊤:=by dsimp [C];finiteness
  have hR:Tendsto (fun j=>C*ENNReal.ofReal ‖groupMaximalL2 E V (g (a (b j))-f) x‖) atTop (𝓝 0):=by
    simpa only [Function.comp_def,mul_zero] using (ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp hR0
  have H:=le_of_tendsto_of_tendsto' hL hR (fun j=>hAll (a (b j)))
  have H':‖A f x-formalPhysicalConv v K f x‖=0:=
    le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm H bot_le)) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp H')

end
end R604
