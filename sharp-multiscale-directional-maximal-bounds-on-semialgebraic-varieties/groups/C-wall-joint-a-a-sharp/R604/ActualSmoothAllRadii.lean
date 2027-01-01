module
public import R604.ActualUniformRadiusContinuity

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal Topology InnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

theorem smoothPacket_radius_continuous {n s:ℕ}(v:Fin s→Ambient n)(p:AmbientPacket n)(x:Ambient n):
    Continuous (fun r:Fin s→ℝ=>formalPhysicalConv (fun i=>r i • v i) (smoothTensorKernel s) p x):=by
  simp only [formalPhysicalConv,formalLinear_apply]
  apply continuous_of_dominated (bound:=fun t:Ambient s=>‖smoothTensorKernel s t‖*SchwartzMap.seminorm ℝ 0 0 p)
  · intro r
    exact (show Continuous (fun t:Ambient s=>smoothTensorKernel s t*p (x-∑i:Fin s,t i • (r i • v i))) by fun_prop).aestronglyMeasurable
  · intro r
    filter_upwards [] with t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ p _) (norm_nonneg _)
  · exact (smoothTensorKernel s).integrable.norm.mul_const _
  · filter_upwards [] with t
    fun_prop

theorem actual_smooth_radius_continuous_rep {n s:ℕ}(v:Fin s→Ambient (n+1))(f:AmbientL2 (n+1)):
    ∃R:(Fin s→ℝ)→Ambient (n+1)→ℂ,
      (∀r,(actualBoundedMultiplier (actualSmoothGroupSymbol v r) f:Ambient (n+1)→ℂ)=ᵐ[volume]R r)∧
      ∀ᵐx:Ambient (n+1)∂volume,Continuous (fun r=>R r x):=by
  let A:=fun r:Fin s→ℝ=>actualBoundedMultiplierCLM (actualSmoothGroupSymbol v r)
  let U:=fun (r:Fin s→ℝ)(p:AmbientPacket (n+1)) x=>formalPhysicalConv (fun i=>r i • v i) (smoothTensorKernel s) p x
  let C:ℝ≥0∞:=2*ENNReal.ofReal (kernelDyadicConstant (smoothTensorKernel s)*(2:ℝ)^s)
  apply actual_uniform_group_continuous_family ({()}:Finset Unit) (fun _=>v) A U C (by unfold C;finiteness)
  · intro r p
    dsimp [A,U]
    rw [actualBoundedMultiplierCLM_apply,actualBoundedMultiplier_congr _ _ (smoothGroupSymbol_tensor v r)]
    exact formalKernel_actualMultiplier_ae _ _ _
  · intro r p q x
    dsimp [U]
    unfold formalPhysicalConv
    simp only [SchwartzMap.sub_apply,mul_sub]
    exact integral_sub (packetPhysicalKernel_integrable _ _ _ _) (packetPhysicalKernel_integrable _ _ _ _)
  · intro r p x
    exact (formalKernel_group_majorant (fun i=>r i • v i) p (smoothTensorKernel s) x).trans
      (mul_le_mul' le_rfl (groupMaximal_packet_scaled_le v r p x))
  · exact smoothPacket_radius_continuous v

theorem actual_continuous_radius_sup_rat {s:ℕ}(R:(Fin s→ℝ)→ℂ)(hR:Continuous R):
    (⨆r:Fin s→ℝ,⨆(_:∀i,0<r i),ENNReal.ofReal ‖R r‖)=
      ⨆r:Fin s→ℚ,⨆(_:∀i,0<r i),ENNReal.ofReal ‖R (fun i=>(r i:ℝ))‖:=by
  let M:ℝ≥0∞:=⨆r:Fin s→ℚ,⨆(_:∀i,0<r i),ENNReal.ofReal ‖R (fun i=>(r i:ℝ))‖
  apply le_antisymm
  · apply iSup_le;intro r
    apply iSup_le;intro hr
    by_contra! hn
    have hD:DenseRange (fun q:Fin s→ℚ=>fun i=>(q i:ℝ)):=DenseRange.piMap (fun _=>Rat.denseRange_cast)
    let O: Set (Fin s→ℝ):={u|M<ENNReal.ofReal ‖R u‖}∩ ⋂ i:Fin s,{u|0<u i}
    have hO:IsOpen O:=by
      apply (isOpen_lt continuous_const (ENNReal.continuous_ofReal.comp hR.norm)).inter
      exact isOpen_iInter_of_finite (fun i=>isOpen_lt continuous_const (continuous_apply i))
    have hrO:r∈O:=⟨hn,mem_iInter.mpr hr⟩
    obtain ⟨q,hq⟩:=hD.exists_mem_open hO ⟨r,hrO⟩
    have hqpos:∀i,0<q i:=fun i=>by have hh : (0:ℝ)<(q i:ℝ):=mem_iInter.mp hq.2 i;exact_mod_cast hh
    have hle:ENNReal.ofReal ‖R (fun i=>(q i:ℝ))‖≤M:=
      le_iSup_of_le q (le_iSup (fun _:∀i,0<q i=>ENNReal.ofReal ‖R (fun i=>(q i:ℝ))‖) hqpos)
    exact (not_lt_of_ge hle hq.1)
  · apply iSup_le;intro q
    apply iSup_le;intro hq
    exact le_iSup_of_le (fun i=>(q i:ℝ)) (le_iSup (fun _:∀i,0<(q i:ℝ)=>ENNReal.ofReal ‖R (fun i=>(q i:ℝ))‖) (fun i=>by exact_mod_cast hq i))

/-- Full original smooth maximal function uses genuine representatives
continuous in the independent positive real radii (on a common AE set).
Its square integral is exactly the countable rational representative. -/
theorem actual_smooth_all_real_radii {n s:ℕ}{α:Type*}(E:Finset α)(v:α→Fin s→Ambient (n+1))(f:AmbientL2 (n+1)):
    ∃R:α→(Fin s→ℝ)→Ambient (n+1)→ℂ,
      (∀z r,(actualBoundedMultiplier (actualSmoothGroupSymbol (v z) r) f:Ambient (n+1)→ℂ)=ᵐ[volume]R z r)∧
      ∀ᵐx:Ambient (n+1)∂volume,(∀z∈E,Continuous (fun r=>R z r x))∧
        (⨆z∈E,⨆r:Fin s→ℝ,⨆(_:∀i,0<r i),ENNReal.ofReal ‖R z r x‖)=smoothGroupMaxRat E v f x:=by
  choose R hR hCont using (fun z:α=>actual_smooth_radius_continuous_rep (v z) f)
  refine ⟨R,hR,?_⟩
  have hContAll:∀ᵐx:Ambient (n+1)∂volume,∀z∈E,Continuous (fun r=>R z r x):=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun z _=>hCont z)
  have hRatAll:∀ᵐx:Ambient (n+1)∂volume,∀z∈E,∀r:Fin s→ℚ,
    actualBoundedMultiplier (actualSmoothGroupSymbol (v z) (fun i=>(r i:ℝ))) f x=R z (fun i=>(r i:ℝ)) x:=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun z _=>ae_all_iff.mpr (fun r=>hR z (fun i=>(r i:ℝ))))
  filter_upwards [hContAll,hRatAll] with x hC hRat
  refine ⟨hC,?_⟩
  unfold smoothGroupMaxRat
  congr 1;funext z
  congr 1;funext hz
  rw [actual_continuous_radius_sup_rat _ (hC z hz)]
  congr 1;funext r
  congr 1;funext _
  rw [hRat z hz r]

end
end R604
