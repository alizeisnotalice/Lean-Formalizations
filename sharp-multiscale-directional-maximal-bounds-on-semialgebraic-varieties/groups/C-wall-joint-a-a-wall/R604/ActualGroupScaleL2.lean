module
public import R604.ActualGroupScalePacket
public import R604.ActualGroupL2Density
public import R604.ActualUniformGroupDensity

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem groupMaximal_packet_labels_scaled_le {n s:ℕ}{α:Type*}(E:Finset α)
    (v w:α→Fin s→Ambient n)(c:α→Fin s→ℝ)
    (h:∀z∈E,∀i,v z i=c z i • w z i)(p:AmbientPacket n)(x:Ambient n):
    groupMaximal E v p x≤groupMaximal E w p x:=by
  unfold groupMaximal
  apply iSup_le;intro z
  apply iSup_le;intro hz
  apply iSup_le;intro r
  apply iSup_le;intro hr
  have hVz:v z=fun i=>c z i • w z i:=funext (h z hz)
  have hA:=groupMaximal_packet_scaled_le (w z) (c z) p x
  have hB:=groupMaximal_singleton_le E w hz p x
  have hL:ENNReal.ofReal (groupAverage (v z) r p x)≤
      groupMaximal ({()}:Finset Unit) (fun _=>v z) p x:=by
    unfold groupMaximal
    exact le_iSup_of_le () (le_iSup_of_le (Finset.mem_singleton_self ())
      (le_iSup_of_le r (le_iSup (fun _:∀i,0<r i=>ENNReal.ofReal (groupAverage (v z) r p x)) hr)))
  rw [hVz] at hL ⊢
  exact hL.trans (hA.trans hB)

/-- Arbitrary L² inputs and every finite label set, exact independent
positive real radii, including scalar factors equal to zero. The
Schwartz packet comparison is extended via both actual maximal
operators and one common a.e. approximation subsequence. -/
theorem actual_group_labels_scaled_le {n s:ℕ}{α:Type*}(E:Finset α)
    (v w:α→Fin s→Ambient (n+1))(c:α→Fin s→ℝ)
    (h:∀z∈E,∀i,v z i=c z i • w z i)(f:AmbientL2 (n+1)):
    ∀ᵐx:Ambient (n+1)∂volume,groupMaximal E v f x≤groupMaximal E w f x:=by
  obtain ⟨p,hp⟩:=ambientPacket_dense_seq (n+1) f
  let g:ℕ→AmbientL2 (n+1):=fun j=>(p j).toLp 2
  have hE:Tendsto (fun j=>g j-f) atTop (𝓝 0):=by
    simpa [g] using hp.sub (tendsto_const_nhds (x:=f) (f:=atTop))
  have hv:=groupMaximalL2_tendsto_zero E v hE
  obtain ⟨a,ha,hVa⟩:=(tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hW:=groupMaximalL2_tendsto_zero E w (hE.comp ha.tendsto_atTop)
  obtain ⟨b,hb,hWb⟩:=(tendstoInMeasure_of_tendsto_Lp hW).exists_seq_tendsto_ae
  have hAll:∀ᵐx:Ambient (n+1)∂volume,∀j,
    groupMaximal E v f x≤
      groupMaximal E w f x+ENNReal.ofReal ‖groupMaximalL2 E w (g j-f) x‖+
        ENNReal.ofReal ‖groupMaximalL2 E v (g j-f) x‖:=by
    apply ae_all_iff.mpr
    intro j
    have hvP:=groupMaximal_ae_eq E v ((p j).coeFn_toLp (p:=2) (μ:=volume) (by norm_num)).symm
    have hwP:=groupMaximal_ae_eq E w ((p j).coeFn_toLp (p:=2) (μ:=volume) (by norm_num)).symm
    have hV:=groupMaximal_Lp_sub_ae E v (g j) (g j-f)
    have hW:=groupMaximal_Lp_add_ae E w f (g j-f)
    have hEq:f+(g j-f)=g j:=by abel
    have hEq':g j-(g j-f)=f:=by abel
    rw [hEq'] at hV
    rw [hEq] at hW
    filter_upwards [hvP,hwP,hV,hW,groupMaximalL2_norm_ae E v (g j-f),groupMaximalL2_norm_ae E w (g j-f)] with x hvP hwP hV hW hvN hwN
    have hPacket:=groupMaximal_packet_labels_scaled_le E v w c h (p j) x
    rw [hvP,hwP] at hPacket
    rw [hvN,hwN]
    exact hV.trans (add_le_add_left (hPacket.trans hW) _)
  have h0:∀ᵐx:Ambient (n+1)∂volume,(0:AmbientL2 (n+1)) x=0:=Lp.coeFn_zero ℂ 2 volume
  filter_upwards [hVa,hWb,hAll,h0] with x hVa hWb hAll h0
  rw [h0] at hVa hWb
  have hV0:Tendsto (fun j=>ENNReal.ofReal ‖groupMaximalL2 E v (g (a (b j))-f) x‖) atTop (𝓝 0):=by
    simpa only [Function.comp_def,norm_zero,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hVa.comp hb.tendsto_atTop).norm
  have hW0:Tendsto (fun j=>ENNReal.ofReal ‖groupMaximalL2 E w (g (a (b j))-f) x‖) atTop (𝓝 0):=by
    simpa only [Function.comp_def,norm_zero,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hWb.norm
  have hR:Tendsto (fun j=>groupMaximal E w f x+ENNReal.ofReal ‖groupMaximalL2 E w (g (a (b j))-f) x‖+
      ENNReal.ofReal ‖groupMaximalL2 E v (g (a (b j))-f) x‖) atTop
      (𝓝 (groupMaximal E w f x)):=by
    simpa only [add_zero] using (tendsto_const_nhds.add hW0).add hV0
  exact ge_of_tendsto hR (Filter.Eventually.of_forall (fun j=>hAll (a (b j))))

end
end R604
