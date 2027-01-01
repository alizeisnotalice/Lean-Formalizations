module
public import R604.ActualAlternativeUniformSubstitution

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal Topology InnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

/-- Uniform Cauchy control of the packet outputs on a fixed full-measure
set yields continuous representatives on the entire uncountable
radius space. No countability assumption on the parameter is made. -/
theorem actual_uniform_group_continuous_family {n s:ℕ}{ι α:Type*}[TopologicalSpace α]
    (E:Finset ι)(v:ι→Fin s→Ambient (n+1))
    (A:α→(AmbientL2 (n+1)→L[ℂ] AmbientL2 (n+1)))
    (U:α→AmbientPacket (n+1)→Ambient (n+1)→ℂ)
    (C:ℝ≥0∞)(hC:C≠⊤)
    (hRep:∀i p,(A i (p.toLp 2):Ambient (n+1)→ℂ)=ᵐ[volume] U i p)
    (hLin:∀i p q x,U i (p-q) x=U i p x-U i q x)
    (hBound:∀i p x,ENNReal.ofReal ‖U i p x‖≤C*groupMaximal E v p x)
    (hCont:∀p x,Continuous (fun i=>U i p x))
    (f:AmbientL2 (n+1)):
    ∃R:α→Ambient (n+1)→ℂ,
      (∀i,(A i f:Ambient (n+1)→ℂ)=ᵐ[volume]R i)∧
      ∀ᵐx:Ambient (n+1)∂volume,Continuous (fun i=>R i x):=by
  obtain ⟨p,hp,hE⟩:=actual_group_uniform_packet_approx E v f
  let R:α→Ambient (n+1)→ℂ:=fun i x=>limUnder atTop (fun j=>U i (p j) x)
  have hAll:∀ᵐx:Ambient (n+1)∂volume,TendstoUniformly (fun j i=>U i (p j) x) (fun i=>R i x) atTop:=by
    filter_upwards [hE] with x hx
    obtain ⟨e,he,hOne,hTwo⟩:=hx
    have hCe:Tendsto (fun j=>C*e j) atTop (𝓝 0):=by
      simpa [Function.comp_def] using (ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp he
    have hDist:∀ε>0,∃N:ℕ,∀j≥N,∀k≥N,∀i:α,dist (U i (p j) x) (U i (p k) x)<ε:=by
      intro ε hε
      have hε2:0<ε/2:=by positivity
      obtain ⟨N,hN⟩:=eventually_atTop.mp (hCe.eventually (gt_mem_nhds
        (show (0:ℝ≥0∞)<ENNReal.ofReal (ε/2) from ENNReal.ofReal_pos.mpr hε2)))
      refine ⟨N,fun j hj k hk i=>?_⟩
      rw [dist_eq_norm,←hLin]
      apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
      calc
        _≤C*groupMaximal E v (p j-p k:AmbientPacket (n+1)) x:=hBound i _ x
        _≤C*(e j+e k):=mul_le_mul' le_rfl (hTwo j k)
        _=C*e j+C*e k:=mul_add _ _ _
        _<ENNReal.ofReal (ε/2)+ENNReal.ofReal (ε/2):=ENNReal.add_lt_add (hN j hj) (hN k hk)
        _=ENNReal.ofReal ε:=by rw [←ENNReal.ofReal_add hε2.le hε2.le];ring_nf
    have hlim:∀i,Tendsto (fun j=>U i (p j) x) atTop (𝓝 (R i x)):=by
      intro i
      apply tendsto_nhds_limUnder
      apply cauchySeq_tendsto_of_complete
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N,hN⟩:=hDist ε hε
      exact ⟨N,fun j hj k hk=>hN j hj k hk i⟩
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩:=hDist (ε/2) (by positivity)
    refine eventually_atTop.mpr ⟨N,fun j hj i=>?_⟩
    have hL:Tendsto (fun k=>dist (U i (p k) x) (U i (p j) x)) atTop (𝓝 (dist (R i x) (U i (p j) x))) :=
      (hlim i).dist tendsto_const_nhds
    have hle:dist (R i x) (U i (p j) x)≤ε/2:=le_of_tendsto hL
      (eventually_atTop.mpr ⟨N,fun k hk=>(hN k hk j hj i).le⟩)
    linarith
  refine ⟨R,?_,hAll.mono (fun x hx=>hx.continuous (Frequently.of_forall (fun j=>hCont (p j) x)))⟩
  intro i
  have hA:Tendsto (fun j=>A i ((p j).toLp 2)) atTop (𝓝 (A i f)):=
    (A i).continuous.continuousAt.tendsto.comp hp
  obtain ⟨b,hb,hAE⟩:=(tendstoInMeasure_of_tendsto_Lp hA).exists_seq_tendsto_ae
  have hRepAll:∀ᵐx:Ambient (n+1)∂volume,∀j,A i ((p j).toLp 2) x=U i (p j) x:=
    ae_all_iff.mpr (fun j=>hRep i (p j))
  filter_upwards [hAll,hAE,hRepAll] with x hAll hAE hR
  have hL: Tendsto (fun j=>U i (p (b j)) x) atTop (𝓝 (R i x)):=
    (hAll.tendsto_at i).comp hb.tendsto_atTop
  have hRlim:Tendsto (fun j=>U i (p (b j)) x) atTop (𝓝 (A i f x)):=by
    simpa only [Function.comp_def,hR] using hAE
  exact tendsto_nhds_unique hRlim hL

end
end R604
