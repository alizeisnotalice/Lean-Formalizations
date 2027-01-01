module
public import R604.ActualUniformGroupDensity

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology
noncomputable section

/-- Uniform density extension for a possibly uncountable family.
The representative is an actual limit of genuine packet outputs,
chosen using a single approximation sequence independent of the
family index, not arbitrary clipping or an uncountable intersection
of individually valid a.e. inequalities. -/
theorem actual_uniform_group_family {n s:ℕ}{ι α:Type*}(E:Finset ι)(v:ι→Fin s→Ambient (n+1))
    (A:α→(AmbientL2 (n+1)→L[ℂ] AmbientL2 (n+1)))
    (U:α→AmbientPacket (n+1)→Ambient (n+1)→ℂ)
    (C:ℝ≥0∞)(hC:C≠⊤)
    (hRep:∀i p,(A i (p.toLp 2):Ambient (n+1)→ℂ)=ᵐ[volume] U i p)
    (hLin:∀i p q x,U i (p-q) x=U i p x-U i q x)
    (hBound:∀i p x,ENNReal.ofReal ‖U i p x‖≤C*groupMaximal E v p x)
    (f:AmbientL2 (n+1)):
    ∃p:ℕ→AmbientPacket (n+1),Tendsto (fun j=>(p j).toLp 2) atTop (𝓝 f)∧
      ∃R:α→Ambient (n+1)→ℂ,
        (∀i,(A i f:Ambient (n+1)→ℂ)=ᵐ[volume]R i)∧
        ∀ᵐx:Ambient (n+1)∂volume,∀i,
          Tendsto (fun j=>U i (p j) x) atTop (𝓝 (R i x))∧
          ENNReal.ofReal ‖R i x‖≤C*groupMaximal E v f x:=by
  obtain ⟨p,hp,hE⟩:=actual_group_uniform_packet_approx E v f
  let R:α→Ambient (n+1)→ℂ:=fun i x=>limUnder atTop (fun j=>U i (p j) x)
  have hAll:∀ᵐx:Ambient (n+1)∂volume,∀i,
      Tendsto (fun j=>U i (p j) x) atTop (𝓝 (R i x))∧
      ENNReal.ofReal ‖R i x‖≤C*groupMaximal E v f x:=by
    filter_upwards [hE] with x hx
    obtain ⟨e,he,hOne,hTwo⟩:=hx
    intro i
    have hCe:Tendsto (fun j=>C*e j) atTop (𝓝 0):=by
      simpa [Function.comp_def] using (ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp he
    have hCauchy:CauchySeq (fun j=>U i (p j) x):=by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hε2:0<ε/2:=by positivity
      obtain ⟨N,hN⟩:=eventually_atTop.mp (hCe.eventually (gt_mem_nhds
        (show (0:ℝ≥0∞)<ENNReal.ofReal (ε/2) from ENNReal.ofReal_pos.mpr hε2)))
      refine ⟨N,fun j hj k hk=>?_⟩
      rw [dist_eq_norm,←hLin]
      apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
      calc
        _≤C*groupMaximal E v (p j-p k:AmbientPacket (n+1)) x:=hBound i _ x
        _≤C*(e j+e k):=mul_le_mul' le_rfl (hTwo j k)
        _=C*e j+C*e k:=mul_add _ _ _
        _<ENNReal.ofReal (ε/2)+ENNReal.ofReal (ε/2):=ENNReal.add_lt_add (hN j hj) (hN k hk)
        _=ENNReal.ofReal ε:=by rw [←ENNReal.ofReal_add hε2.le hε2.le];ring_nf
    have hlim:Tendsto (fun j=>U i (p j) x) atTop (𝓝 (R i x)):=
      tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hCauchy)
    refine ⟨hlim,?_⟩
    have hleft:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim.norm
    have hright:Tendsto (fun j=>C*(groupMaximal E v f x+e j)) atTop
        (𝓝 (C*groupMaximal E v f x)):=by
      have hAdd:Tendsto (fun j=>groupMaximal E v f x+e j) atTop (𝓝 (groupMaximal E v f x+0)):=
        tendsto_const_nhds.add he
      simpa [Function.comp_def] using (ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp hAdd
    exact le_of_tendsto_of_tendsto' hleft hright (fun j=>(hBound i _ x).trans (mul_le_mul' le_rfl (hOne j)))
  refine ⟨p,hp,R,?_,hAll⟩
  intro i
  have hA:Tendsto (fun j=>A i ((p j).toLp 2)) atTop (𝓝 (A i f)):=
    (A i).continuous.continuousAt.tendsto.comp hp
  obtain ⟨b,hb,hAE⟩:=(tendstoInMeasure_of_tendsto_Lp hA).exists_seq_tendsto_ae
  have hRepAll:∀ᵐx:Ambient (n+1)∂volume,∀j,A i ((p j).toLp 2) x=U i (p j) x:=
    ae_all_iff.mpr (fun j=>hRep i (p j))
  filter_upwards [hAll,hAE,hRepAll] with x hAll hAE hR
  have hL: Tendsto (fun j=>U i (p (b j)) x) atTop (𝓝 (R i x)):=
    (hAll i).1.comp hb.tendsto_atTop
  have hRlim:Tendsto (fun j=>U i (p (b j)) x) atTop (𝓝 (A i f x)):=by
    simpa only [Function.comp_def,hR] using hAE
  exact tendsto_nhds_unique hRlim hL

end
end R604
