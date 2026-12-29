module
public import R532.MixedNecessityCountableSigns
public import R532.MixedNecessityPhysical

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 4000000

theorem mixedNecessity_signed_maximal_witness {ι:Type*}[Fintype ι][DecidableEq ι](g:GlideSchwartz)(Y:ι→ℝ)
    {r M:ℝ}(hr:0<r)(hM:0<M)(hSep : ∀ i j, i ≠ j → r ≤ |Y i - Y j|)
    (hEnv:∀x,‖g x‖≤M*mixedNecessityCauchy r 0 x)
    {p:ℝ≥0∞}(hp:1≤p)(α s γ κ τ:ℝ)
    {E:Set ℝ}(hE:MeasurableSet E)(hEfin:volume E<⊤)(L:ℝ)(hL:0<L)
    (hHit:∀x∈E,∃i,ENNReal.ofReal (2*L)≤actualEndpointMaximal α s γ κ τ g (x-Y i)):
    ∃f:GlideSchwartz,∃G:Set ℝ,MeasurableSet G ∧ G⊆E ∧
      volume.real E≤2*volume.real G ∧
      (eLpNorm f p volume).toReal≤8*M*((Fintype.card ι:ℝ)*r*(∫x:ℝ,(1+x^2)⁻¹))^((1/p).toReal) ∧
      ∀x∈G,ENNReal.ofReal L≤actualEndpointMaximal α s γ κ τ f x:=by
  let v:=fun i (t:ℚ) x=>actualEndpointMultiplier α s γ κ τ (actualEndpointTime (t:ℝ)) (x-Y i) g
  have hv:∀i t,Continuous (v i t):=fun i t=>(mixedNecessity_physical_continuous α s γ κ τ (actualEndpointTime (t:ℝ)) g).comp (continuous_id.sub continuous_const)
  have hT:∀x∈E,∃i t,L≤‖v i t x‖:=by
    intro x hx
    obtain ⟨i,hi⟩:=hHit x hx
    refine ⟨i,?_⟩
    by_contra! h
    have H:actualEndpointMaximal α s γ κ τ g (x-Y i)≤ENNReal.ofReal L:=by
      unfold actualEndpointMaximal
      apply iSup_le
      intro t
      exact ENNReal.ofReal_le_ofReal (h t).le
    have hlt:ENNReal.ofReal L<ENNReal.ofReal (2*L):=(ENNReal.ofReal_lt_ofReal_iff (by positivity:0<2*L)).mpr (by linarith)
    exact (not_lt_of_ge (hi.trans H)) hlt
  obtain ⟨b,G,hG,hSub,hμ,hResp⟩:=mixedNecessitySign_choose_countable hE hEfin v hv L hT
  let f:=mixedNecessitySignedInput g Y b
  refine ⟨f,G,hG,hSub,hμ,mixedNecessityEnvelope_norm Y hr hM hSep hp f (mixedNecessity_signed_envelope g Y b hM.le hEnv),?_⟩
  intro x hx
  obtain ⟨t,ht⟩:=hResp x hx
  refine (ENNReal.ofReal_le_ofReal ht).trans ?_
  change ENNReal.ofReal ‖mixedNecessityResponse (fun i=>actualEndpointMultiplier α s γ κ τ (actualEndpointTime (t:ℝ)) (x-Y i) g) b‖≤_
  rw [←mixedNecessity_signed_evolution]
  exact le_iSup (fun u:ℚ=>ENNReal.ofReal ‖actualEndpointMultiplier α s γ κ τ (actualEndpointTime (u:ℝ)) x f‖) t

end
end R532
