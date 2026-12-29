module
public import R532.ActualCFJLZCountableDefs

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform Filter
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000

theorem partialTree_measurable {ι:Type*}(D:CFJLZTreeData ι)(S:Set ι)(hw:∀i∈S,Measurable (D.w i))
    (s:Finset ι)(r k:ℕ):
    Measurable ((partialTree D S s).mass r k) ∧ Measurable ((partialTree D S s).weight r k):=
  treeMassWeight_measurable _ _ _ _ _ _ (fun i hi=>hw i (Finset.mem_filter.mp hi).2) r k

theorem infiniteTreeMass_measurable {ι:Type*}[Countable ι](D:CFJLZTreeData ι)(S:Set ι)
    (hw:∀i∈S,Measurable (D.w i))
    (hs:∀k z,Summable (fun i:ι=>if i∈S ∧ D.leaf i∈D.T.block 0 k then D.p i*D.w i z else 0))
    (r k:ℕ):Measurable (infiniteTreeMass D S r k):=by
  apply measurable_of_tendsto_metrizable' (atTop:Filter (Finset ι)) (fun s=> (partialTree_measurable D S hw s r k).1)
  exact tendsto_pi_nhds.2 (fun z=>(infiniteTreeMassWeight_tendsto D S hs r k z).1)

/-- Cutoffs of increasing true masses converge even at the threshold:
equality belongs to the closed low-mass set, so no boundary-null
assumption is needed. -/
theorem massCutoff_tendsto_from_below {α:Type*}{u:Filter α}[u.IsCountablyGenerated]
    (P:α→Plane→ℝ)(Q:Plane→ℝ)(hp:∀a,Measurable (P a))(hq:Measurable Q)
    (hle:∀a z,P a z≤Q z)(ht:∀z,Tendsto (fun a=>P a z) u (𝓝 (Q z)))
    (v A H κ cap:ℝ)(hA:0<A)(x:Plane):
    Tendsto (fun a=>massCutoff (P a) v A H κ cap hA x) u (𝓝 (massCutoff Q v A H κ cap hA x)):=by
  let ψ:=tubeKernel positiveKernel v A hA
  let f:Plane→ℂ:=fun z=>ψ (x-z)
  let E:=fun a=>lowMassRegion (P a) H κ cap
  let G:=lowMassRegion Q H κ cap
  have hm (a:α):MeasurableSet (E a):=lowMassRegion_measurable (hp a) _ _ _
  have hg:MeasurableSet G:=lowMassRegion_measurable hq _ _ _
  have hi:Integrable f volume:=((volume:Measure Plane).measurePreserving_sub_left x).integrable_comp_of_integrable ψ.integrable
  have h:=tendsto_integral_filter_of_dominated_convergence (l:=u) (f:=G.indicator f) (F:=fun a=>(E a).indicator f)
    (fun z=>‖f z‖)
    (Eventually.of_forall (fun a=>(hi.aestronglyMeasurable.indicator (hm a))))
    (Eventually.of_forall (fun a=>ae_of_all _ (fun z=>by by_cases hz:z∈E a <;> simp [Set.indicator_apply,hz])))
    hi.norm
    (ae_of_all _ (fun z=>by
      by_cases hz:z∈G
      · have hh:∀a,z∈E a:=fun a=>(hle a z).trans hz
        simpa only [Set.indicator_of_mem hz,Set.indicator_of_mem (hh _)] using (tendsto_const_nhds : Tendsto (fun _ :α=>f z) u (𝓝 (f z)))
      · have hq':H^(-κ/2)*cap<Q z:=lt_of_not_ge hz
        have he:∀ᶠ a in u,z∉E a:=((ht z).eventually (lt_mem_nhds hq')).mono (fun a ha=>not_le_of_gt ha)
        have heq:(fun a=>(E a).indicator f z)=ᶠ[u] fun _=>0:=he.mono fun a ha=>Set.indicator_of_notMem ha _
        rw [Set.indicator_of_notMem hz]
        exact tendsto_const_nhds.congr' heq.symm))
  have he (a:α):massCutoff (P a) v A H κ cap hA x=∫z,(E a).indicator f z:=by
    unfold massCutoff actualCutoff indicatorConvolution
    exact (integral_indicator (hm a)).symm
  have he':massCutoff Q v A H κ cap hA x=∫z,G.indicator f z:=by
    unfold massCutoff actualCutoff indicatorConvolution
    exact (integral_indicator hg).symm
  simpa only [he,he'] using h

theorem infiniteTreeχ_tendsto {ι:Type*}[Countable ι](D:CFJLZTreeData ι)(S:Set ι)
    (hp:∀i∈S,0≤D.p i)(hw:∀i∈S,∀z,0≤D.w i z)(hwm:∀i∈S,Measurable (D.w i))
    (hs:∀k z,Summable (fun i:ι=>if i∈S ∧ D.leaf i∈D.T.block 0 k then D.p i*D.w i z else 0))
    (r k:ℕ)(z:Plane):
    Tendsto (fun s:Finset ι=>(partialTree D S s).χ r k z) atTop (𝓝 (infiniteTreeχ D S r k z)):=by
  apply massCutoff_tendsto_from_below _ _ (fun s=>(partialTree_measurable D S hwm s r k).1)
    (infiniteTreeMass_measurable D S hwm hs r k)
    (fun s z=>(partialTree_mass_le_limit D S hp hw hs r k z s).1)
    (fun z=>(infiniteTreeMassWeight_tendsto D S hs r k z).1)

theorem infiniteTreeY_tendsto {ι:Type*}[Countable ι](D:CFJLZTreeData ι)(S:Set ι)
    (hp:∀i∈S,0≤D.p i)(hw:∀i∈S,∀z,0≤D.w i z)(hwm:∀i∈S,Measurable (D.w i))
    (hs:∀k z,Summable (fun i:ι=>if i∈S ∧ D.leaf i∈D.T.block 0 k then D.p i*D.w i z else 0))
    (hfs:∀k z,Summable (fun i:ι=>if i∈S ∧ D.leaf i∈D.T.block 0 k then D.F i z else 0)):
    ∀r k z,Tendsto (fun s:Finset ι=>(partialTree D S s).Y r k z) atTop (𝓝 (infiniteTreeY D S r k z)):=by
  intro r
  induction r with
  |zero=>
    intro k z
    have hχ:=infiniteTreeχ_tendsto D S hp hw hwm hs 0 k z
    have hh:Tendsto (fun s:Finset ι=>∑i∈(partialTree D S s).active 0 k,D.F i z) atTop
      (𝓝 (∑'i:ι,if i∈S ∧ D.leaf i∈D.T.block 0 k then D.F i z else 0)):=by
      simp only [partialTree_leaf_sum]
      exact (hfs k z).hasSum
    simp only [CFJLZTreeData.Y,CFJLZTreeData.cut_apply,SchwartzMap.sum_apply,infiniteTreeY]
    exact hχ.mul hh
  |succ r ih=>
    intro k z
    have hχ:=infiniteTreeχ_tendsto D S hp hw hwm hs (r+1) k z
    have hh:=tendsto_finsetSum (Finset.range D.T.branching) (fun j hj=>ih (D.T.child k j) z)
    simp only [CFJLZTreeData.Y,CFJLZTreeData.cut_apply,SchwartzMap.sum_apply,infiniteTreeY]
    exact hχ.mul hh

end
end R532.Decoupling
