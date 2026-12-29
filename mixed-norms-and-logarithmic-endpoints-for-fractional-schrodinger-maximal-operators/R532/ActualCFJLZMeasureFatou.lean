module
public import R532.ActualCFJLZTreeMeasure

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform Filter
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology
noncomputable section
set_option maxHeartbeats 2400000

/-- The same actual finite-state Fourier support and integration estimate
passes to the countable original recursive Y on a singular finite
measure. No countable Y is postulated Schwartz. -/
theorem actual_countable_tree_measure_fatou {ι:Type*}[Countable ι](D:CFJLZTreeData ι)(S:Set ι)
    (φ:ℝ→ℝ)(K M Nbound R:ℝ)(N:ℕ)(hNb:0≤Nbound)(hR:0≤R)
    (P:∀s:Finset ι,CFJLZPhysicalData (partialTree D S s) φ K M Nbound R N)
    (hp:∀i∈S,0≤D.p i)(hw:∀i∈S,∀z,0≤D.w i z)(hwm:∀i∈S,Measurable (D.w i))
    (hs:∀k z,Summable (fun i:ι=>if i∈S ∧ D.leaf i∈D.T.block 0 k then D.p i*D.w i z else 0))
    (hfs:∀k z,Summable (fun i:ι=>if i∈S ∧ D.leaf i∈D.T.block 0 k then D.F i z else 0))
    (μ:Measure Plane)[IsFiniteMeasure μ]{C B:ℝ≥0∞}(hC:C<⊤)
    (hμ:∀y:Plane,∀r:ℝ,1≤r→μ (Metric.closedBall y r)≤C*ENNReal.ofReal r)
    (hfinite:∀s:Finset ι,∑r∈Finset.range (D.T.depth+1),treeLevelEnergy (partialTree D S s) r≤B):
    ∑r∈Finset.range (D.T.depth+1),∑k∈Finset.range (D.T.nodeCount r),
      (∫⁻x,sixthDensity (infiniteTreeY D S r k) x ∂μ)≤
      treeMeasureConstant (treeGlobalBandRadius Nbound R) (treeGlobalBandRadius_pos hNb hR) C*
      ENNReal.ofReal (D.Λ^2)*B:=by
  let I:=allTreeNodes D.T
  let Q:=treeMeasureConstant (treeGlobalBandRadius Nbound R) (treeGlobalBandRadius_pos hNb hR) C*
      ENNReal.ofReal (D.Λ^2)
  let f:=fun s:Finset ι=>fun z:Plane=>∑i∈I,sixthDensity ((partialTree D S s).Y i.1 i.2) z
  let g:=fun z:Plane=>∑i∈I,sixthDensity (infiniteTreeY D S i.1 i.2) z
  have hf:∀s,∀i∈I,Measurable (fun z:Plane=>sixthDensity ((partialTree D S s).Y i.1 i.2) z):=by
    intro s i hi
    exact sixthDensity_measurable ((partialTree D S s).Y i.1 i.2).continuous.measurable
  have hlim:∀r k z,Tendsto (fun s:Finset ι=>sixthDensity ((partialTree D S s).Y r k) z)
      atTop (𝓝 (sixthDensity (infiniteTreeY D S r k) z)):=by
    intro r k z
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((infiniteTreeY_tendsto D S hp hw hwm hs hfs r k z).norm.pow 6)
  have hg:∀i∈I,Measurable (fun z:Plane=>sixthDensity (infiniteTreeY D S i.1 i.2) z):=by
    intro i hi
    exact measurable_of_tendsto_metrizable' (atTop:Filter (Finset ι)) (fun s=>hf s i hi)
      (tendsto_pi_nhds.2 (hlim i.1 i.2))
  have ht:∀z,Tendsto (fun s=>f s z) atTop (𝓝 (g z)):=fun z=>
      tendsto_finsetSum I (fun i hi=>hlim i.1 i.2 z)
  have hbound(s:Finset ι):(∫⁻z,f s z ∂μ)≤Q*B:=by
    unfold f
    rw [lintegral_finsetSum I (hf s)]
    have hnode(i:ℕ×ℕ)(hi:i∈I):
        (∫⁻z,sixthDensity ((partialTree D S s).Y i.1 i.2) z ∂μ)≤Q*((partialTree D S s).energy i.1 i.2):=by
      have hIn:i∈(Finset.range (D.T.depth+1)).biUnion (fun r=>(Finset.range (D.T.nodeCount r)).image fun k=>(r,k)):=hi
      obtain ⟨r,hr,hi'⟩:=Finset.mem_biUnion.mp hIn
      obtain ⟨k,hk,heq⟩:=Finset.mem_image.mp hi'
      subst i
      have hr':r≤D.T.depth:=by have :=Finset.mem_range.mp hr; omega
      exact (P s).Y_measure_bound μ hC hμ hr' (Finset.mem_range.mp hk)
    apply (Finset.sum_le_sum hnode).trans
    rw [←Finset.mul_sum]
    apply mul_le_mul_right
    change (∑i∈allTreeNodes D.T,(fun i:ℕ×ℕ=>(partialTree D S s).energy i.1 i.2) i)≤B
    rw [allTreeNodes_sum]
    exact hfinite s
  have H:(∫⁻z,g z ∂μ)≤Q*B:=by
    have hfat:=lintegral_liminf_le (μ:=μ) (u:=atTop) (f:=f) (fun s=>Finset.measurable_fun_sum I (hf s))
    have hl:∀z,liminf (fun s=>f s z) atTop=g z:=fun z=>(ht z).liminf_eq
    rw [show (fun z=>liminf (fun s=>f s z) atTop)=g from funext hl] at hfat
    exact hfat.trans (liminf_le_of_frequently_le' (Eventually.of_forall hbound).frequently)
  change (∑r∈Finset.range (D.T.depth+1),∑k∈Finset.range (D.T.nodeCount r),
      (fun i:ℕ×ℕ=>∫⁻x,sixthDensity (infiniteTreeY D S i.1 i.2) x ∂μ) (r,k))≤Q*B
  rw [←allTreeNodes_sum D.T (fun i=>∫⁻x,sixthDensity (infiniteTreeY D S i.1 i.2) x ∂μ)]
  change (∑i∈I,∫⁻x,sixthDensity (infiniteTreeY D S i.1 i.2) x ∂μ)≤Q*B
  rw [←lintegral_finsetSum I hg]
  exact H

end
end R532.Decoupling
