module
public import R532.ActualCFJLZCountableLimit

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform Filter
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000

theorem infiniteTreeDensity_tendsto {ι:Type*}[Countable ι](D:CFJLZTreeData ι)(S:Set ι)
    (hΛ:0<D.Λ)(hp:∀i∈S,0<D.p i)(hw:∀i∈S,∀z,0<D.w i z)(hwm:∀i∈S,Measurable (D.w i))
    (hs:∀k z,Summable (fun i:ι=>if i∈S ∧ D.leaf i∈D.T.block 0 k then D.p i*D.w i z else 0))
    (hfs:∀k z,Summable (fun i:ι=>if i∈S ∧ D.leaf i∈D.T.block 0 k then D.F i z else 0))
    (r k:ℕ)(z:Plane):
    Tendsto (fun s:Finset ι=>sixthDensity ((partialTree D S s).Y r k) z*weightInv ((partialTree D S s).weight r k) z)
      atTop (𝓝 (sixthDensity (infiniteTreeY D S r k) z*weightInv (infiniteTreeWeight D S r k) z)):=by
  have hwle:=partialTree_mass_le_limit D S (fun i hi=>(hp i hi).le) (fun i hi z=>(hw i hi z).le) hs
  have ht:=infiniteTreeMassWeight_tendsto D S hs r k z
  have hY:=infiniteTreeY_tendsto D S (fun i hi=>(hp i hi).le) (fun i hi z=>(hw i hi z).le) hwm hs hfs r k z
  by_cases hact:∃i∈S,D.leaf i∈D.T.block r k
  · obtain ⟨i,hi,hb⟩:=hact
    have ha:((partialTree D S ({i}:Finset ι)).active r k).Nonempty:=⟨i,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hi⟩,hb⟩⟩
    have hwpos:0 < infiniteTreeWeight D S r k z:=by
      have hh:=treeMassWeight_pos_active D.T (partialTree D S ({i}:Finset ι)).S D.leaf D.p D.w D.Λ hΛ
        (fun j hj=>hp j (Finset.mem_filter.mp hj).2) (fun j hj=>hw j (Finset.mem_filter.mp hj).2) r k ha z
      exact hh.2.trans_le (hwle r k z {i}).2
    unfold sixthDensity weightInv
    simp only [←ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _)]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hY.norm.pow 6).mul (tendsto_const_nhds.div (ht.2.pow 2) (pow_ne_zero _ hwpos.ne')))
  · have ha(s:Finset ι):(partialTree D S s).active r k=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have h₁:=Finset.mem_filter.mp hi
      exact hact ⟨i,(Finset.mem_filter.mp h₁.1).2,h₁.2⟩
    have hz(s:Finset ι):((partialTree D S s).Y r k) z=0:=by rw [CFJLZTreeData.Y_inactive _ _ _ (ha s)]; rfl
    have hYz:infiniteTreeY D S r k z=0:=tendsto_nhds_unique hY (by simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ :Finset ι=>(0:ℂ)) atTop (𝓝 0)))
    simp only [sixthDensity,hz,hYz,norm_zero,zero_pow (by decide : (6:ℕ)≠0),ENNReal.ofReal_zero,zero_mul]
    exact tendsto_const_nhds

def allTreeNodes (T:CFJLZTree):Finset (ℕ×ℕ):=
    (Finset.range (T.depth+1)).biUnion (fun r=>(Finset.range (T.nodeCount r)).image fun k=>(r,k))

theorem allTreeNodes_sum {α:Type*}[AddCommMonoid α](T:CFJLZTree)(f:ℕ×ℕ→α):
    ∑i∈allTreeNodes T,f i=∑r∈Finset.range (T.depth+1),∑k∈Finset.range (T.nodeCount r),f (r,k):=by
  unfold allTreeNodes
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro r hr
    exact Finset.sum_image (by intro a ha b hb hab; exact (Prod.mk.inj hab).2)
  · intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨x,hx,hxi⟩:=Finset.mem_image.mp hi
    obtain ⟨y,hy,hyj⟩:=Finset.mem_image.mp hj
    exact hab (congrArg Prod.fst (hxi.trans hyj.symm))

theorem actual_countable_tree_fatou {ι:Type*}[Countable ι](D:CFJLZTreeData ι)(S:Set ι)
    (hΛ:0<D.Λ)(hp:∀i∈S,0<D.p i)(hw:∀i∈S,∀z,0<D.w i z)(hwm:∀i∈S,Measurable (D.w i))
    (hs:∀k z,Summable (fun i:ι=>if i∈S ∧ D.leaf i∈D.T.block 0 k then D.p i*D.w i z else 0))
    (hfs:∀k z,Summable (fun i:ι=>if i∈S ∧ D.leaf i∈D.T.block 0 k then D.F i z else 0))
    {B:ℝ≥0∞}(hfinite:∀s:Finset ι,∑r∈Finset.range (D.T.depth+1),treeLevelEnergy (partialTree D S s) r≤B):
    ∑r∈Finset.range (D.T.depth+1),∑k∈Finset.range (D.T.nodeCount r),infiniteTreeEnergy D S r k≤B:=by
  let I:=allTreeNodes D.T
  let f:=fun s:Finset ι=>fun z:Plane=>∑i∈I,sixthDensity ((partialTree D S s).Y i.1 i.2) z*weightInv ((partialTree D S s).weight i.1 i.2) z
  let g:=fun z:Plane=>∑i∈I,sixthDensity (infiniteTreeY D S i.1 i.2) z*weightInv (infiniteTreeWeight D S i.1 i.2) z
  have hf:∀s,∀i∈I,Measurable (fun z:Plane=>sixthDensity ((partialTree D S s).Y i.1 i.2) z*
      weightInv ((partialTree D S s).weight i.1 i.2) z):=by
    intro s i hi
    exact (sixthDensity_measurable ((partialTree D S s).Y i.1 i.2).continuous.measurable).mul
      (weightInv_measurable (partialTree_measurable D S hwm s i.1 i.2).2)
  have hg:∀i∈I,Measurable (fun z:Plane=>sixthDensity (infiniteTreeY D S i.1 i.2) z*weightInv (infiniteTreeWeight D S i.1 i.2) z):=by
    intro i hi
    apply measurable_of_tendsto_metrizable' (atTop:Filter (Finset ι)) (fun s=>hf s i hi)
    exact tendsto_pi_nhds.2 (fun z=>infiniteTreeDensity_tendsto D S hΛ hp hw hwm hs hfs i.1 i.2 z)
  have ht:∀z,Tendsto (fun s=>f s z) atTop (𝓝 (g z)):=by
    intro z
    exact tendsto_finsetSum I (fun i hi=>infiniteTreeDensity_tendsto D S hΛ hp hw hwm hs hfs i.1 i.2 z)
  have H:∫⁻z,g z≤B:=by
    have hfat:=lintegral_liminf_le (μ:=volume) (u:=atTop) (f:=f) (fun s=>Finset.measurable_fun_sum I (hf s))
    have hl:∀z,liminf (fun s=>f s z) atTop=g z:=fun z=>(ht z).liminf_eq
    rw [show (fun z=>liminf (fun s=>f s z) atTop)=g from funext hl] at hfat
    apply hfat.trans
    apply liminf_le_of_frequently_le' (Eventually.of_forall ?_).frequently
    intro s
    unfold f
    rw [lintegral_finsetSum I (hf s)]
    change (∑i∈allTreeNodes D.T,(fun i:ℕ×ℕ=>weightedSix ((partialTree D S s).Y i.1 i.2) ((partialTree D S s).weight i.1 i.2)) i)≤B
    rw [allTreeNodes_sum]
    exact hfinite s
  change (∑r∈Finset.range (D.T.depth+1),∑k∈Finset.range (D.T.nodeCount r),(fun i:ℕ×ℕ=>infiniteTreeEnergy D S i.1 i.2) (r,k))≤B
  rw [←allTreeNodes_sum D.T (fun i=>infiniteTreeEnergy D S i.1 i.2)]
  unfold infiniteTreeEnergy weightedSix
  change (∑i∈I,∫⁻z,sixthDensity (infiniteTreeY D S i.1 i.2) z*weightInv (infiniteTreeWeight D S i.1 i.2) z)≤B
  rw [←lintegral_finsetSum I hg]
  exact H

end
end R532.Decoupling
