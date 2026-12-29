module
public import R532.ActualCFJLZD32LeafCrosswalk

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory FourierTransform
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff FourierTransform SchwartzMap

theorem d32_leaf_raw_crosswalk (T:BetaFrequencyTree)(h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)
    (φ:ℝ→ℝ)(hφM:Measurable φ)(hf:ContDiffOn ℝ ∞ φ R532.Decoupling.phaseDomain)(Ω:R532.Decoupling.LinePacket)
    (K R κ δ:ℝ)(N:ℕ)(hH:8≤T.H)(hK:0<K)
    (hΩ:Function.support ((𝓕 Ω:R532.Decoupling.LinePacket):ℝ→ℂ)⊆Icc (-R) R)
    (k:ℕ)(z:Plane)
    (hS:let D:=d32Data T h φ hf Ω K R κ δ N hK hΩ
        let S:=d32Set T h (K^2/T.H)
        Summable (fun i:R532.Decoupling.TubeIndex=>if i∈S∧D.leaf i∈D.T.block 0 k then D.F i (R532.Decoupling.planeChart.symm z) else 0)):
    let D:=d32Data T h φ hf Ω K R κ δ N hK hΩ
    let S:=d32Set T h (K^2/T.H)
    (∑'i:R532.Decoupling.TubeIndex,if i∈S∧D.leaf i∈D.T.block 0 k then D.F i (R532.Decoupling.planeChart.symm z) else 0)=
      Ω (z.2/K^2)*∑i∈treeDesc T T.freqKeys BetaFrequencyTree.freqLeaf 0 k,
        actualPhaseEvolution φ (fun ξ=>(cfjlzPartition (T.H*(ξ-T.freq i)):ℂ)*h ξ) (fun _=>1) z:=by
  let D:=d32Data T h φ hf Ω K R κ δ N hK hΩ
  let W:=K^2/T.H
  let S:=d32Set T h W
  have hW:0<W:=by unfold W;positivity [T.H_pos]
  let f:=fun i l=>Ω (z.2/K^2)*actualPhaseEvolution φ (cfjlzTubeFrequency T h W i l) (fun _=>1) z
  have he:∀i:R532.Decoupling.TubeIndex,
      (if i∈S∧D.leaf i∈D.T.block 0 k then D.F i (R532.Decoupling.planeChart.symm z) else 0)=
      if d32Valid T i∧d32Leaf T i∈T.block 0 k then f (d32Key T i) i.2 else 0:=by
    intro i
    by_cases hi:d32Valid T i
    · by_cases hb:d32Leaf T i∈T.block 0 k
      · have hbase:D.F i (R532.Decoupling.planeChart.symm z)=f (d32Key T i) i.2:=
          d32_group_packet_identity T h φ hφM hf Ω K R hH hK hΩ i hi z
        by_cases hp:0<cfjlzTubeMass T h W (d32Key T i) i.2
        · have hs:i∈S:=⟨hi,hp⟩
          rw [if_pos ⟨hs,hb⟩,if_pos ⟨hi,hb⟩,hbase]
        · have hp0:cfjlzTubeMass T h W (d32Key T i) i.2=0:=le_antisymm (le_of_not_gt hp) (cfjlzTubeMass_nonneg _ _ _ _ _)
          have hs:i∉S:=fun hs=>hp hs.2
          rw [if_neg (fun H=>hs H.1),if_pos ⟨hi,hb⟩]
          simp [f,cfjlzTubeMass_zero_evolution T h W _ _ hp0]
      · rw [if_neg (fun H=>hb H.2),if_neg (fun H=>hb H.2)]
    · rw [if_neg (fun H=>hi H.1.1),if_neg (fun H=>hi H.1)]
  have hS':Summable (fun i:R532.Decoupling.TubeIndex=>if d32Valid T i∧d32Leaf T i∈T.block 0 k then f (d32Key T i) i.2 else 0):=by
    simp_rw [←he]
    exact hS
  change (∑'i:R532.Decoupling.TubeIndex,if i∈S∧D.leaf i∈D.T.block 0 k then D.F i (R532.Decoupling.planeChart.symm z) else 0)=_
  simp_rw [he,d32_regroup T k f hS']
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold f
  rw [tsum_mul_left,(cfjlzTube_reconstruction T h hh hLp W hW i φ hφM _ continuous_const z).tsum_eq]

theorem d32_raw_all_crosswalk (T:BetaFrequencyTree)(h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)
    (hInt:Integrable h)(φ:ℝ→ℝ)(hφM:Measurable φ)(hf:ContDiffOn ℝ ∞ φ R532.Decoupling.phaseDomain)
    (Ω:R532.Decoupling.LinePacket)(K R κ δ:ℝ)(N:ℕ)(hH:8≤T.H)(hK:0<K)
    (hΩ:Function.support ((𝓕 Ω:R532.Decoupling.LinePacket):ℝ→ℂ)⊆Icc (-R) R)
    (z:Plane)
    (hS:let D:=d32Data T h φ hf Ω K R κ δ N hK hΩ
        let S:=d32Set T h (K^2/T.H)
        ∀k,Summable (fun i:R532.Decoupling.TubeIndex=>if i∈S∧D.leaf i∈D.T.block 0 k then D.F i (R532.Decoupling.planeChart.symm z) else 0)):
    let D:=d32Data T h φ hf Ω K R κ δ N hK hΩ
    let S:=d32Set T h (K^2/T.H)
    let F:=fun k=>∑'i:R532.Decoupling.TubeIndex,if i∈S∧D.leaf i∈D.T.block 0 k then D.F i (R532.Decoupling.planeChart.symm z) else 0
    ∀r≤T.depth,∀k,R532.Decoupling.rawTree D.T F r k=
      Ω (z.2/K^2)*actualPhaseEvolution φ h (fun ξ=>(treePartitionMultiplier T (r,k) ξ:ℂ)) z:=by
  dsimp only
  let D:=d32Data T h φ hf Ω K R κ δ N hK hΩ
  let S:=d32Set T h (K^2/T.H)
  let F:=fun k=>∑'i:R532.Decoupling.TubeIndex,if i∈S∧D.leaf i∈D.T.block 0 k then D.F i (R532.Decoupling.planeChart.symm z) else 0
  let G:=fun i=>actualPhaseEvolution φ (fun ξ=>(cfjlzPartition (T.H*(ξ-T.freq i)):ℂ)*h ξ) (fun _=>1) z
  have hRaw:∀r k,R532.Decoupling.rawTree D.T F r k=Ω (z.2/K^2)*∑i∈treeDesc T T.freqKeys BetaFrequencyTree.freqLeaf r k,G i:=by
    intro r
    induction r with
    |zero=>intro k;exact d32_leaf_raw_crosswalk T h hh hLp φ hφM hf Ω K R κ δ N hH hK hΩ k z (hS k)
    |succ r ih=>
      intro k
      unfold R532.Decoupling.rawTree
      change (∑j∈Finset.range T.branching,R532.Decoupling.rawTree D.T F r (T.child k j))=_
      simp_rw [ih,←Finset.mul_sum,treeDesc_sum]
  intro r hr k
  change R532.Decoupling.rawTree D.T F r k=_
  rw [hRaw]
  congr 1
  have hKeys:treeDesc T T.freqKeys BetaFrequencyTree.freqLeaf r k=
      T.freqKeys.filter (fun i=>T.freq i∈T.nodeInterval (r,k)):=by
    ext i
    simp only [treeDesc,Finset.mem_filter]
    exact and_congr_right (fun _=>(T.freq_mem_interval_iff hr k i).symm)
  rw [hKeys]
  have he:=cfjlzKeyMultiplier_evolution T (T.freqKeys.filter (fun i=>T.freq i∈T.nodeInterval (r,k))) φ h hφM hh hInt
    (fun _=>1) measurable_const 1 (by norm_num) (by simp) z
  simpa [cfjlzKeyMultiplier,treePartitionMultiplier,G] using he.symm

end R532.CFJLZSelection
