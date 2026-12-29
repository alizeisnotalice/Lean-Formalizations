module
public import R532.ActualCFJLZD32LiteralData

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory FourierTransform
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff FourierTransform SchwartzMap

theorem d32_leaf_mass_crosswalk (T:BetaFrequencyTree)(h:ℝ→ℂ)(φ:ℝ→ℝ)
    (hf:ContDiffOn ℝ ∞ φ R532.Decoupling.phaseDomain)(Ω:R532.Decoupling.LinePacket)
    (K R κ δ:ℝ)(N:ℕ)(hK:0<K)
    (hΩ:Function.support ((𝓕 Ω:R532.Decoupling.LinePacket):ℝ→ℂ)⊆Icc (-R) R)
    (k:ℕ)(z:Plane)
    (hS:let D:=d32Data T h φ hf Ω K R κ δ N hK hΩ
        let S:=d32Set T h (K^2/T.H)
        Summable (fun i:R532.Decoupling.TubeIndex=>if i∈S∧D.leaf i∈D.T.block 0 k then D.p i*D.w i (R532.Decoupling.planeChart.symm z) else 0)):
    R532.Decoupling.infiniteTreeMass (d32Data T h φ hf Ω K R κ δ N hK hΩ)
      (d32Set T h (K^2/T.H)) 0 k (R532.Decoupling.planeChart.symm z)=
        betaTreeMass T T.freqKeys BetaFrequencyTree.freqLeaf
          (cfjlzWeightedMass T h (K^2/T.H) φ N) (1/2) (T.H^(-1+δ)) 0 k z:=by
  let D:=d32Data T h φ hf Ω K R κ δ N hK hΩ
  let W:=K^2/T.H
  let S:=d32Set T h W
  let f:=fun i l=>cfjlzTubeMass T h W i l*cfjlzTubeWeight W (deriv φ (T.freq i)) N l z
  have he:∀i:R532.Decoupling.TubeIndex,
      (if i∈S∧D.leaf i∈D.T.block 0 k then D.p i*D.w i (R532.Decoupling.planeChart.symm z) else 0)=
      if d32Valid T i∧d32Leaf T i∈T.block 0 k then f (d32Key T i) i.2 else 0:=by
    intro i
    by_cases hi:d32Valid T i
    · by_cases hb:d32Leaf T i∈T.block 0 k
      · have hbase: D.p i*D.w i (R532.Decoupling.planeChart.symm z)=f (d32Key T i) i.2:=by
          change cfjlzTubeMass T h W (d32Key T i) i.2*
            R532.Decoupling.tubeWeight W (deriv φ (R532.Decoupling.literalTubeFreq T.decouplingTree i)) ((i.2:ℝ)*W) N
              (R532.Decoupling.planeChart.symm z)=_
          rw [d32_weight_eq T W φ N i hi]
        by_cases hp:0<cfjlzTubeMass T h W (d32Key T i) i.2
        · have hs:i∈S:=⟨hi,hp⟩
          rw [if_pos ⟨hs,hb⟩,if_pos ⟨hi,hb⟩,hbase]
        · have hp0:cfjlzTubeMass T h W (d32Key T i) i.2=0:=le_antisymm (le_of_not_gt hp) (cfjlzTubeMass_nonneg _ _ _ _ _)
          have hs:i∉S:=fun hs=>hp hs.2
          rw [if_neg (fun H=>hs H.1),if_pos ⟨hi,hb⟩]
          simp [f,hp0]
      · rw [if_neg (fun H=>hb H.2),if_neg (fun H=>hb H.2)]
    · rw [if_neg (fun H=>hi H.1.1),if_neg (fun H=>hi H.1)]
  have hS':Summable (fun i:R532.Decoupling.TubeIndex=>if d32Valid T i∧d32Leaf T i∈T.block 0 k then f (d32Key T i) i.2 else 0):=by
    simp_rw [←he]
    exact hS
  change (∑'i:R532.Decoupling.TubeIndex,if i∈S∧D.leaf i∈D.T.block 0 k then D.p i*D.w i (R532.Decoupling.planeChart.symm z) else 0)=_
  simp_rw [he,d32_regroup T k f hS']
  rfl

theorem d32_mass_weight_crosswalk (T:BetaFrequencyTree)(h:ℝ→ℂ)(φ:ℝ→ℝ)
    (hf:ContDiffOn ℝ ∞ φ R532.Decoupling.phaseDomain)(Ω:R532.Decoupling.LinePacket)
    (K R κ δ:ℝ)(N:ℕ)(hK:0<K)
    (hΩ:Function.support ((𝓕 Ω:R532.Decoupling.LinePacket):ℝ→ℂ)⊆Icc (-R) R)
    (z:Plane)
    (hS:let D:=d32Data T h φ hf Ω K R κ δ N hK hΩ
        let S:=d32Set T h (K^2/T.H)
        ∀k,Summable (fun i:R532.Decoupling.TubeIndex=>if i∈S∧D.leaf i∈D.T.block 0 k then D.p i*D.w i (R532.Decoupling.planeChart.symm z) else 0)):
    let D:=d32Data T h φ hf Ω K R κ δ N hK hΩ
    let S:=d32Set T h (K^2/T.H)
    let e:=cfjlzWeightedMass T h (K^2/T.H) φ N
    ∀r k,
      R532.Decoupling.infiniteTreeMass D S r k (R532.Decoupling.planeChart.symm z)=
        betaTreeMass T T.freqKeys BetaFrequencyTree.freqLeaf e (1/2) (T.H^(-1+δ)) r k z∧
      R532.Decoupling.infiniteTreeWeight D S r k (R532.Decoupling.planeChart.symm z)=
        betaTreeWeight T T.freqKeys BetaFrequencyTree.freqLeaf e (1/2) (T.H^(-1+δ)) r k z:=by
  dsimp only
  intro r
  induction r with
  |zero=>
    intro k
    have H:=d32_leaf_mass_crosswalk T h φ hf Ω K R κ δ N hK hΩ k z (hS k)
    refine ⟨H,?_⟩
    unfold R532.Decoupling.infiniteTreeWeight betaTreeWeight
    change min (R532.Decoupling.infiniteTreeMass _ _ 0 k (R532.Decoupling.planeChart.symm z)) _=_
    rw [H]
    congr 1
    all_goals simp only [betaTreeMass,betaTreeCap,R532.Decoupling.CFJLZTreeData.cap,R532.Decoupling.treeCap,d32Data,R532.Decoupling.literalTreeData,BetaFrequencyTree.decouplingTree]
    all_goals rw [show (-1/2:ℝ)=-(1/2:ℝ) by ring]
    all_goals rfl
  |succ r ih=>
    intro k
    have H:R532.Decoupling.infiniteTreeMass (d32Data T h φ hf Ω K R κ δ N hK hΩ)
        (d32Set T h (K^2/T.H)) (r+1) k (R532.Decoupling.planeChart.symm z)=
      betaTreeMass T T.freqKeys BetaFrequencyTree.freqLeaf (cfjlzWeightedMass T h (K^2/T.H) φ N) (1/2) (T.H^(-1+δ)) (r+1) k z:=by
      unfold R532.Decoupling.infiniteTreeMass betaTreeMass
      apply Finset.sum_congr rfl
      intro j hj
      exact (ih (T.child k j)).2
    refine ⟨H,?_⟩
    unfold R532.Decoupling.infiniteTreeWeight betaTreeWeight
    change min (R532.Decoupling.infiniteTreeMass _ _ (r+1) k (R532.Decoupling.planeChart.symm z)) _=_
    rw [H]
    congr 1
    all_goals simp only [betaTreeMass,betaTreeCap,R532.Decoupling.CFJLZTreeData.cap,R532.Decoupling.treeCap,d32Data,R532.Decoupling.literalTreeData,BetaFrequencyTree.decouplingTree]
    all_goals rw [show (-1/2:ℝ)=-(1/2:ℝ) by ring]
    all_goals rfl

end R532.CFJLZSelection
