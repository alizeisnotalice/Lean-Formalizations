module
public import R532.ActualCFJLZD32Regroup

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory FourierTransform
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff FourierTransform SchwartzMap

def d32Data (T:BetaFrequencyTree)(h:ℝ→ℂ)(φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ R532.Decoupling.phaseDomain)
    (Ω:R532.Decoupling.LinePacket)(K R κ δ:ℝ)(N:ℕ)(hK:0<K)
    (hΩ:Function.support ((𝓕 Ω:R532.Decoupling.LinePacket):ℝ→ℂ)⊆Icc (-R) R):
    R532.Decoupling.CFJLZTreeData R532.Decoupling.TubeIndex:=
  R532.Decoupling.literalTreeData T.decouplingTree d32Cutoff Ω φ hf K R κ δ N hK d32Cutoff_support hΩ
    (d32J T (K^2/T.H)) (d32Coef T h) ∅ (d32Leaf T)

theorem d32_data_series (T:BetaFrequencyTree)(h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)
    (φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ R532.Decoupling.phaseDomain)(Ω:R532.Decoupling.LinePacket)
    (K R κ δ M:ℝ)(N:ℕ)(hN:1<N)(hM:0≤M)(hH:8≤T.H)(hHK:T.H≤K)
    (hΩ:Function.support ((𝓕 Ω:R532.Decoupling.LinePacket):ℝ→ℂ)⊆Icc (-R) R)
    (hDer:∀x∈R532.Decoupling.phaseDomain,∀j:ℕ,2≤j→j≤max 2 N→|iteratedDeriv j φ x|≤M):
    let D:=d32Data T h φ hf Ω K R κ δ N (by linarith) hΩ
    let S:=d32Set T h (K^2/T.H)
    ∀k z,Summable (fun i:R532.Decoupling.TubeIndex=>if i∈S∧D.leaf i∈D.T.block 0 k then D.p i*D.w i z else 0)∧
      Summable (fun i:R532.Decoupling.TubeIndex=>if i∈S∧D.leaf i∈D.T.block 0 k then D.F i z else 0):=by
  dsimp only
  let D:=d32Data T h φ hf Ω K R κ δ N (by linarith) hΩ
  let S:=d32Set T h (K^2/T.H)
  let W:=K^2/T.H
  have hW:0<W:=by unfold W;positivity [T.H_pos,show 0<K by linarith]
  obtain ⟨Cp,hCp,hPacket⟩:=R532.Decoupling.actualGroupedPhysical_decay d32Cutoff Ω d32Cutoff_compact d32Cutoff_support hM N
  let M₀:ℝ:=(1/4)*(∫ξ,‖h ξ‖^2)
  have hM₀:0≤M₀:=by unfold M₀;positivity
  have hFreq:∀i∈S,R532.Decoupling.literalTubeFreq T.decouplingTree i∈T.decouplingTree.interval 0 (d32Leaf T i):=
    fun i hi=>(d32_leaf_valid T i hi.1).2
  apply R532.Decoupling.actual_tree_leaf_series D S
    (R532.Decoupling.literalTubeFreq T.decouplingTree) Prod.fst Prod.snd hW T.H_pos hCp hM₀ hN rfl
    (fun i hi=>hi.2.le) (d32_mass_budget T h hh hLp hW) (fun i hi=>rfl) hFreq (fun i hi=>rfl)
    (fun i _ j _=>R532.Decoupling.literalTubeFreq_pair_inj _ i j)
  intro i hi z
  have hν:=T.decouplingTree.interval_bound (d32_leaf_valid T i hi.1).1 (hFreq i hi)
  have hJ:∀j∈d32J T W i,(i.2:ℝ)*W≤R532.Decoupling.tubeTranslation T.H j∧
      R532.Decoupling.tubeTranslation T.H j≤(i.2:ℝ)*W+W:=by
    intro j hj
    obtain ⟨ha,hb⟩:=d32_group_property T W i j hj
    exact ⟨ha,by linarith⟩
  exact hPacket φ hf (R532.Decoupling.literalTubeFreq T.decouplingTree i) T.H K W ((i.2:ℝ)*W) R hH hHK rfl hν hDer hΩ _ _ hJ z

end R532.CFJLZSelection
