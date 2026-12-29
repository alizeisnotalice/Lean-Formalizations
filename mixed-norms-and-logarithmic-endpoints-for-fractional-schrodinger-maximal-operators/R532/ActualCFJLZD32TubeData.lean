module
public import R532.ActualCFJLZD32Coordinate

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def d32J (T:BetaFrequencyTree)(W:ℝ)(i:R532.Decoupling.TubeIndex):Finset ℤ:=
  cfjlzTubeGroup T.H W i.2

def d32Coef (T:BetaFrequencyTree)(h:ℝ→ℂ)(i:R532.Decoupling.TubeIndex):ℤ→ℂ:=
  cfjlzTubeCoeff T h (d32Key T i)

def d32Set (T:BetaFrequencyTree)(h:ℝ→ℂ)(W:ℝ):Set R532.Decoupling.TubeIndex:=
  {i|d32Valid T i∧0<cfjlzTubeMass T h W (d32Key T i) i.2}

def d32Leaf (T:BetaFrequencyTree)(i:R532.Decoupling.TubeIndex):ℕ:=
  BetaFrequencyTree.freqLeaf (d32Key T i)

theorem d32_mass_eq (T:BetaFrequencyTree)(h:ℝ→ℂ)(W:ℝ)(i:R532.Decoupling.TubeIndex):
    R532.Decoupling.literalGroupMass T.decouplingTree (d32J T W) (d32Coef T h) i=
      cfjlzTubeMass T h W (d32Key T i) i.2:=rfl

theorem d32_group_property (T:BetaFrequencyTree)(W:ℝ)(i:R532.Decoupling.TubeIndex)(j:ℤ)
    (hj:j∈d32J T W i):
    (i.2:ℝ)*W≤R532.Decoupling.tubeTranslation T.H j∧R532.Decoupling.tubeTranslation T.H j≤((i.2:ℝ)+1)*W:=by
  obtain ⟨ha,hb⟩:=(cfjlzTubeGroup_mem T.H_pos i.2 j).mp hj
  exact ⟨ha,hb.le⟩

theorem d32_leaf_valid (T:BetaFrequencyTree)(i:R532.Decoupling.TubeIndex)(hi:d32Valid T i):
    d32Leaf T i<T.decouplingTree.nodeCount 0∧
      R532.Decoupling.literalTubeFreq T.decouplingTree i∈T.decouplingTree.interval 0 (d32Leaf T i):=by
  rw [d32Freq_eq T i hi]
  constructor
  · simpa [R532.Decoupling.CFJLZTree.nodeCount,BetaFrequencyTree.decouplingTree,d32Leaf] using T.freqLeaf_valid hi.2
  · change T.freq (d32Key T i)∈T.interval 0 (d32Leaf T i)
    apply (T.freq_mem_interval_iff (r:=0) (by omega) _ _).mpr
    simp [BetaFrequencyTree.block,d32Leaf]

theorem d32_mass_budget (T:BetaFrequencyTree)(h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume){W:ℝ}(hW:0<W)
    (s:Finset R532.Decoupling.TubeIndex):
    (∑i∈s.filter (fun i=>i∈d32Set T h W),R532.Decoupling.literalGroupMass T.decouplingTree (d32J T W) (d32Coef T h) i)
      ≤(1/4)*(∫ξ,‖h ξ‖^2):=by
  let U:=s.filter (fun i=>i∈d32Set T h W)
  let f:↥U→SelectionTubeIndex T:=fun i=>(⟨d32Key T i.val,((Finset.mem_filter.mp i.property).2).1.2⟩,i.val.2)
  have hInj:Function.Injective f:=by
    intro i j he
    apply Subtype.ext
    have hi:=d32Valid_inverse T i.val ((Finset.mem_filter.mp i.property).2).1
    have hj:=d32Valid_inverse T j.val ((Finset.mem_filter.mp j.property).2).1
    change d32Index T (f i)=i.val at hi
    change d32Index T (f j)=j.val at hj
    rw [←hi,←hj,he]
  let V:=U.attach.map ⟨f,hInj⟩
  have hEq:(∑i∈U,R532.Decoupling.literalGroupMass T.decouplingTree (d32J T W) (d32Coef T h) i)=∑i∈V,selectionTubeMass T h W i:=by
    rw [Finset.sum_map,←Finset.sum_attach U]
    apply Finset.sum_congr rfl
    intro i hi
    rw [d32_mass_eq]
    rfl
  have hBudget:=selectionTube_mass_budget T h hh hLp W hW
  rw [hEq]
  exact (hBudget.2.1.sum_le_tsum V (fun i _=>hBudget.1 i)).trans hBudget.2.2

theorem d32_weight_eq (T:BetaFrequencyTree)(W:ℝ)(φ:ℝ→ℝ)(N:ℕ)(i:R532.Decoupling.TubeIndex)
    (hi:d32Valid T i)(z:Plane):
    R532.Decoupling.tubeWeight W (deriv φ (R532.Decoupling.literalTubeFreq T.decouplingTree i)) ((i.2:ℝ)*W) N
      (R532.Decoupling.planeChart.symm z)=cfjlzTubeWeight W (deriv φ (T.freq (d32Key T i))) N i.2 z:=by
  rw [d32Freq_eq T i hi,R532.Decoupling.planeChart_symm_apply]
  simp only [R532.Decoupling.tubeWeight,cfjlzTubeWeight,cfjlzTubeRelDistance,R532.Decoupling.planePair_zero,R532.Decoupling.planePair_one]
  ring_nf

end R532.CFJLZSelection
