module
public import R532.ActualCFJLZTreeAncestors

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal

def BetaFrequencyTree.nodeCodes (T:BetaFrequencyTree):Finset ℕ :=
  (Finset.range ((T.depth+1)*(T.Hnat+1))).filter (fun j=>T.validNode (j/(T.Hnat+1),j%(T.Hnat+1)))

def BetaFrequencyTree.nodeDecode (T:BetaFrequencyTree)(j:ℕ):FrequencyNode :=
  (j/(T.Hnat+1),j%(T.Hnat+1))

def BetaFrequencyTree.nodeEncode (T:BetaFrequencyTree)(I:FrequencyNode):ℕ :=
  I.1*(T.Hnat+1)+I.2

theorem BetaFrequencyTree.nodeCount_le (T:BetaFrequencyTree)(r:ℕ):T.nodeCount r ≤ T.Hnat:=
  Nat.pow_le_pow_right (by have:=T.branching_ge;omega) (Nat.sub_le _ _)

theorem BetaFrequencyTree.nodeDecode_encode (T:BetaFrequencyTree)(I:FrequencyNode)(hI:T.validNode I):
    T.nodeDecode (T.nodeEncode I)=I:=by
  have hK:I.2<T.Hnat+1:=hI.2.trans_le (Nat.le_succ_of_le (T.nodeCount_le I.1))
  unfold BetaFrequencyTree.nodeDecode BetaFrequencyTree.nodeEncode
  have hs:T.Hnat+1>0:=by omega
  apply Prod.ext
  · rw [Nat.mul_comm I.1,Nat.mul_add_div hs,Nat.div_eq_of_lt hK,add_zero]
  · rw [Nat.mul_comm I.1,Nat.mul_add_mod,Nat.mod_eq_of_lt hK]

theorem BetaFrequencyTree.nodeEncode_mem (T:BetaFrequencyTree)(I:FrequencyNode)(hI:T.validNode I):
    T.nodeEncode I∈T.nodeCodes:=by
  have hK:I.2<T.Hnat+1:=hI.2.trans_le (Nat.le_succ_of_le (T.nodeCount_le I.1))
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr ?_,?_⟩
  · unfold BetaFrequencyTree.nodeEncode
    have HH:=Nat.mul_le_mul_right (T.Hnat+1) (Nat.succ_le_succ hI.1)
    rw [Nat.succ_mul,Nat.succ_mul] at HH
    rw [Nat.add_mul,one_mul]
    omega
  · change T.validNode (T.nodeDecode (T.nodeEncode I))
    rw [T.nodeDecode_encode I hI]
    exact hI

theorem BetaFrequencyTree.nodeCodes_valid (T:BetaFrequencyTree){j:ℕ}(hj:j∈T.nodeCodes):
    T.validNode (T.nodeDecode j):=(Finset.mem_filter.mp hj).2

def BetaFrequencyTree.nodes (T:BetaFrequencyTree):Finset FrequencyNode :=
  T.nodeCodes.image T.nodeDecode

theorem BetaFrequencyTree.nodes_mem_iff (T:BetaFrequencyTree)(I:FrequencyNode):
    I∈T.nodes ↔ T.validNode I :=by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp h
    exact T.nodeCodes_valid hj
  · intro h
    exact Finset.mem_image.mpr ⟨T.nodeEncode I,T.nodeEncode_mem I h,T.nodeDecode_encode I h⟩

def BetaFrequencyTree.recordCarrier (T:BetaFrequencyTree)(j:ℕ):Finset FrequencyNode:=
  T.nodes.filter (fun I=>T.ancestor I (T.nodeDecode j))

def BetaFrequencyTree.recordRadius (T:BetaFrequencyTree)(j:ℕ):ℝ:=
  1/T.scale (T.nodeDecode j).1

def BetaFrequencyTree.recordThreshold (T:BetaFrequencyTree)(K θ η:ℝ)(j:ℕ):ℝ:=
  K^θ*(T.recordRadius j)^η

theorem BetaFrequencyTree.recordRadius_pos (T:BetaFrequencyTree)(j:ℕ):0<T.recordRadius j:=
  div_pos (by norm_num) (T.scale_pos _)

theorem BetaFrequencyTree.recordRadius_bounds (T:BetaFrequencyTree)(j:ℕ):
    1/T.H ≤ T.recordRadius j ∧ T.recordRadius j ≤ 1:=by
  refine ⟨one_div_le_one_div_of_le (T.scale_pos _) (T.scale_le_H _),?_⟩
  exact (div_le_iff₀ (T.scale_pos _)).mpr (by simpa using T.scale_one_le (T.nodeDecode j).1)

theorem BetaFrequencyTree.recordThreshold_nonneg (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K):
    ∀j∈T.nodeCodes,0 ≤ T.recordThreshold K θ η j :=by
  intro j _
  exact mul_nonneg (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg (T.recordRadius_pos j).le _)

def BetaFrequencyTree.deleteGroup (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K)(G:Finset FrequencyNode):
    List ℕ×Finset FrequencyNode :=
  heavyDelete T.nodeCodes T.recordCarrier (T.recordThreshold K θ η) (T.recordThreshold_nonneg hK) G

theorem BetaFrequencyTree.deleteGroup_spec (T:BetaFrequencyTree){K θ η:ℝ}(hK:0<K)(G:Finset FrequencyNode)
    (hG:∀I∈G,T.validNode I):
    let result:=T.deleteGroup (θ:=θ) (η:=η) hK G
    result.2⊆G ∧ (∀j∈result.1,T.validNode (T.nodeDecode j)) ∧
    (∀J,T.validNode J → ((result.2.filter (fun I=>T.ancestor I J)).card:ℝ) ≤ 
      K^θ*(1/T.scale J.1)^η*(result.2.card:ℝ)) ∧
    (∀I∈G,I∈result.2 ↔ ∀j∈result.1,¬T.ancestor I (T.nodeDecode j)):=by
  classical
  dsimp
  let result:=T.deleteGroup (θ:=θ) (η:=η) hK G
  have H:=heavyDelete_spec T.nodeCodes T.recordCarrier (T.recordThreshold K θ η) (T.recordThreshold_nonneg hK) G
  refine ⟨H.1,fun j hj=>T.nodeCodes_valid (H.2.1 j hj),?_,?_⟩
  · intro J hJ
    have HH:=H.2.2.1 (T.nodeEncode J) (T.nodeEncode_mem J hJ)
    have hEq:result.2∩T.recordCarrier (T.nodeEncode J)=result.2.filter (fun I=>T.ancestor I J):=by
      ext I
      simp only [Finset.mem_inter,Finset.mem_filter,BetaFrequencyTree.recordCarrier,T.nodeDecode_encode J hJ]
      exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,T.nodes_mem_iff I |>.mpr (hG I (H.1 h.1)),h.2⟩⟩
    simp only [BetaFrequencyTree.recordThreshold,BetaFrequencyTree.recordRadius,T.nodeDecode_encode J hJ] at HH
    convert HH using 1
    congr 1
    congr 1
    ext I
    simp only [Finset.mem_inter,Finset.mem_filter,BetaFrequencyTree.recordCarrier,T.nodeDecode_encode J hJ]
    constructor
    · intro h
      exact ⟨h.1,(T.nodes_mem_iff I).mpr (hG I (H.1 h.1)),h.2⟩
    · intro h
      exact ⟨h.1,h.2.2⟩
    rfl

  · intro I hI
    have HH:=H.2.2.2 I hI
    unfold BetaFrequencyTree.deleteGroup
    rw [HH]
    constructor <;> intro h j hj
    · intro hA
      exact h j hj (Finset.mem_filter.mpr ⟨(T.nodes_mem_iff I).mpr (hG I hI),hA⟩)
    · intro hA
      exact h j hj (Finset.mem_filter.mp hA).2

theorem BetaFrequencyTree.deleteGroup_records_scale (T:BetaFrequencyTree){K θ η:ℝ}
    (hK:0<K)(hη:0<η)(G:Finset FrequencyNode)(j:ℕ)
    (hj:j∈(T.deleteGroup (θ:=θ) (η:=η) hK G).1):
    1/T.H ≤ T.recordRadius j ∧ T.recordRadius j<K^(-θ/η) :=by
  refine ⟨(T.recordRadius_bounds j).1,?_⟩
  have h:=heavyDelete_record_threshold T.nodeCodes T.recordCarrier (T.recordThreshold K θ η) (T.recordThreshold_nonneg hK) G j hj
  unfold BetaFrequencyTree.recordThreshold at h
  have hKp:0<K^θ:=Real.rpow_pos_of_pos hK _
  have hPow:(T.recordRadius j)^η<(K^θ)⁻¹:=by
    rw [←one_div]
    apply (lt_div_iff₀ hKp).mpr
    linarith only [h,show T.recordRadius j ^ η * K ^ θ=K^θ*T.recordRadius j ^ η by ring]
  have hEq:(K^(-θ/η))^η=(K^θ)⁻¹:=by
    rw [←Real.rpow_mul hK.le,show (-θ/η)*η= -θ by field_simp [hη.ne'],Real.rpow_neg hK.le]
  rw [←hEq] at hPow
  exact (Real.rpow_lt_rpow_iff (T.recordRadius_pos j).le (Real.rpow_pos_of_pos hK _).le hη).mp hPow

theorem BetaFrequencyTree.deleteGroup_record_count (T:BetaFrequencyTree){K θ η:ℝ}
    (hK:0<K)(G:Finset FrequencyNode)(r:ℕ):
    let a:=1/T.scale r
    let q:=K^θ*a^η
    let n:=heavyCount (fun j=>(T.nodeDecode j).1=r) (T.deleteGroup (θ:=θ) (η:=η) hK G).1
    0<n → q<1 ∧ (n:ℝ) ≤ 1+Real.log (G.card:ℝ)/q :=by
  intro a q n hn
  obtain ⟨j,hj,hjr⟩:=(heavyCount_pos_iff _ _).mp hn
  have H:=heavyDelete_record_threshold T.nodeCodes T.recordCarrier (T.recordThreshold K θ η) (T.recordThreshold_nonneg hK) G j hj
  have hqEq:T.recordThreshold K θ η j=q:=by unfold q a BetaFrequencyTree.recordThreshold BetaFrequencyTree.recordRadius;rw [hjr]
  have hq:0<q:=by unfold q a;positivity [T.scale_pos r]
  have hq1:q<1:=hqEq ▸ H
  refine ⟨hq1,?_⟩
  exact heavyDelete_count_log T.nodeCodes T.recordCarrier (T.recordThreshold K θ η) (T.recordThreshold_nonneg hK)
    (fun j=>(T.nodeDecode j).1=r) hq hq1
    (fun j _ hj=>by unfold q a BetaFrequencyTree.recordThreshold BetaFrequencyTree.recordRadius;rw [hj])
    G hn

end R532.CFJLZSelection
