module
public import R604.PublicPaperVocabulary
public import R604.ActualFlatGridCells
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section
namespace R604
open MeasureTheory Set Filter MvPolynomial
open scoped ENNReal
noncomputable section

-- Source declaration relocated unchanged to PublicPaperVocabulary: flatGridCube

-- Source declaration relocated unchanged to PublicPaperVocabulary: flatGridPolynomial

-- Source declaration relocated unchanged to PublicPaperVocabulary: flatGridComplement

theorem flatGridPolynomial_degree (k m:ℕ):
    (flatGridPolynomial k m).totalDegree≤k*(m-1):=by
  unfold flatGridPolynomial
  apply (totalDegree_finsetProd _ _).trans
  have H:∀i:Fin k,(∏j∈Finset.Icc 1 (m-1),(X i-C ((j:ℝ)/(m:ℝ))):MvPolynomial (Fin k) ℝ).totalDegree≤m-1:=by
    intro i
    refine (totalDegree_finsetProd _ _).trans ?_
    calc _≤∑j∈Finset.Icc 1 (m-1),1:=
          Finset.sum_le_sum fun j _=>by
            exact (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X i)
         _=_:=by simp [Nat.card_Icc]
  calc _≤∑_:Fin k,(m-1):=Finset.sum_le_sum fun i _=>H i
       _=_:=by simp

theorem flatGridComplement_iff {k m:ℕ} (z:Ambient k):
    z∈flatGridComplement k m ↔ z∈flatGridCube k ∧
      ∀i:Fin k,∀j∈Finset.Icc 1 (m-1),z i≠(j:ℝ)/(m:ℝ):=by
  simp [flatGridComplement,flatGridPolynomial,Finset.prod_ne_zero_iff,sub_ne_zero]

theorem flatGridCell_subset_complement {k m:ℕ} (hm:0<m) (q:Fin k→Fin m):
    flatGridCell q⊆flatGridComplement k m:=by
  intro z hz
  rw [flatGridComplement_iff]
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hC:∀i:Fin k,0≤((q i).val:ℝ)/(m:ℝ) ∧ (((q i).val:ℝ)+1)/(m:ℝ)≤1:=by
    intro i
    exact ⟨by positivity,(div_le_one hmR).mpr (by exact_mod_cast (Nat.succ_le_of_lt (q i).isLt))⟩
  refine ⟨fun i=>⟨(hC i).1.trans_lt (hz i).1,(hz i).2.trans_le (hC i).2⟩,?_⟩
  intro i j hj hEq
  rcases le_or_gt j (q i).val with H|H
  · have H':(j:ℝ)/(m:ℝ)≤((q i).val:ℝ)/(m:ℝ):=div_le_div_of_nonneg_right (by exact_mod_cast H) hmR.le
    exact (not_le_of_gt (hz i).1) (hEq ▸ H')
  · have H':(((q i).val:ℝ)+1)/(m:ℝ)≤(j:ℝ)/(m:ℝ):=div_le_div_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt H)) hmR.le
    exact (not_le_of_gt (hz i).2) (hEq ▸ H')

theorem flatGridComplement_cover {k m:ℕ} (hm:0<m):
    flatGridComplement k m=⋃q:Fin k→Fin m,flatGridCell q:=by
  ext z
  constructor
  · intro hz
    obtain ⟨hC,hWall⟩:=(flatGridComplement_iff z).mp hz
    have hmR:0<(m:ℝ):=by exact_mod_cast hm
    let q0:Fin k→ℕ:=fun i=>⌊(m:ℝ)*z i⌋₊
    have hQ0:∀i:Fin k,0≤(m:ℝ)*z i:=fun i=>mul_nonneg hmR.le (hC i).1.le
    have hQm:∀i:Fin k,q0 i<m:=by
      intro i
      exact (Nat.floor_lt (hQ0 i)).mpr (by nlinarith [mul_lt_mul_of_pos_left (hC i).2 hmR])
    let q:Fin k→Fin m:=fun i=>⟨q0 i,hQm i⟩
    refine mem_iUnion.mpr ⟨q,?_⟩
    intro i
    have h1:(q0 i:ℝ)≤(m:ℝ)*z i:=Nat.floor_le (hQ0 i)
    have h2:(m:ℝ)*z i<(q0 i:ℝ)+1:=Nat.lt_floor_add_one _
    have hStrict:(q0 i:ℝ)<(m:ℝ)*z i:=by
      by_contra! H
      have HE:(q0 i:ℝ)=(m:ℝ)*z i:=le_antisymm h1 H
      have HQ:1≤q0 i:=by
        by_contra! H0
        have HZ:q0 i=0:=by omega
        rw [HZ,Nat.cast_zero] at HE
        nlinarith [mul_pos hmR (hC i).1]
      have Hqm:=hQm i
      have hWall' :=hWall i (q0 i) (Finset.mem_Icc.mpr ⟨HQ,by omega⟩)
      apply hWall'
      exact ((eq_div_iff hmR.ne').mpr (by nlinarith)).symm.symm
    change (q0 i:ℝ)/(m:ℝ)<z i ∧ z i<((q0 i:ℝ)+1)/(m:ℝ)
    exact ⟨(div_lt_iff₀ hmR).mpr (by linarith), (lt_div_iff₀ hmR).mpr (by linarith)⟩
  · intro h
    obtain ⟨q,hq⟩:=mem_iUnion.mp h
    exact flatGridCell_subset_complement hm q hq

theorem flatGridCell_component {k m:ℕ} (hm:0<m) (q:Fin k→Fin m):
    flatGridCell q=connectedComponentIn (flatGridComplement k m) (flatGridCenter q):=by
  have hC:=flatGridCenter_mem hm q
  have hSub:=flatGridCell_subset_complement hm q
  apply Subset.antisymm ((flatGridCell_convex q).isPreconnected.subset_connectedComponentIn hC hSub)
  intro x hx
  have hX:=connectedComponentIn_subset (flatGridComplement k m) (flatGridCenter q) hx
  obtain ⟨hCube,hWall⟩:=(flatGridComplement_iff x).mp hX
  have hCenter:=mem_connectedComponentIn (hSub hC)
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  intro i
  let C:=connectedComponentIn (flatGridComplement k m) (flatGridCenter q)
  let P:Set ℝ:=(fun z:Ambient k=>z i) '' C
  have hPC:IsPreconnected P:=isPreconnected_connectedComponentIn.image _ (by fun_prop)
  have hInt:=hPC.ordConnected
  have hpX:x i∈P:=⟨x,hx,rfl⟩
  have hpC:flatGridCenter q i∈P:=⟨flatGridCenter q,hCenter,rfl⟩
  have hCM:=hC i
  constructor
  · by_contra! hL
    have hQ:1≤(q i).val:=by
      by_contra! H
      have HZ:(q i).val=0:=by omega
      rw [HZ,Nat.cast_zero,zero_div] at hL
      exact not_le_of_gt (hCube i).1 hL
    have hL':((q i).val:ℝ)/(m:ℝ)∈P:=hInt.out hpX hpC ⟨hL,hCM.1.le⟩
    obtain ⟨y,hy,hY⟩:=hL'
    have hyC:=connectedComponentIn_subset (flatGridComplement k m) (flatGridCenter q) hy
    have H:=(flatGridComplement_iff y).mp hyC
    exact H.2 i (q i).val (Finset.mem_Icc.mpr ⟨hQ,by omega⟩) hY
  · by_contra! hU
    have hQ:(q i).val+1≤m-1:=by
      by_contra! H
      have HZ:(q i).val+1=m:=by omega
      have HE:(((q i).val:ℝ)+1)/(m:ℝ)=1:=by
        rw [←Nat.cast_one,←Nat.cast_add,HZ,div_self hmR.ne']
        norm_num
      rw [HE] at hU
      exact not_le_of_gt (hCube i).2 hU
    have hU':(((q i).val:ℝ)+1)/(m:ℝ)∈P:=hInt.out hpC hpX ⟨hCM.2.le,hU⟩
    obtain ⟨y,hy,hY⟩:=hU'
    have hyC:=connectedComponentIn_subset (flatGridComplement k m) (flatGridCenter q) hy
    have H:=(flatGridComplement_iff y).mp hyC
    have hY':y i=((q i).val+1:ℕ)/(m:ℝ):=by exact_mod_cast hY
    exact H.2 i ((q i).val+1) (Finset.mem_Icc.mpr ⟨by omega,hQ⟩) hY'

end
end R604
