module

public import R466.ActualCDScaleChoice
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! Genuine finite Gram row and off-diagonal normalized evaluation
bounds for the infinite countable union of actual reflected quilts. -/
namespace R466.CD
noncomputable section
open Classical Complex Set Filter
open scoped BigOperators ComplexConjugate Topology

def quiltMajorant (i:QuiltIndex):ℝ := (2:ℝ)⁻¹^(i.1+10)/quiltN i.1

lemma quiltMajorant_nonneg (i:QuiltIndex):0≤quiltMajorant i:=by unfold quiltMajorant; positivity [quiltN_pos i.1]

lemma quiltMajorant_fiber (n:ℕ):(∑'l:SymQuiltLabel n,quiltMajorant ⟨n,l⟩)=(2:ℝ)⁻¹^(n+10):=by
  rw [tsum_fintype]
  simp only [quiltMajorant,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change quiltN n*((2:ℝ)⁻¹^(n+10)/quiltN n)=(2:ℝ)⁻¹^(n+10)
  field_simp [(quiltN_pos n).ne']

lemma quiltMajorant_summable : Summable quiltMajorant:=by
  apply (summable_sigma_of_nonneg quiltMajorant_nonneg).mpr
  refine ⟨fun n=>Summable.of_finite,?_⟩
  simp_rw [quiltMajorant_fiber,pow_add]
  exact (summable_geometric_of_lt_one (by norm_num:0≤(2:ℝ)⁻¹) (by norm_num)).mul_right _

lemma quiltMajorant_total : (∑'i:QuiltIndex,quiltMajorant i)=1/512:=by
  rw [quiltMajorant_summable.tsum_sigma' (fun n=>Summable.of_finite)]
  simp_rw [quiltMajorant_fiber,pow_add]
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num:0≤(2:ℝ)⁻¹) (by norm_num)]
  norm_num

lemma budget_le_majorant_left {i j:QuiltIndex} (h:i.1≤j.1):
    scaleBudget j.1≤quiltMajorant i:=by
  have h0:=scaleBudget_bound h
  unfold quiltMajorant
  rw [show i.1+j.1+10=i.1+10+j.1 by omega,pow_add] at h0
  apply h0.trans
  have hN1:=quiltN_one_le j.1
  have hPow:(2:ℝ)⁻¹^j.1≤1:=pow_le_one₀ (by norm_num) (by norm_num)
  apply (div_le_div_iff₀ (mul_pos (quiltN_pos _) (quiltN_pos _)) (quiltN_pos _)).mpr
  have hP:(2:ℝ)⁻¹^(i.1+10)*(2:ℝ)⁻¹^j.1≤(2:ℝ)⁻¹^(i.1+10)*quiltN j.1:=
    mul_le_mul_of_nonneg_left (hPow.trans hN1) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hP (quiltN_pos i.1).le]

lemma budget_le_majorant_right {i j:QuiltIndex} (h:i.1≤j.1):
    scaleBudget j.1≤quiltMajorant j:=by
  have h0:=scaleBudget_bound h
  unfold quiltMajorant
  rw [show i.1+j.1+10=j.1+10+i.1 by omega,pow_add,mul_comm (quiltN i.1)] at h0
  apply h0.trans
  have hN1:=quiltN_one_le i.1
  have hPow:(2:ℝ)⁻¹^i.1≤1:=pow_le_one₀ (by norm_num) (by norm_num)
  apply (div_le_div_iff₀ (mul_pos (quiltN_pos _) (quiltN_pos _)) (quiltN_pos _)).mpr
  have hP:(2:ℝ)⁻¹^(j.1+10)*(2:ℝ)⁻¹^i.1≤(2:ℝ)⁻¹^(j.1+10)*quiltN i.1:=
    mul_le_mul_of_nonneg_left (hPow.trans hN1) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hP (quiltN_pos j.1).le]

lemma selectedQuilt_cross_majorant (L:ℕ) (hL:2≤L) {i j:QuiltIndex} (h:i.1≠j.1):
    crossControls L (quiltMajorant j) (selectedQuilt L hL i) (selectedQuilt L hL j):=by
  have hbase:crossControls L (scaleBudget (max i.1 j.1)) (selectedQuilt L hL i) (selectedQuilt L hL j):=by
    rcases lt_or_gt_of_ne h with hij|hji
    · simpa [max_eq_right hij.le] using selectedQuilt_cross L hL hij
    · simpa [max_eq_left hji.le] using crossControls_symm (selectedQuilt_cross L hL hji)
  have hb:scaleBudget (max i.1 j.1)≤quiltMajorant j:=by
    rcases le_total i.1 j.1 with h1|h1
    · rw [max_eq_right h1]
      exact budget_le_majorant_right h1
    · rw [max_eq_left h1]
      exact budget_le_majorant_left h1
  exact ⟨hbase.1.trans hb,hbase.2.1.trans hb,fun p hp hp2=>
    ⟨(hbase.2.2 p hp hp2).1.trans hb,(hbase.2.2 p hp hp2).2.trans hb⟩⟩

def blockSet (n:ℕ):Finset QuiltIndex:=
  (Finset.univ:Finset (SymQuiltLabel n)).map ⟨Sigma.mk n,fun x y h=>eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩

lemma blockSet_mem (n:ℕ) (i:QuiltIndex):i∈blockSet n↔i.1=n:=by
  rcases i with ⟨i,l⟩
  by_cases h:i=n
  · subst i
    constructor
    · intro _;rfl
    · intro _
      exact Finset.mem_map.mpr ⟨l,Finset.mem_univ _,rfl⟩
  · constructor
    · intro hM
      obtain ⟨j,_,he⟩:=Finset.mem_map.mp hM
      exact (h (congrArg Sigma.fst he).symm).elim
    · exact fun he=>(h he).elim

lemma block_row_bound (L:ℕ) (hL:2≤L) (i:QuiltIndex):
    (∑j∈blockSet i.1,cdGramSq (selectedQuilt L hL i) (selectedQuilt L hL j))≤65536:=by
  rcases i with ⟨n,l⟩
  unfold blockSet
  rw [Finset.sum_map]
  exact symmetricQuilt_gram_row (selectedScale_range L hL n).1 (selectedScale_range L hL n).2 n l

theorem selectedQuilt_globalGram (L:ℕ) (hL:2≤L) (i:QuiltIndex) (J:Finset QuiltIndex):
    (∑j∈J,cdGramSq (selectedQuilt L hL i) (selectedQuilt L hL j))≤65537:=by
  let g:=fun j=>cdGramSq (selectedQuilt L hL i) (selectedQuilt L hL j)
  have hnon:∀j,0≤g j:=fun j=>cdGramSq_nonneg (selectedQuilt_disk L hL _) (selectedQuilt_disk L hL _)
  have hSplit : (∑j∈J,g j)=(∑j∈J.filter (fun j=>j.1=i.1),g j)+
      ∑j∈J.filter (fun j=>j.1≠i.1),g j := by
    symm; exact Finset.sum_filter_add_sum_filter_not J (fun j=>j.1=i.1) g
  have hSame:(∑j∈J.filter (fun j=>j.1=i.1),g j)≤65536:=by
    apply le_trans _ (block_row_bound L hL i)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj=>(blockSet_mem _ _).mpr (Finset.mem_filter.mp hj).2) (fun j _ _=>hnon j)
  have hOther:(∑j∈J.filter (fun j=>j.1≠i.1),g j)≤1/512:=by
    calc
      _≤∑j∈J.filter (fun j=>j.1≠i.1),quiltMajorant j:=by
        apply Finset.sum_le_sum
        intro j hj
        exact (selectedQuilt_cross_majorant L hL (Ne.symm (Finset.mem_filter.mp hj).2)).1
      _≤∑'j,quiltMajorant j:=quiltMajorant_summable.sum_le_tsum _ (fun j _=>quiltMajorant_nonneg _)
      _=_:=quiltMajorant_total
  change (∑j∈J,g j)≤_
  rw [hSplit]
  linarith

lemma cdGramSq_self {z:CDPoint} (hz:cdDisk z):cdGramSq z z=1:=by
  have he:cdDenom z z=cdWeight z:=by
    unfold cdDenom cdWeight
    apply Finset.prod_congr rfl
    intro j hj
    have hh:conj (z j)*z j=((‖z j‖^2:ℝ):ℂ):=by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [hh,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith [hz j,norm_nonneg (z j)])]
  rw [cdGramSq,he,pow_two,div_self (mul_ne_zero (cdWeight_pos hz).ne' (cdWeight_pos hz).ne')]

lemma evalAbs_equal_weight (k:ℕ) {p:ℝ} (hp:0<p) {z w:CDPoint}
    (hz:cdDisk z) (hw:cdDisk w) (hW:cdWeight z=cdWeight w):
    evalAbs (2*k) p z w=(cdGramSq z w)^k:=by
  unfold evalAbs cdGramSq
  rw [hW,←Real.rpow_add (cdWeight_pos hw),show 1/p+(((2*k:ℕ):ℝ)-1/p)=((2*k:ℕ):ℝ) by ring]
  rw [Real.rpow_natCast,div_pow,←pow_mul,←pow_two,←pow_mul]

/-- Existence of one fixed even power, independent of p and every quilt
depth, making within-block off-diagonal matrix norm small. -/
lemma chooseEvalPower : ∃k:ℕ,1≤k ∧ 65536*(8/9:ℝ)^(k-1)≤1/4:=by
  have h:= (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤(8/9:ℝ)) (by norm_num)).const_mul 65536
  have he:∀ᶠ n:ℕ in atTop,65536*(8/9:ℝ)^n<1/4:=h.eventually (eventually_lt_nhds (by norm_num))
  obtain ⟨n,hn⟩:=eventually_atTop.mp he
  exact ⟨n+1,by omega,by simpa using (hn n le_rfl).le⟩


lemma selectedQuilt_same_weight (L:ℕ) (hL:2≤L) {i j:QuiltIndex} (h:i.1=j.1):
    cdWeight (selectedQuilt L hL i)=cdWeight (selectedQuilt L hL j):=by
  rcases i with ⟨n,l⟩
  rcases j with ⟨m,b⟩
  change n=m at h
  subst m
  unfold selectedQuilt
  rw [symmetricQuilt_weight (selectedScale_range L hL n).1 (selectedScale_range L hL n).2,
    symmetricQuilt_weight (selectedScale_range L hL n).1 (selectedScale_range L hL n).2]

lemma selectedQuilt_same_sep (L:ℕ) (hL:2≤L) {i j:QuiltIndex} (h:i.1=j.1) (hne:i≠j):
    cdGramSq (selectedQuilt L hL i) (selectedQuilt L hL j)≤8/9:=by
  rcases i with ⟨n,l⟩
  rcases j with ⟨m,b⟩
  change n=m at h
  subst m
  have h':l≠b:=fun h=>hne (by subst b; rfl)
  exact symmetricQuilt_sep (selectedScale_range L hL n).1 (selectedScale_range L hL n).2 _ h'

lemma selectedQuilt_injective (L:ℕ) (hL:2≤L):
    Function.Injective (selectedQuilt L hL):=by
  intro i j he
  by_contra hne
  have hG:cdGramSq (selectedQuilt L hL i) (selectedQuilt L hL j)=1:=by
    rw [←he,cdGramSq_self (selectedQuilt_disk L hL i)]
  by_cases h:i.1=j.1
  · have hh:=selectedQuilt_same_sep L hL h hne
    rw [hG] at hh; norm_num at hh
  · have hh:=(selectedQuilt_cross_majorant L hL h).1
    rw [hG] at hh
    have hM : quiltMajorant j≤1/512:=by
      rw [←quiltMajorant_total]
      simpa using quiltMajorant_summable.sum_le_tsum {j} (fun i _=>quiltMajorant_nonneg _)
    linarith

lemma selectedQuilt_eval_same_row (k:ℕ) (hk:1≤k) (hL:2≤2*k)
    (hSmall:65536*(8/9:ℝ)^(k-1)≤1/4) {p:ℝ} (hp:1≤p)
    (i:QuiltIndex) (J:Finset QuiltIndex):
    (∑j∈J.filter (fun j=>j.1=i.1 ∧ j≠i),
      evalAbs (2*k) p (selectedQuilt (2*k) hL i) (selectedQuilt (2*k) hL j))≤1/4:=by
  let z:=selectedQuilt (2*k) hL
  let I:=J.filter (fun j=>j.1=i.1 ∧ j≠i)
  have hZ:∀i,cdDisk (z i):=selectedQuilt_disk _ _
  have hBound:∀j∈I,evalAbs (2*k) p (z i) (z j)≤(8/9:ℝ)^(k-1)*cdGramSq (z i) (z j):=by
    intro j hj
    have hJ:=(Finset.mem_filter.mp hj).2
    rw [evalAbs_equal_weight k (by linarith) (hZ i) (hZ j) (selectedQuilt_same_weight _ _ hJ.1.symm)]
    have hG:=selectedQuilt_same_sep (2*k) hL hJ.1.symm hJ.2.symm
    have hN:=cdGramSq_nonneg (hZ i) (hZ j)
    have hh:=pow_le_pow_left₀ hN hG (k-1)
    nth_rw 1 [show k=k-1+1 by omega]
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right hh hN
  calc
    _≤∑j∈I,(8/9:ℝ)^(k-1)*cdGramSq (z i) (z j):=Finset.sum_le_sum hBound
    _=(8/9:ℝ)^(k-1)*∑j∈I,cdGramSq (z i) (z j):=by rw [Finset.mul_sum]
    _≤(8/9:ℝ)^(k-1)*65536:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ (block_row_bound (2*k) hL i)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj=>(blockSet_mem _ _).mpr (Finset.mem_filter.mp hj).2.1)
        (fun j _ _=>cdGramSq_nonneg (hZ i) (hZ j))
    _≤_:=by rwa [mul_comm]

/-- Full off-diagonal normalized trace matrix row and column sums are both
<1/2, simultaneously every 1≤p≤2, for a single sequence of points. -/
theorem selectedQuilt_eval_matrix (k:ℕ) (hk:1≤k) (hL:2≤2*k)
    (hSmall:65536*(8/9:ℝ)^(k-1)≤1/4) {p:ℝ} (hp:1≤p) (hp2:p≤2)
    (i:QuiltIndex) (J:Finset QuiltIndex):
    (∑j∈J,if j=i then 0 else evalAbs (2*k) p (selectedQuilt _ hL i) (selectedQuilt _ hL j))≤1/2 ∧
    (∑j∈J,if j=i then 0 else evalAbs (2*k) p (selectedQuilt _ hL j) (selectedQuilt _ hL i))≤1/2:=by
  let z:=selectedQuilt (2*k) hL
  let u:=fun j=>if j=i then 0 else evalAbs (2*k) p (z i) (z j)
  let v:=fun j=>if j=i then 0 else evalAbs (2*k) p (z j) (z i)
  let I:=J.filter (fun j=>j.1=i.1)
  let O:=J.filter (fun j=>j.1≠i.1)
  have hI:(∑j∈I,u j)≤1/4:=by
    have hEq:(∑j∈I,u j)=(∑j∈J.filter (fun j=>j.1=i.1 ∧ j≠i),evalAbs (2*k) p (z i) (z j)):=by
      unfold I u
      rw [←Finset.filter_filter]
      conv_rhs => rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h:j=i <;> simp [h]
    rw [hEq]
    exact selectedQuilt_eval_same_row k hk hL hSmall hp i J
  have hV:(∑j∈I,v j)=(∑j∈I,u j):=by
    apply Finset.sum_congr rfl
    intro j hj
    have h: j.1=i.1:=(Finset.mem_filter.mp hj).2
    unfold u v
    by_cases he:j=i
    · simp [he]
    · simp only [he,if_false]
      rw [evalAbs_equal_weight k (by linarith) (selectedQuilt_disk _ hL j) (selectedQuilt_disk _ hL i)
        (selectedQuilt_same_weight _ hL h),evalAbs_equal_weight k (by linarith)
        (selectedQuilt_disk _ hL i) (selectedQuilt_disk _ hL j) (selectedQuilt_same_weight _ hL h.symm),
        cdGramSq_symm (z j) (z i)]
  have hOther:(∑j∈O,u j)≤1/512 ∧ (∑j∈O,v j)≤1/512:=by
    have hBound:∀j∈O,u j≤quiltMajorant j ∧ v j≤quiltMajorant j:=by
      intro j hj
      have h: j.1≠i.1:=(Finset.mem_filter.mp hj).2
      have hne:j≠i:=fun he=>h (congrArg Sigma.fst he)
      have hh:=(selectedQuilt_cross_majorant (2*k) hL h.symm).2.2 p hp hp2
      simpa [u,v,hne] using hh
    have hSum:(∑j∈O,quiltMajorant j)≤1/512:=
      (quiltMajorant_summable.sum_le_tsum O (fun j _=>quiltMajorant_nonneg _)).trans_eq quiltMajorant_total
    exact ⟨(Finset.sum_le_sum (fun j hj=>(hBound j hj).1)).trans hSum,
      (Finset.sum_le_sum (fun j hj=>(hBound j hj).2)).trans hSum⟩
  have hu:(∑j∈J,u j)=(∑j∈I,u j)+(∑j∈O,u j):=by
    symm;exact Finset.sum_filter_add_sum_filter_not J (fun j=>j.1=i.1) u
  have hv:(∑j∈J,v j)=(∑j∈I,v j)+(∑j∈O,v j):=by
    symm;exact Finset.sum_filter_add_sum_filter_not J (fun j=>j.1=i.1) v
  change (∑j∈J,u j)≤1/2 ∧ (∑j∈J,v j)≤1/2
  rw [hu,hv,hV]
  exact ⟨by linarith [hI,hOther.1],by linarith [hI,hOther.2]⟩

end
end R466.CD
