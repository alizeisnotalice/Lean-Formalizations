module

public import R324.FiniteDisjointPath
public import Mathlib

/-! ## R324.GreedyFinitePath -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

/-- Genuine bounded finite greedy path: scan original ordered times and
retain the last accepted value, only changing at a strict lam jump. -/
def greedyIndex (a:Time N→E)(lam:ℝ):ℕ→Time N
  | 0=>0
  | k+1=>if h:k+1≤ N then
      if lam<‖a ⟨k+1,by omega⟩-a (greedyIndex a lam k)‖ then ⟨k+1,by omega⟩ else greedyIndex a lam k
    else greedyIndex a lam k

lemma greedyIndex_le (a:Time N→E)(lam:ℝ)(k:ℕ):(greedyIndex a lam k).val≤ k:=by
  induction k with
  | zero=>simp [greedyIndex]
  | succ k ih=>
    simp only [greedyIndex]
    split_ifs <;> simp_all <;> omega

lemma greedyIndex_step (a:Time N→E)(lam:ℝ)(k:ℕ):greedyIndex a lam k≤ greedyIndex a lam (k+1):=by
  simp only [greedyIndex]
  split_ifs
  · exact Fin.le_iff_val_le_val.mpr (Nat.le_succ_of_le (greedyIndex_le a lam k))
  · exact le_rfl
  · exact le_rfl

lemma greedyIndex_mono (a:Time N→E)(lam:ℝ):Monotone (greedyIndex a lam):=
  monotone_nat_of_le_succ (greedyIndex_step a lam)

lemma greedyIndex_advance (a:Time N→E)(lam:ℝ)(k:ℕ)
    (h:greedyIndex a lam k≠greedyIndex a lam (k+1)):
    (greedyIndex a lam (k+1)).val=k+1∧lam<‖a (greedyIndex a lam (k+1))-a (greedyIndex a lam k)‖:=by
  simp only [greedyIndex] at h ⊢
  split_ifs at h ⊢ with hk hJ
  all_goals try contradiction
  exact ⟨rfl,hJ⟩

def greedyApprox (a:Time N→E)(lam:ℝ)(i:Time N):E:=a (greedyIndex a lam i.val)

lemma greedyApprox_error (a:Time N→E){lam:ℝ}(hlam:0≤ lam)(i:Time N):
    ‖a i-greedyApprox a lam i‖≤ lam:=by
  obtain ⟨k,hk⟩:=i
  unfold greedyApprox
  cases k with
  | zero=>simp [greedyIndex,hlam]
  | succ k=>
    simp only [greedyIndex]
    have h:k+1≤ N:=by omega
    rw [dif_pos h]
    split_ifs with hj
    · simp [hlam]
    · exact le_of_not_gt hj

lemma greedyIndex_selected (a:Time N→E)(lam:ℝ)(k:ℕ):
    greedyIndex a lam ((greedyIndex a lam k).val)=greedyIndex a lam k:=by
  induction k with
  | zero=>simp [greedyIndex]
  | succ k ih=>
    by_cases he:greedyIndex a lam k=greedyIndex a lam (k+1)
    · rw [←he,ih]
    · rw [(greedyIndex_advance a lam k he).1]

lemma greedyIndex_selected_change (a:Time N→E)(lam:ℝ)(k:ℕ)(hk:0<(greedyIndex a lam k).val):
    greedyIndex a lam ((greedyIndex a lam k).val-1)≠greedyIndex a lam ((greedyIndex a lam k).val):=by
  have hS:=greedyIndex_selected a lam k
  intro hEq
  have hB:=greedyIndex_le a lam ((greedyIndex a lam k).val-1)
  rw [hEq,hS] at hB
  omega

/-- Each actual accepted time carries a preceding real jump. -/
def acceptedTimes (a:Time N→E)(lam:ℝ):Finset (Time N):=
  Finset.univ.filter fun i=>0 < i.val ∧ greedyIndex a lam (i.val-1)≠greedyIndex a lam i.val

lemma acceptedTimes_contains_selected (a:Time N→E)(lam:ℝ)(k:ℕ)
    (hk:0<(greedyIndex a lam k).val):greedyIndex a lam k∈acceptedTimes a lam:=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,greedyIndex_selected_change a lam k hk⟩

def acceptedPair (a:Time N→E)(lam:ℝ)(i:Time N):Interval N:=
  (greedyIndex a lam (i.val-1),i)

lemma acceptedPair_is_jump (a:Time N→E)(lam:ℝ){i:Time N}(hi:i∈acceptedTimes a lam):
    (acceptedPair a lam i).1<(acceptedPair a lam i).2∧
      lam<‖a (acceptedPair a lam i).2-a (acceptedPair a lam i).1‖:=by
  have H:0 < i.val∧greedyIndex a lam (i.val-1)≠greedyIndex a lam i.val:=(Finset.mem_filter.mp hi).2
  have h:=greedyIndex_advance a lam (i.val-1) (by rw [Nat.sub_add_cancel (by omega)];exact H.2)
  rw [Nat.sub_add_cancel (by omega)] at h
  have he:greedyIndex a lam i.val=i:=Fin.ext h.1
  refine ⟨?_,?_⟩
  · change greedyIndex a lam (i.val-1) < i
    exact Fin.lt_iff_val_lt_val.mpr (lt_of_le_of_lt (greedyIndex_le a lam _) (by omega))
  · change lam<‖a i-a (greedyIndex a lam (i.val-1))‖
    have hh:=h.2
    simpa only [he] using hh

lemma acceptedPair_order (a:Time N→E)(lam:ℝ){i j:Time N}
    (hi:i∈acceptedTimes a lam)(hij:i<j):
    (acceptedPair a lam i).2≤(acceptedPair a lam j).1:=by
  have H:0 < i.val∧greedyIndex a lam (i.val-1)≠greedyIndex a lam i.val:=(Finset.mem_filter.mp hi).2
  have h:=greedyIndex_advance a lam (i.val-1) (by rw [Nat.sub_add_cancel (by omega)];exact H.2)
  rw [Nat.sub_add_cancel (by omega)] at h
  have he:greedyIndex a lam i.val=i:=Fin.ext h.1
  change i≤ greedyIndex a lam (j.val-1)
  rw [←he]
  apply greedyIndex_mono
  exact Nat.le_pred_of_lt (Fin.lt_iff_val_lt_val.mp hij)

theorem acceptedTimes_le_jumpCount (a:Time N→E)(lam:ℝ):
    (acceptedTimes a lam).card≤ finiteJumpCount a lam:=by
  let S:Finset (Interval N):=(acceptedTimes a lam).image (acceptedPair a lam)
  have hS:FiniteJumpFamily a lam S:=by
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro p hp
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
      exact (acceptedPair_is_jump a lam hi).1
    · rintro p hp q hq hne
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hq
      have hij:i≠j:=fun he=>hne (congrArg (acceptedPair a lam) he)
      rcases lt_or_gt_of_ne hij with h|h
      · exact Or.inl (acceptedPair_order a lam hi h)
      · exact Or.inr (acceptedPair_order a lam hj h)
    · intro p hp
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
      exact (acceptedPair_is_jump a lam hi).2
  have hCard:S.card=(acceptedTimes a lam).card:=
    Finset.card_image_of_injective _ (fun i j h=>congrArg Prod.snd h)
  rw [←hCard]
  exact finiteJumpCount_ge hS
end
end R324

end

/-! ## R324.GreedyJumpComparison -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

def mappedGreedyPair (a:Time N→E)(lam:ℝ)(p:Interval N):Interval N:=
  (greedyIndex a lam p.1.val,greedyIndex a lam p.2.val)

lemma mappedGreedyPair_jump (a:Time N→E)(lam t:ℝ)(ht:0≤ t)
    {p:Interval N}(hp:p.1<p.2)(hj:t<‖greedyApprox a lam p.2-greedyApprox a lam p.1‖):
    (mappedGreedyPair a lam p).1<(mappedGreedyPair a lam p).2 ∧
        t<‖a (mappedGreedyPair a lam p).2-a (mappedGreedyPair a lam p).1‖:=by
  refine ⟨?_,hj⟩
  apply lt_of_le_of_ne
  · exact greedyIndex_mono a lam (Fin.le_iff_val_le_val.mp hp.le)
  · intro he
    change greedyIndex a lam p.1.val=greedyIndex a lam p.2.val at he
    unfold greedyApprox at hj
    rw [he,sub_self,norm_zero] at hj
    exact (not_lt_of_ge ht) hj

/-- True disjoint selected pairs transfer every positive-threshold jump of
the greedy approximation to exactly one original disjoint jump. -/
lemma greedy_filter_le_jumpCount (a:Time N→E)(lam t:ℝ)(ht:0≤ t)
    {S:Finset (Interval N)}(hS:DisjointFamily S):
    (S.filter (fun p=>t<‖greedyApprox a lam p.2-greedyApprox a lam p.1‖)).card≤ finiteJumpCount a t:=by
  let T:=S.filter (fun p=>t<‖greedyApprox a lam p.2-greedyApprox a lam p.1‖)
  let U:=T.image (mappedGreedyPair a lam)
  have hT:T⊆S:=Finset.filter_subset _ _
  have hh:∀p∈T,(mappedGreedyPair a lam p).1<(mappedGreedyPair a lam p).2 ∧
        t<‖a (mappedGreedyPair a lam p).2-a (mappedGreedyPair a lam p).1‖:=by
    intro p hp
    exact mappedGreedyPair_jump a lam t ht (hS.1 p (hT hp)) (Finset.mem_filter.mp hp).2
  have hOrd:∀p∈T,∀q∈T,p≠q→(mappedGreedyPair a lam p).2≤(mappedGreedyPair a lam q).1∨
      (mappedGreedyPair a lam q).2≤(mappedGreedyPair a lam p).1:=by
    intro p hp q hq hne
    rcases hS.2 p (hT hp) q (hT hq) hne with h|h
    · exact Or.inl (greedyIndex_mono a lam (Fin.le_iff_val_le_val.mp h))
    · exact Or.inr (greedyIndex_mono a lam (Fin.le_iff_val_le_val.mp h))
  have hU:FiniteJumpFamily a t U:=by
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro p hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      exact (hh q hq).1
    · rintro p hp q hq hne
      obtain ⟨p',hp',rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨q',hq',rfl⟩:=Finset.mem_image.mp hq
      exact hOrd p' hp' q' hq' (fun h=>hne (congrArg (mappedGreedyPair a lam) h))
    · rintro p hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      exact (hh q hq).2
  have hCard:U.card=T.card:=by
    apply Finset.card_image_iff.mpr
    intro p hp q hq he
    by_contra hn
    rcases hOrd p hp q hq hn with h|h
    · rw [←he] at h
      exact (not_le_of_gt (hh p hp).1) h
    · rw [he] at h
      exact (not_le_of_gt (hh q hq).1) h
  change T.card≤_
  rw [←hCard]
  exact finiteJumpCount_ge hU

/-- Every nonzero increment of a disjoint family of greedy approximant
intervals consumes a distinct actual accepted stop. -/
lemma greedy_nonzero_filter_le (a:Time N→E)(lam:ℝ){S:Finset (Interval N)}
    (hS:DisjointFamily S):
    (S.filter (fun p=>0 < ‖greedyApprox a lam p.2-greedyApprox a lam p.1‖)).card≤ finiteJumpCount a lam:=by
  let T:=S.filter (fun p=>0 < ‖greedyApprox a lam p.2-greedyApprox a lam p.1‖)
  let f:Interval N→Time N:=fun p=>greedyIndex a lam p.2.val
  have hT:T⊆S:=Finset.filter_subset _ _
  have hh:∀p∈T,(mappedGreedyPair a lam p).1<(mappedGreedyPair a lam p).2:=by
    intro p hp
    exact (mappedGreedyPair_jump a lam 0 le_rfl (hS.1 p (hT hp)) (Finset.mem_filter.mp hp).2).1
  have hsub:T.image f⊆acceptedTimes a lam:=by
    intro i hi
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hi
    apply acceptedTimes_contains_selected
    exact lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_iff_val_lt_val.mp (hh p hp))
  have hCard:(T.image f).card=T.card:=by
    apply Finset.card_image_iff.mpr
    intro p hp q hq he
    by_contra hn
    rcases hS.2 p (hT hp) q (hT hq) hn with h|h
    · have hm:=greedyIndex_mono a lam (Fin.le_iff_val_le_val.mp h)
      change f p≤(mappedGreedyPair a lam q).1 at hm
      rw [he] at hm
      exact (not_le_of_gt (hh q hq)) hm
    · have hm:=greedyIndex_mono a lam (Fin.le_iff_val_le_val.mp h)
      change f q≤(mappedGreedyPair a lam p).1 at hm
      rw [←he] at hm
      exact (not_le_of_gt (hh p hp)) hm
  change T.card≤_
  rw [←hCard]
  exact (Finset.card_le_card hsub).trans (acceptedTimes_le_jumpCount a lam)
end
end R324

end

/-! ## R324.GreedyDyadicPower -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

/-- Pointwise layer representation with true dyadic upper brackets. -/
lemma dyadic_pow_majorant (d lam r:ℝ)(hd:0≤ d)(hlam:0<lam)(hr:0<r):
  ENNReal.ofReal (d^r)≤
    (if 0<d then ENNReal.ofReal ((2*lam)^r) else 0)+
    ∑'k:ℕ,if ((2:ℝ)^k)*lam<d then ENNReal.ofReal (((2:ℝ)^(k+1)*lam)^r) else 0:=by
  by_cases hd0:d=0
  · simp [hd0,Real.zero_rpow hr.ne']
  by_cases h:d≤2*lam
  · rw [if_pos (lt_of_le_of_ne hd (Ne.symm hd0))]
    exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hd h hr.le)).trans le_self_add
  have hEx:∃k:ℕ,d≤2^k*lam:=by
    obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt (d/lam) (by norm_num:1<(2:ℝ))
    exact ⟨k,(div_lt_iff₀ hlam).mp hk |>.le⟩
  let k:=Nat.find hEx
  have hk:d≤2^k*lam:=Nat.find_spec hEx
  have hkpos:0<k:=by
    by_contra h0
    have he:k=0:=by omega
    rw [he,pow_zero,one_mul] at hk
    linarith
  have hp:2^(k-1)*lam<d:=lt_of_not_ge (Nat.find_min hEx (by omega))
  have hterm:ENNReal.ofReal (d^r)≤
      (if ((2:ℝ)^(k-1))*lam<d then ENNReal.ofReal (((2:ℝ)^((k-1)+1)*lam)^r) else 0):=by
    rw [if_pos hp,Nat.sub_add_cancel (by omega)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hd hk hr.le)
  have hsum := le_tsum (fun i : ℕ => if (2:ℝ)^i*lam<d then
    ENNReal.ofReal (((2:ℝ)^(i+1)*lam)^r) else 0) (k-1)
  exact hterm.trans (hsum.trans le_add_self)

/-- Actual greedy power bound, uniformly in finite time-set cardinality.
No interpolation or norm equivalence is assumed. -/
theorem finite_greedy_variation_power_bound (a:Time N→E){lam r:ℝ}(hlam:0<lam)(hr:0<r):
    finiteVariationPower (greedyApprox a lam) r ≤
      ENNReal.ofReal ((2*lam)^r)*(finiteJumpCount a lam:ℝ≥0∞)+
      ∑'k:ℕ,ENNReal.ofReal (((2:ℝ)^(k+1)*lam)^r)*
        (finiteJumpCount a (((2:ℝ)^k)*lam):ℝ≥0∞):=by
  unfold finiteVariationPower
  apply Finset.sup_le
  intro S hSm
  have hS:DisjointFamily S:=(Finset.mem_filter.mp hSm).2
  let d:Interval N→ℝ:=fun p=>‖greedyApprox a lam p.2-greedyApprox a lam p.1‖
  let b:ℝ≥0∞:=ENNReal.ofReal ((2*lam)^r)
  let c:ℕ→ℝ≥0∞:=fun k=>ENNReal.ofReal (((2:ℝ)^(k+1)*lam)^r)
  calc
   (∑p∈S,ENNReal.ofReal (d p^r)) ≤
      ∑p∈S,((if 0<d p then b else 0)+∑'k:ℕ,if ((2:ℝ)^k)*lam<d p then c k else 0):=by
      apply Finset.sum_le_sum
      intro p hp
      exact dyadic_pow_majorant _ _ _ (norm_nonneg _) hlam hr
   _= (∑p∈S,if 0<d p then b else 0)+
       ∑'k:ℕ,∑p∈S,if ((2:ℝ)^k)*lam<d p then c k else 0:=by
      rw [Finset.sum_add_distrib]
      congr 1
      clear hS hSm
      induction S using Finset.induction_on with
      | empty=>simp
      | @insert p S hp ih=>
        simp only [Finset.sum_insert hp]
        rw [ih,ENNReal.tsum_add]
   _≤ _:=by
      apply add_le_add
      · rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_right (by exact_mod_cast greedy_nonzero_filter_le a lam hS) _
      · apply ENNReal.tsum_le_tsum
        intro k
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_right (by exact_mod_cast greedy_filter_le_jumpCount a lam _ (by positivity) hS) _
end
end R324

end

/-! ## R324.PositiveMomentSummation -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {X:Type*}[MeasurableSpace X]

/-- Subadditive power of the true nonnegative L^s quasi-norm, with no
assumption on finiteness of the underlying measure. -/
def positiveMoment (μ:Measure X)(s:ℝ)(f:X→ℝ≥0∞):ℝ≥0∞:=
  if 1≤ s then (∫⁻x,f x^s ∂μ)^(1/s) else ∫⁻x,f x^s ∂μ

lemma positiveMoment_mono (μ:Measure X){s:ℝ}(hs:0<s){f g:X→ℝ≥0∞}(h:∀x,f x≤ g x):
    positiveMoment μ s f≤ positiveMoment μ s g:=by
  unfold positiveMoment
  split_ifs
  · apply ENNReal.rpow_le_rpow _ (by positivity)
    exact lintegral_mono (fun x=>ENNReal.rpow_le_rpow (h x) hs.le)
  · exact lintegral_mono (fun x=>ENNReal.rpow_le_rpow (h x) hs.le)

lemma positiveMoment_add (μ:Measure X){s:ℝ}(hs:0<s){f g:X→ℝ≥0∞}
    (hf:Measurable f)(hg:Measurable g):
    positiveMoment μ s (fun x=>f x+g x)≤ positiveMoment μ s f+positiveMoment μ s g:=by
  unfold positiveMoment
  split_ifs with h
  · exact ENNReal.lintegral_Lp_add_le hf.aemeasurable hg.aemeasurable h
  · calc
      (∫⁻x,(f x+g x)^s ∂μ) ≤ ∫⁻x,f x^s+g x^s ∂μ:=
        lintegral_mono (fun x=>ENNReal.rpow_add_le_add_rpow _ _ hs.le (le_of_not_ge h))
      _=(∫⁻x,f x^s ∂μ)+(∫⁻x,g x^s ∂μ):=lintegral_add_left' (hf.pow_const s).aemeasurable _

lemma positiveMoment_zero (μ:Measure X){s:ℝ}(hs:0<s):positiveMoment μ s (fun _=>0)=0:=by
  simp [positiveMoment,hs,ENNReal.zero_rpow_of_pos hs,ENNReal.zero_rpow_of_pos (one_div_pos.mpr hs)]

lemma positiveMoment_mul_const (μ:Measure X){s:ℝ}(hs:0<s)(c:ℝ≥0∞)
    {f:X→ℝ≥0∞}(hf:Measurable f):
    positiveMoment μ s (fun x=>c*f x)=c^(min 1 s)*positiveMoment μ s f:=by
  unfold positiveMoment
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le,lintegral_const_mul'' (c^s) (hf.pow_const s).aemeasurable]
  split_ifs with h
  · rw [min_eq_left h,ENNReal.rpow_one,ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul]
    congr 2
    field_simp [hs.ne'] <;> simp
  · rw [min_eq_right (le_of_not_ge h)]

lemma rpow_iSup_positive {s:ℝ}(hs:0<s)(f:ℕ→ℝ≥0∞):
    (⨆n,f n)^s=⨆n,(f n)^s:=by
  let e:ℝ≥0∞≃oℝ≥0∞:=(ENNReal.strictMono_rpow_of_pos hs).orderIsoOfSurjective _
      (ENNReal.rpow_left_bijective hs.ne.symm).2
  exact e.map_iSup f

lemma positiveMoment_iSup (μ:Measure X){s:ℝ}(hs:0<s)
    {f:ℕ→X→ℝ≥0∞}(hf:∀n,Measurable (f n))(hm:Monotone f):
    positiveMoment μ s (fun x=>⨆n,f n x)=⨆n,positiveMoment μ s (f n):=by
  unfold positiveMoment
  simp_rw [rpow_iSup_positive hs]
  rw [lintegral_iSup (fun n=>(hf n).pow_const s) (fun i j hij x=>ENNReal.rpow_le_rpow (hm hij x) hs.le)]
  by_cases h:1≤ s
  · simp only [if_pos h,rpow_iSup_positive (one_div_pos.mpr hs)]
  · simp only [if_neg h]

/-- Uniform countable quasi-Minkowski inequality, directly for actual
Lebesgue moments; power min(1,s) is indispensable at s<1. -/
theorem positiveMoment_tsum (μ:Measure X){s:ℝ}(hs:0<s)
    (f:ℕ→X→ℝ≥0∞)(hf:∀n,Measurable (f n)):
    positiveMoment μ s (fun x=>∑'n,f n x)≤∑'n,positiveMoment μ s (f n):=by
  have hfin:∀n,positiveMoment μ s (fun x=>∑i∈Finset.range n,f i x)≤
      ∑i∈Finset.range n,positiveMoment μ s (f i):=by
    intro n
    induction n with
    | zero=>simp [positiveMoment_zero μ hs]
    | succ n ih=>
      simp only [Finset.sum_range_succ]
      exact (positiveMoment_add μ hs ((Finset.range n).measurable_sum (fun i _=>hf i)) (hf n)).trans (add_le_add_left ih _)
  simp_rw [ENNReal.tsum_eq_iSup_nat]
  rw [positiveMoment_iSup μ hs (fun n=>(Finset.range n).measurable_sum (fun i _=>hf i))]
  · exact iSup_mono hfin
  · intro i j hij x
    exact Finset.sum_le_sum_of_subset (fun x hx => Finset.mem_range.mpr ((Finset.mem_range.mp hx).trans_le hij))
end
end R324

end

/-! ## R324.GreedyMomentBound -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E][MeasurableSpace E][BorelSpace E][MeasurableSub₂ E]
variable {X:Type*}[MeasurableSpace X]

lemma jumpCount_ennreal_measurable (a:X→Time N→E)(ha:∀i,Measurable (fun x=>a x i))(lam:ℝ):
    Measurable (fun x=>(finiteJumpCount (a x) lam:ℝ≥0∞)):=by
  exact (show Measurable (fun n:ℕ=>(n:ℝ≥0∞)) by exact measurable_of_countable _) |>.comp (finiteJumpCount_measurable a ha lam)

lemma ofReal_rpow_pos (x:ℝ)(hx:0≤ x){s:ℝ}(hs:0≤ s):
    (ENNReal.ofReal x)^s=ENNReal.ofReal (x^s):=
  ENNReal.ofReal_rpow_of_nonneg hx hs

lemma layer_constant_budget {r s lam J a:ℝ}(hr:0<r)(hs:0<s)(hlam:0<lam)(hJ:0<J)(ha:0<a):
    (ENNReal.ofReal ((2*a*lam)^r))^(min 1 s)*
      ENNReal.ofReal ((J/(a*lam))^(2*min 1 s))=
      ENNReal.ofReal ((2^r*lam^(r-2)*J^2)^(min 1 s)*a^((r-2)*min 1 s)):=by
  let t:=min 1 s
  have ht:0<t:=lt_min zero_lt_one hs
  have hpos:0<a*lam:=mul_pos ha hlam
  have h1:0≤(2*a*lam)^r:=Real.rpow_nonneg (by positivity) _
  rw [ofReal_rpow_pos _ h1 ht.le,←ENNReal.ofReal_mul (Real.rpow_nonneg h1 _)]
  congr 1
  have hL:((2*a*lam)^r)^t=(2:ℝ)^(r*t)*a^(r*t)*lam^(r*t):=by
    rw [←Real.rpow_mul (by positivity:0≤2*a*lam),Real.mul_rpow (by positivity:0≤2*a) hlam.le,
      Real.mul_rpow (by norm_num:0≤(2:ℝ)) ha.le]
  change ((2*a*lam)^r)^t*(J/(a*lam))^(2*t)=(2^r*lam^(r-2)*J^2)^t*a^((r-2)*t)
  rw [hL,Real.div_rpow hJ.le hpos.le,Real.mul_rpow ha.le hlam.le]
  rw [Real.mul_rpow (by positivity:0≤2^r*lam^(r-2)) (by positivity:0≤ J^2),
    Real.mul_rpow (by positivity:0≤(2:ℝ)^r) (by positivity:0≤ lam^(r-2))]
  rw [←Real.rpow_mul (by norm_num:0≤(2:ℝ)),←Real.rpow_mul hlam.le]
  rw [←Real.rpow_natCast J 2,←Real.rpow_mul hJ.le]
  norm_num
  have hA:a^(r*t)=a^(2*t)*a^((r-2)*t):=by rw [←Real.rpow_add ha];congr 1;ring
  have hB:lam^(r*t)=lam^(2*t)*lam^((r-2)*t):=by rw [←Real.rpow_add hlam];congr 1;ring
  rw [hA,hB]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos ha (2*t)),ne_of_gt (Real.rpow_pos_of_pos hlam (2*t))]
  <;> ring

/-- Genuine finite MSZ approximant estimate on arbitrary measure spaces.
The jump budget is the actual finite disjoint count, and no interpolation
norm equivalence is used. -/
theorem greedy_variation_moment_bound (μ:Measure X)(a:X→Time N→E)
    (ha:∀i,Measurable (fun x=>a x i)){s r lam J:ℝ}
    (hs:0<s)(hr:0<r)(hr2:r<2)(hlam:0<lam)(hJ:0<J)
    (hJump:∀u,0<u→positiveMoment μ s (fun x=>(finiteJumpCount (a x) u:ℝ≥0∞))≤
      ENNReal.ofReal ((J/u)^(2*min 1 s))):
    positiveMoment μ s (fun x=>finiteVariationPower (greedyApprox (a x) lam) r)≤
      ENNReal.ofReal ((2^r*lam^(r-2)*J^2)^(min 1 s))*
        (1+∑'k:ℕ,ENNReal.ofReal (((2:ℝ)^k)^((r-2)*min 1 s))):=by
  let b:X→ℝ≥0∞:=fun x=>ENNReal.ofReal ((2*lam)^r)*(finiteJumpCount (a x) lam:ℝ≥0∞)
  let c:ℕ→X→ℝ≥0∞:=fun k x=>ENNReal.ofReal (((2:ℝ)^(k+1)*lam)^r)*
        (finiteJumpCount (a x) (((2:ℝ)^k)*lam):ℝ≥0∞)
  have hb:Measurable b:=measurable_const.mul (jumpCount_ennreal_measurable a ha lam)
  have hc:∀k,Measurable (c k):=fun k=>measurable_const.mul (jumpCount_ennreal_measurable a ha _)
  let C:=ENNReal.ofReal ((2^r*lam^(r-2)*J^2)^(min 1 s))
  have hbB:positiveMoment μ s b≤ C:=by
    unfold b
    rw [positiveMoment_mul_const μ hs _ (jumpCount_ennreal_measurable a ha lam)]
    refine (mul_le_mul_right (hJump lam hlam) _).trans ?_
    have he:=layer_constant_budget hr hs hlam hJ (a:=1) (by norm_num)
    simpa [C] using he.le
  have hcB:∀k,positiveMoment μ s (c k)≤ C*ENNReal.ofReal (((2:ℝ)^k)^((r-2)*min 1 s)):=by
    intro k
    unfold c
    rw [positiveMoment_mul_const μ hs _ (jumpCount_ennreal_measurable a ha _)]
    refine (mul_le_mul_right (hJump _ (by positivity)) _).trans ?_
    have he:=layer_constant_budget hr hs hlam hJ (a:=(2:ℝ)^k) (by positivity)
    rw [pow_succ] 
    rw [mul_comm ((2:ℝ)^k) 2,mul_assoc] -- align 2*a*lam using ring
    have h₂:2*((2:ℝ)^k*lam)=2*(2:ℝ)^k*lam:=by ring
    rw [h₂,he,ENNReal.ofReal_mul (by positivity)]
  calc
    positiveMoment μ s (fun x=>finiteVariationPower (greedyApprox (a x) lam) r)
      ≤ positiveMoment μ s (fun x=>b x+∑'k,c k x):=
        positiveMoment_mono μ hs (fun x=>finite_greedy_variation_power_bound (a x) hlam hr)
    _≤ positiveMoment μ s b+positiveMoment μ s (fun x=>∑'k,c k x):=
      positiveMoment_add μ hs hb (Measurable.tsum hc)
    _≤ C+∑'k:ℕ,C*ENNReal.ofReal (((2:ℝ)^k)^((r-2)*min 1 s)) :=
      add_le_add hbB ((positiveMoment_tsum μ hs c hc).trans (ENNReal.tsum_le_tsum hcB))
    _=_:=by rw [ENNReal.tsum_mul_left,mul_add,mul_one]
end
end R324

end

/-! ## R324.FinitePathMeasurable -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E][MeasurableSpace E][BorelSpace E][MeasurableSub₂ E]
variable {X:Type*}[MeasurableSpace X]

lemma greedyApprox_succ (a:Time N→E)(lam:ℝ)(k:ℕ)(hk:k+1≤ N):
    greedyApprox a lam ⟨k+1,by omega⟩ =
      if lam<‖a ⟨k+1,by omega⟩-greedyApprox a lam ⟨k,by omega⟩‖ then a ⟨k+1,by omega⟩
      else greedyApprox a lam ⟨k,by omega⟩:=by
  simp only [greedyApprox,greedyIndex,dif_pos hk]
  split_ifs with hh <;> simp [hh]

lemma greedyApprox_measurable (a:X→Time N→E)(ha:∀i,Measurable (fun x=>a x i))
    (lam:X→ℝ)(hlam:Measurable lam)(i:Time N):
    Measurable (fun x=>greedyApprox (a x) (lam x) i):=by
  obtain ⟨k,hk⟩:=i
  induction k with
  | zero=>exact ha 0
  | succ k ih=>
    have h:k+1≤ N:=by omega
    have hPrev:Measurable (fun x=>greedyApprox (a x) (lam x) ⟨k,by omega⟩):=ih (by omega)
    simp_rw [greedyApprox_succ (hk:=h)]
    exact Measurable.ite (measurableSet_lt hlam ((ha _).sub hPrev).norm) (ha _) hPrev

lemma finiteVariationPower_measurable (a:X→Time N→E)(ha:∀i,Measurable (fun x=>a x i))(r:ℝ):
    Measurable (fun x=>finiteVariationPower (a x) r):=by
  unfold finiteVariationPower
  let b:Finset (Interval N)→X→ℝ≥0∞:=fun S x=>∑p∈S,ENNReal.ofReal (‖a x p.2-a x p.1‖^r)
  have hb:∀S,Measurable (b S):=fun S=>S.measurable_sum (fun p _=>
    (((ha p.2).sub (ha p.1)).norm.pow_const r).ennreal_ofReal)
  have hm:∀T:Finset (Finset (Interval N)),Measurable (fun x=>T.sup (fun S=>b S x)):=by
    intro T
    induction T using Finset.induction_on with
    | empty=>simpa using (measurable_const:Measurable (fun _:X=>(0:ℝ≥0∞)))
    | @insert S T hS ih=>
      simp_rw [Finset.sup_insert]
      exact (hb S).sup ih
  exact hm _

lemma finiteVariation_measurable (a:X→Time N→E)(ha:∀i,Measurable (fun x=>a x i))(r:ℝ):
    Measurable (fun x=>finiteVariation (a x) r):=
  (finiteVariationPower_measurable a ha r).pow_const _

lemma finiteVariationPower_ne_top (a:Time N→E)(r:ℝ):finiteVariationPower a r≠⊤:=by
  unfold finiteVariationPower
  apply ne_of_lt
  apply (Finset.sup_lt_iff (by simp : (⊥:ℝ≥0∞)<⊤)).mpr
  intro S hS
  exact ENNReal.sum_lt_top.mpr (fun p _=>ENNReal.ofReal_lt_top)

lemma finiteVariation_ne_top (a:Time N→E){r:ℝ}(hr:0<r):finiteVariation a r≠⊤:=by
  unfold finiteVariation
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (finiteVariationPower_ne_top a r)
end
end R324

end

/-! ## R324.GreedyEnergy -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

lemma greedy_nonzero_filter_le_stops (a:Time N→E)(lam:ℝ){S:Finset (Interval N)}
    (hS:DisjointFamily S):
    (S.filter (fun p=>0 < ‖greedyApprox a lam p.2-greedyApprox a lam p.1‖)).card≤(acceptedTimes a lam).card:=by
  let T:=S.filter (fun p=>0 < ‖greedyApprox a lam p.2-greedyApprox a lam p.1‖)
  let f:Interval N→Time N:=fun p=>greedyIndex a lam p.2.val
  have hT:T⊆S:=Finset.filter_subset _ _
  have hh:∀p∈T,(mappedGreedyPair a lam p).1<(mappedGreedyPair a lam p).2:=by
    intro p hp
    exact (mappedGreedyPair_jump a lam 0 le_rfl (hS.1 p (hT hp)) (Finset.mem_filter.mp hp).2).1
  have hsub:T.image f⊆acceptedTimes a lam:=by
    intro i hi
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hi
    apply acceptedTimes_contains_selected
    exact lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_iff_val_lt_val.mp (hh p hp))
  have hCard:(T.image f).card=T.card:=by
    apply Finset.card_image_iff.mpr
    intro p hp q hq he
    by_contra hn
    rcases hS.2 p (hT hp) q (hT hq) hn with h|h
    · have hm:=greedyIndex_mono a lam (Fin.le_iff_val_le_val.mp h)
      change f p≤(mappedGreedyPair a lam q).1 at hm
      rw [he] at hm
      exact (not_le_of_gt (hh q hq)) hm
    · have hm:=greedyIndex_mono a lam (Fin.le_iff_val_le_val.mp h)
      change f q≤(mappedGreedyPair a lam p).1 at hm
      rw [←he] at hm
      exact (not_le_of_gt (hh p hp)) hm
  change T.card≤_
  rw [←hCard]
  exact Finset.card_le_card hsub

lemma finiteJumpCount_le_greedyStops (a:Time N→E){lam:ℝ}(hlam:0≤ lam):
    finiteJumpCount a (2*lam)≤(acceptedTimes a lam).card:=by
  unfold finiteJumpCount
  apply Finset.sup_le
  intro S hS
  have hJ:FiniteJumpFamily a (2*lam) S:=(Finset.mem_filter.mp hS).2
  have hFilter:S.filter (fun p=>0 < ‖greedyApprox a lam p.2-greedyApprox a lam p.1‖)=S:=by
    apply Finset.filter_eq_self.mpr
    intro p hp
    have hh:‖a p.2-a p.1‖≤‖a p.2-greedyApprox a lam p.2‖+
        ‖greedyApprox a lam p.2-greedyApprox a lam p.1‖+‖a p.1-greedyApprox a lam p.1‖:=by
      have he:a p.2-a p.1=(a p.2-greedyApprox a lam p.2)+
        (greedyApprox a lam p.2-greedyApprox a lam p.1)+(greedyApprox a lam p.1-a p.1):=by abel
      conv_lhs=>rw [he]
      rw [←norm_sub_rev (greedyApprox a lam p.1) (a p.1)]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    linarith [greedyApprox_error a hlam p.1,greedyApprox_error a hlam p.2,hJ.2 p hp]
  rw [←hFilter]
  exact greedy_nonzero_filter_le_stops a lam hJ.1

/-- Real stopped energy, including only actual accepted jumps. -/
def greedyCompletedEnergy (a:Time N→ℝ)(lam:ℝ)(k:ℕ):ℝ:=
  ∑i∈Finset.range k, if greedyIndex a lam i≠greedyIndex a lam (i+1) then
    (a (greedyIndex a lam (i+1))-a (greedyIndex a lam i))^2 else 0

lemma greedyCompletedEnergy_nonneg (a:Time N→ℝ)(lam:ℝ)(k:ℕ):0≤ greedyCompletedEnergy a lam k:=
  Finset.sum_nonneg (fun i _=>by split_ifs <;> positivity)

lemma acceptedTimes_card_eq_sum (a:Time N→E)(lam:ℝ):
    (acceptedTimes a lam).card=∑i∈Finset.range N,if greedyIndex a lam i≠greedyIndex a lam (i+1) then (1:ℕ) else 0:=by
  let f:Time N→ℕ:=fun j=>j.val-1
  have hImage:(acceptedTimes a lam).image f=
      (Finset.range N).filter (fun i=>greedyIndex a lam i≠greedyIndex a lam (i+1)):=by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
      have H:0 < j.val∧greedyIndex a lam (j.val-1)≠greedyIndex a lam j.val:=(Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by unfold f;omega),?_⟩
      simpa [f,Nat.sub_add_cancel (by omega:1≤ j.val)] using H.2
    · intro hi
      have hiN:=Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      let j:Time N:=⟨i+1,by omega⟩
      apply Finset.mem_image.mpr
      refine ⟨j,?_ ,by simp [f,j]⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [j] using (Finset.mem_filter.mp hi).2⟩
  have hCard:((acceptedTimes a lam).image f).card=(acceptedTimes a lam).card:=by
    apply Finset.card_image_iff.mpr
    intro i hi j hj he
    have hI:0 < i.val:=(Finset.mem_filter.mp hi).2.1
    have hJ:0 < j.val:=(Finset.mem_filter.mp hj).2.1
    apply Fin.ext
    change i.val-1=j.val-1 at he
    omega
  rw [←hCard,hImage,Finset.card_filter]

lemma greedyStops_energy_bound (a:Time N→ℝ){lam:ℝ}(hlam:0≤ lam):
    lam^2*((acceptedTimes a lam).card:ℝ)≤ greedyCompletedEnergy a lam N:=by
  rw [acceptedTimes_card_eq_sum]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  split_ifs with h
  · have H:lam<‖a (greedyIndex a lam (i+1))-a (greedyIndex a lam i)‖:=
      (greedyIndex_advance a lam i h).2
    rw [Real.norm_eq_abs] at H
    have hh:=sq_abs (a (greedyIndex a lam (i+1))-a (greedyIndex a lam i))
    nlinarith [sq_nonneg (|a (greedyIndex a lam (i+1))-a (greedyIndex a lam i)|-lam)]
  · simp
end
end R324

end

/-! ## R324.PredictableGreedyEnergy -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

/-- Forward greedy held value, extends without changing the finite path
algorithm. -/
def heldValue (a:ℕ→ℝ)(lam:ℝ):ℕ→ℝ
  | 0=>a 0
  | k+1=>if lam < |a (k+1)-heldValue a lam k| then a (k+1) else heldValue a lam k

def pendingValue (a:ℕ→ℝ)(lam:ℝ)(k:ℕ):ℝ:=a k-heldValue a lam k

def completedEnergy (a:ℕ→ℝ)(lam:ℝ):ℕ→ℝ
  | 0=>0
  | k+1=>completedEnergy a lam k+
    if lam < |a (k+1)-heldValue a lam k| then (a (k+1)-heldValue a lam k)^2 else 0

def totalGreedyEnergy (a:ℕ→ℝ)(lam:ℝ)(k:ℕ):ℝ:=
  completedEnergy a lam k+(pendingValue a lam k)^2

lemma heldValue_error (a:ℕ→ℝ){lam:ℝ}(hlam:0≤ lam)(k:ℕ):|pendingValue a lam k|≤ lam:=by
  cases k with
  | zero=>simp [pendingValue,heldValue,hlam]
  | succ k=>
    simp only [pendingValue,heldValue]
    split_ifs with h
    · simp [hlam]
    · exact le_of_not_gt h

lemma completedEnergy_nonneg (a:ℕ→ℝ)(lam:ℝ)(k:ℕ):0≤ completedEnergy a lam k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    simp only [completedEnergy]
    exact add_nonneg ih (by split_ifs <;> positivity)

lemma totalGreedyEnergy_nonneg (a:ℕ→ℝ)(lam:ℝ)(k:ℕ):0≤ totalGreedyEnergy a lam k:=
  add_nonneg (completedEnergy_nonneg a lam k) (sq_nonneg _)

/-- Key predictable-energy identity: a reset merely moves the same square
from the pending account into the completed account. Thus the actual
greedy energy obeys a martingale square identity with predictable pending
value, without invoking any stopped-time black box. -/
theorem totalGreedyEnergy_step (a:ℕ→ℝ)(lam:ℝ)(k:ℕ):
    totalGreedyEnergy a lam (k+1)=totalGreedyEnergy a lam k+
      (a (k+1)-a k)^2+2*pendingValue a lam k*(a (k+1)-a k):=by
  unfold totalGreedyEnergy pendingValue
  simp only [completedEnergy,heldValue]
  split_ifs <;> ring

lemma totalGreedyEnergy_zero (a:ℕ→ℝ)(lam:ℝ):totalGreedyEnergy a lam 0=0:=by
  simp [totalGreedyEnergy,completedEnergy,pendingValue,heldValue]

lemma heldValue_finite_eq (a:ℕ→ℝ)(lam:ℝ){N k:ℕ}(hk:k≤ N):
    heldValue a lam k=greedyApprox (fun i:Time N=>a i.val) lam ⟨k,by omega⟩:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [heldValue,greedyApprox_succ (hk:=hk),←ih (by omega)]
    simp only [Real.norm_eq_abs]

lemma completedEnergy_finite_eq (a:ℕ→ℝ)(lam:ℝ){N k:ℕ}(hk:k≤ N):
    completedEnergy a lam k=greedyCompletedEnergy (fun i:Time N=>a i.val) lam k:=by
  let b:Time N→ℝ:=fun i=>a i.val
  induction k with
  | zero=>simp [completedEnergy,greedyCompletedEnergy]
  | succ k ih=>
    rw [completedEnergy,greedyCompletedEnergy,Finset.sum_range_succ,←greedyCompletedEnergy,
      ←ih (by omega),heldValue_finite_eq a lam (N:=N) (k:=k) (by omega)]
    change _+(if lam < |b ⟨k+1,by omega⟩-b (greedyIndex b lam k)| then _ else _) =
      _+(if greedyIndex b lam k≠greedyIndex b lam (k+1) then _ else _)
    have he:greedyIndex b lam k≠greedyIndex b lam (k+1) ↔
        lam < |b ⟨k+1,by omega⟩-b (greedyIndex b lam k)|:=by
      simp only [greedyIndex,dif_pos hk,Real.norm_eq_abs]
      split_ifs with h
      · simp only [h,iff_true]
        intro hEq
        have hb:=greedyIndex_le b lam k
        rw [hEq] at hb
        simp at hb
      · simp [h]
    by_cases h:lam < |b ⟨k+1,by omega⟩-b (greedyIndex b lam k)|
    · have hne:=he.mpr h
      rw [if_pos h,if_pos hne]
      have hG:greedyIndex b lam (k+1)=⟨k+1,by omega⟩:=Fin.ext (greedyIndex_advance b lam k hne).1
      rw [hG]
      rfl
    · rw [if_neg h,if_neg (mt he.mp h)]

theorem finiteJump_totalGreedyEnergy_bound (a:ℕ→ℝ){lam:ℝ}(hlam:0≤ lam)(N:ℕ):
    lam^2*(finiteJumpCount (fun i:Time N=>a i.val) (2*lam):ℝ)≤ totalGreedyEnergy a lam N:=by
  let b:Time N→ℝ:=fun i=>a i.val
  have hC:finiteJumpCount b (2*lam)≤(acceptedTimes b lam).card:=finiteJumpCount_le_greedyStops b hlam
  have hE:=greedyStops_energy_bound b hlam
  refine (mul_le_mul_of_nonneg_left (by exact_mod_cast hC) (sq_nonneg lam)).trans (hE.trans ?_)
  rw [←completedEnergy_finite_eq a lam (N:=N) (k:=N) le_rfl]
  unfold totalGreedyEnergy
  exact le_add_of_nonneg_right (sq_nonneg _)
end
end R324

end

/-! ## R324.ActualMartingaleJumpL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators MeasureTheory
noncomputable section
set_option maxHeartbeats 4000000
variable {X:Type*}{mX:MeasurableSpace X}{μ:Measure X}{ℱ:Filtration ℕ mX}
variable {f:ℕ→X→ℝ}

/-- The genuine held-value process is adapted to the original
filtration. Its decision at step k only uses information through k. -/
lemma heldValue_adapted (h:StronglyAdapted ℱ f)(lam:ℝ):
    StronglyAdapted ℱ (fun k x=>heldValue (fun i=>f i x) lam k):=by
  intro k
  induction k with
  | zero=>exact h 0
  | succ k ih=>
    have hm:Measurable[ℱ (k+1)] (fun x=>heldValue (fun i=>f i x) lam k):=
      (ih.mono (ℱ.mono (Nat.le_succ k))).measurable
    have hf:Measurable[ℱ (k+1)] (f (k+1)):=(h (k+1)).measurable
    letI : MeasurableSpace X := ℱ (k+1)
    simp_rw [heldValue]
    exact (Measurable.ite (measurableSet_lt measurable_const (hf.sub hm).abs) hf hm).stronglyMeasurable

lemma pendingValue_adapted (h:StronglyAdapted ℱ f)(lam:ℝ):
    StronglyAdapted ℱ (fun k x=>pendingValue (fun i=>f i x) lam k):=
  fun k=>(h k).sub (heldValue_adapted h lam k)

lemma actual_martingale_difference_condExp [SigmaFiniteFiltration μ ℱ](hf:Martingale f ℱ μ)(k:ℕ):
    μ[fun x=>f (k+1) x-f k x|ℱ k]=ᵐ[μ] 0:=by
  have h:=condExp_sub (hf.integrable (k+1)) (hf.integrable k) (ℱ k)
  change μ[f (k+1)-f k|ℱ k]=ᵐ[μ] 0
  refine h.trans ?_
  filter_upwards [hf.condExp_ae_eq (Nat.le_succ k),hf.condExp_ae_eq (le_refl k)] with x h1 h2
  simp only [Pi.sub_apply,Pi.zero_apply,h1,h2,sub_self]

/-- Actual predictable orthogonality by Mathlib conditional expectation.
No stopped martingale or BDG input is assumed. -/
lemma actual_martingale_predictable_cross_zero [SigmaFiniteFiltration μ ℱ](hf:Martingale f ℱ μ)
    (k:ℕ)(b:X→ℝ)(hb:StronglyMeasurable[ℱ k] b)
    (hI:Integrable (fun x=>b x*(f (k+1) x-f k x)) μ):
    ∫x,b x*(f (k+1) x-f k x) ∂μ=0:=by
  let d:X→ℝ:=fun x=>f (k+1) x-f k x
  have hd:Integrable d μ:=(hf.integrable (k+1)).sub (hf.integrable k)
  have hP:=condExp_mul_of_stronglyMeasurable_left hb hI hd
  have hz:μ[b*d|ℱ k]=ᵐ[μ] 0:=by
    refine hP.trans ?_
    filter_upwards [actual_martingale_difference_condExp hf k] with x hx
    simp only [Pi.mul_apply,Pi.zero_apply,hx,mul_zero]
  change ∫x,(b*d) x ∂μ=0
  rw [←integral_condExp (ℱ.le k)]
  rw [integral_congr_ae hz]
  exact integral_zero _ _

lemma integrable_sq_of_bounded {g:X→ℝ}(hg:Integrable g μ){M:ℝ}(hM:∀x,|g x|≤ M):
    Integrable (fun x=>(g x)^2) μ:=by
  have H:=hg.bdd_mul_uniform hg.aestronglyMeasurable ⟨M,fun x=>by simpa only [Real.norm_eq_abs] using hM x⟩
  simpa only [pow_two] using H

/-- True L² jump estimate for a bounded scalar martingale on an arbitrary
sigma-finite filtration. Proof uses exact predictable energy reset, not an
unproved jump inequality. -/
theorem actual_martingale_greedy_energy_expected [SigmaFiniteFiltration μ ℱ](hf:Martingale f ℱ μ)
    {M lam:ℝ}(hM:∀k x,|f k x|≤ M)(hlam:0<lam)(N:ℕ):
    Integrable (fun x=>totalGreedyEnergy (fun i=>f i x) lam N) μ ∧
      (∫x,totalGreedyEnergy (fun i=>f i x) lam N ∂μ)≤∫x,(f N x)^2 ∂μ:=by
  let e:ℕ→X→ℝ:=fun k x=>totalGreedyEnergy (fun i=>f i x) lam k
  let b:ℕ→X→ℝ:=fun k x=>pendingValue (fun i=>f i x) lam k
  let d:ℕ→X→ℝ:=fun k x=>f (k+1) x-f k x
  have hd:∀k,Integrable (d k) μ:=fun k=>(hf.integrable _).sub (hf.integrable _)
  have hdb:∀k x,|d k x|≤2*M:=by
    intro k x
    exact (abs_sub _ _).trans (by linarith [hM (k+1) x,hM k x])
  have hb:∀k,StronglyMeasurable[ℱ k] (b k):=fun k=>pendingValue_adapted hf.stronglyAdapted lam k
  have hbB:∀k x,|b k x|≤ lam:=fun k x=>heldValue_error _ hlam.le _
  have hbbI:∀k,Integrable (fun x=>b k x*d k x) μ:=by
    intro k
    simpa only [mul_comm] using ((hd k).bdd_mul_uniform ((hb k).mono (ℱ.le k)).aestronglyMeasurable
      ⟨lam,fun x=>by simpa only [Real.norm_eq_abs] using hbB k x⟩)
  have hfI:∀k,Integrable (fun x=>f k x*d k x) μ:=by
    intro k
    simpa only [mul_comm] using ((hd k).bdd_mul_uniform ((hf.stronglyMeasurable k).mono (ℱ.le k)).aestronglyMeasurable
      ⟨M,fun x=>by simpa only [Real.norm_eq_abs] using hM k x⟩)
  have hcross:∀k,(∫x,b k x*d k x ∂μ)=0:=fun k=>
    actual_martingale_predictable_cross_zero hf k (b k) (hb k) (hbbI k)
  have hcrossF:∀k,(∫x,f k x*d k x ∂μ)=0:=fun k=>
    actual_martingale_predictable_cross_zero hf k (f k) (hf.stronglyMeasurable k) (hfI k)
  have hd2:∀k,Integrable (fun x=>(d k x)^2) μ:=fun k=>integrable_sq_of_bounded (hd k) (hdb k)
  have hf2:∀k,Integrable (fun x=>(f k x)^2) μ:=fun k=>integrable_sq_of_bounded (hf.integrable k) (hM k)
  have heI:∀k,Integrable (e k) μ:=by
    intro k
    induction k with
    | zero=>simpa [e,totalGreedyEnergy_zero] using (integrable_zero X ℝ μ)
    | succ k ih=>
      have he:(e (k+1))=fun x=>e k x+(d k x)^2+2*(b k x*d k x):=by
        funext x
        rw [show e (k+1) x=e k x+(d k x)^2+2*b k x*d k x from totalGreedyEnergy_step _ _ _]
        ring
      rw [he]
      exact (ih.add (hd2 k)).add ((hbbI k).const_mul 2)
  have hE:∀k,(∫x,e k x ∂μ)≤∫x,(f k x)^2 ∂μ:=by
    intro k
    induction k with
    | zero=>
      rw [show e 0=(fun _=>0) from funext fun x=>totalGreedyEnergy_zero _ _]
      simp only [integral_zero]
      exact integral_nonneg fun x=>sq_nonneg _
    | succ k ih=>
      have he:(e (k+1))=fun x=>e k x+(d k x)^2+2*(b k x*d k x):=by
        funext x
        rw [show e (k+1) x=e k x+(d k x)^2+2*b k x*d k x from totalGreedyEnergy_step _ _ _]
        ring
      rw [he]
      have hIntE:(∫x,e k x+(d k x)^2+2*(b k x*d k x) ∂μ)=
          (∫x,e k x ∂μ)+(∫x,(d k x)^2 ∂μ):=by
        have h1:=integral_add ((heI k).add (hd2 k)) ((hbbI k).const_mul 2)
        simp only [Pi.add_apply] at h1
        rw [h1,integral_add (heI k) (hd2 k),integral_const_mul,hcross k,mul_zero,add_zero]
      rw [hIntE]
      have hh:(fun x=>(f (k+1) x)^2)=fun x=>(f k x)^2+(d k x)^2+2*(f k x*d k x):=by
        funext x
        unfold d
        ring
      rw [hh]
      have hIntF:(∫x,(f k x)^2+(d k x)^2+2*(f k x*d k x) ∂μ)=
          (∫x,(f k x)^2 ∂μ)+(∫x,(d k x)^2 ∂μ):=by
        have h1:=integral_add ((hf2 k).add (hd2 k)) ((hfI k).const_mul 2)
        simp only [Pi.add_apply] at h1
        rw [h1,integral_add (hf2 k) (hd2 k),integral_const_mul,hcrossF k,mul_zero,add_zero]
      rw [hIntF]
      exact add_le_add_left ih _
  exact ⟨heI N,hE N⟩

theorem actual_martingale_finite_jump_L2 [SigmaFiniteFiltration μ ℱ](hf:Martingale f ℱ μ)
    {M lam:ℝ}(hM:∀k x,|f k x|≤ M)(hlam:0<lam)(N:ℕ):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>f i.val x) (2*lam):ℝ≥0∞) ∂μ)
      ≤∫⁻x,ENNReal.ofReal ((f N x)^2) ∂μ:=by
  let e:X→ℝ:=fun x=>totalGreedyEnergy (fun i=>f i x) lam N
  obtain ⟨hE,heI⟩:=actual_martingale_greedy_energy_expected hf hM hlam N
  have hf2:Integrable (fun x=>(f N x)^2) μ:=integrable_sq_of_bounded (hf.integrable N) (hM N)
  let J:X→ℕ:=fun x=>finiteJumpCount (fun i:Time N=>f i.val x) (2*lam)
  have hJM0:Measurable J:=finiteJumpCount_measurable (N:=N) (E:=ℝ)
    (fun x i=>f i.val x) (fun i=>((hf.stronglyMeasurable i.val).mono (ℱ.le i.val)).measurable) (2*lam)
  have hJMe:Measurable (fun x=>(J x:ℝ≥0∞)):=(measurable_of_countable (fun i:ℕ=>(i:ℝ≥0∞))).comp hJM0
  have hJ:∀x,lam^2*(J x:ℝ)≤ e x:=fun x=>finiteJump_totalGreedyEnergy_bound (fun k=>f k x) hlam.le N
  have h1:ENNReal.ofReal (lam^2)*(∫⁻x,(J x:ℝ≥0∞) ∂μ)=∫⁻x,ENNReal.ofReal (lam^2)*(J x:ℝ≥0∞) ∂μ:=
    (lintegral_const_mul (μ:=μ) _ hJMe).symm
  have h2:(∫⁻x,ENNReal.ofReal (lam^2)*(J x:ℝ≥0∞) ∂μ)≤∫⁻x,ENNReal.ofReal (e x) ∂μ:=by
    apply lintegral_mono
    intro x
    change ENNReal.ofReal (lam^2)*((J x:ℕ):ℝ≥0∞)≤ ENNReal.ofReal (e x)
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hJ x)
  have h3:(∫⁻x,ENNReal.ofReal (e x) ∂μ)≤∫⁻x,ENNReal.ofReal ((f N x)^2) ∂μ:=by
    have hL:=ofReal_integral_eq_lintegral_ofReal hE (Eventually.of_forall fun x=>totalGreedyEnergy_nonneg (fun k=>f k x) lam N)
    have hR:=ofReal_integral_eq_lintegral_ofReal hf2 (Eventually.of_forall fun x=>sq_nonneg (f N x))
    exact hL.symm.trans_le ((ENNReal.ofReal_le_ofReal heI).trans_eq hR)
  exact h1.trans_le (h2.trans h3)
end
end R324

end

/-! ## R324.ActualCrossZeroEnergy -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}

lemma heldValue_measurable (hm:∀k,Measurable (f k))(lam:ℝ)(k:ℕ):
    Measurable (fun x=>heldValue (fun i=>f i x) lam k):=by
  induction k with
  | zero=>exact hm 0
  | succ k ih=>
    simp_rw [heldValue]
    exact Measurable.ite (measurableSet_lt measurable_const ((hm (k+1)).sub ih).abs) (hm (k+1)) ih

lemma pendingValue_measurable (hm:∀k,Measurable (f k))(lam:ℝ)(k:ℕ):
    Measurable (fun x=>pendingValue (fun i=>f i x) lam k):=(hm k).sub (heldValue_measurable hm lam k)

/-- Exact expected greedy energy using only the two actual cross
orthogonalities. This isolates the independent-fiber route from a
conditional-expectation filtration interface. -/
theorem actual_cross_zero_greedy_energy (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M lam:ℝ}(hM:∀k x,|f k x|≤ M)(hlam:0<lam)(N:ℕ)
    (hCross:∀k,(∫x,pendingValue (fun i=>f i x) lam k*(f (k+1) x-f k x) ∂μ)=0)
    (hCrossF:∀k,(∫x,f k x*(f (k+1) x-f k x) ∂μ)=0):
    Integrable (fun x=>totalGreedyEnergy (fun i=>f i x) lam N) μ ∧
      (∫x,totalGreedyEnergy (fun i=>f i x) lam N ∂μ)≤∫x,(f N x)^2 ∂μ:=by
  let e:ℕ→X→ℝ:=fun k x=>totalGreedyEnergy (fun i=>f i x) lam k
  let b:ℕ→X→ℝ:=fun k x=>pendingValue (fun i=>f i x) lam k
  let d:ℕ→X→ℝ:=fun k x=>f (k+1) x-f k x
  have hd:∀k,Integrable (d k) μ:=fun k=>(hf _).sub (hf _)
  have hdb:∀k x,|d k x|≤2*M:=by
    intro k x
    exact (abs_sub _ _).trans (by linarith [hM (k+1) x,hM k x])
  have hb:∀k,Measurable (b k):=fun k=>pendingValue_measurable hm lam k
  have hbB:∀k x,|b k x|≤ lam:=fun k x=>heldValue_error _ hlam.le _
  have hbbI:∀k,Integrable (fun x=>b k x*d k x) μ:=by
    intro k
    simpa only [mul_comm] using ((hd k).bdd_mul_uniform (hb k).aestronglyMeasurable
      ⟨lam,fun x=>by simpa only [Real.norm_eq_abs] using hbB k x⟩)
  have hfI:∀k,Integrable (fun x=>f k x*d k x) μ:=by
    intro k
    simpa only [mul_comm] using ((hd k).bdd_mul_uniform (hm k).aestronglyMeasurable
      ⟨M,fun x=>by simpa only [Real.norm_eq_abs] using hM k x⟩)
  have hcross:∀k,(∫x,b k x*d k x ∂μ)=0:=hCross
  have hcrossF:∀k,(∫x,f k x*d k x ∂μ)=0:=hCrossF
  have hd2:∀k,Integrable (fun x=>(d k x)^2) μ:=fun k=>integrable_sq_of_bounded (hd k) (hdb k)
  have hf2:∀k,Integrable (fun x=>(f k x)^2) μ:=fun k=>integrable_sq_of_bounded (hf k) (hM k)
  have heI:∀k,Integrable (e k) μ:=by
    intro k
    induction k with
    | zero=>simpa [e,totalGreedyEnergy_zero] using (integrable_zero X ℝ μ)
    | succ k ih=>
      have he:(e (k+1))=fun x=>e k x+(d k x)^2+2*(b k x*d k x):=by
        funext x
        rw [show e (k+1) x=e k x+(d k x)^2+2*b k x*d k x from totalGreedyEnergy_step _ _ _]
        ring
      rw [he]
      exact (ih.add (hd2 k)).add ((hbbI k).const_mul 2)
  have hE:∀k,(∫x,e k x ∂μ)≤∫x,(f k x)^2 ∂μ:=by
    intro k
    induction k with
    | zero=>
      rw [show e 0=(fun _=>0) from funext fun x=>totalGreedyEnergy_zero _ _]
      simp only [integral_zero]
      exact integral_nonneg fun x=>sq_nonneg _
    | succ k ih=>
      have he:(e (k+1))=fun x=>e k x+(d k x)^2+2*(b k x*d k x):=by
        funext x
        rw [show e (k+1) x=e k x+(d k x)^2+2*b k x*d k x from totalGreedyEnergy_step _ _ _]
        ring
      rw [he]
      have hIntE:(∫x,e k x+(d k x)^2+2*(b k x*d k x) ∂μ)=
          (∫x,e k x ∂μ)+(∫x,(d k x)^2 ∂μ):=by
        have h1:=integral_add ((heI k).add (hd2 k)) ((hbbI k).const_mul 2)
        simp only [Pi.add_apply] at h1
        rw [h1,integral_add (heI k) (hd2 k),integral_const_mul,hcross k,mul_zero,add_zero]
      rw [hIntE]
      have hh:(fun x=>(f (k+1) x)^2)=fun x=>(f k x)^2+(d k x)^2+2*(f k x*d k x):=by
        funext x
        unfold d
        ring
      rw [hh]
      have hIntF:(∫x,(f k x)^2+(d k x)^2+2*(f k x*d k x) ∂μ)=
          (∫x,(f k x)^2 ∂μ)+(∫x,(d k x)^2 ∂μ):=by
        have h1:=integral_add ((hf2 k).add (hd2 k)) ((hfI k).const_mul 2)
        simp only [Pi.add_apply] at h1
        rw [h1,integral_add (hf2 k) (hd2 k),integral_const_mul,hcrossF k,mul_zero,add_zero]
      rw [hIntF]
      exact add_le_add_left ih _
  exact ⟨heI N,hE N⟩

theorem actual_cross_zero_finite_jump_L2 (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M lam:ℝ}(hM:∀k x,|f k x|≤ M)(hlam:0<lam)(N:ℕ)
    (hCross:∀k,(∫x,pendingValue (fun i=>f i x) lam k*(f (k+1) x-f k x) ∂μ)=0)
    (hCrossF:∀k,(∫x,f k x*(f (k+1) x-f k x) ∂μ)=0):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>f i.val x) (2*lam):ℝ≥0∞) ∂μ)
      ≤∫⁻x,ENNReal.ofReal ((f N x)^2) ∂μ:=by
  let e:X→ℝ:=fun x=>totalGreedyEnergy (fun i=>f i x) lam N
  obtain ⟨hE,heI⟩:=actual_cross_zero_greedy_energy hm hf hM hlam N hCross hCrossF
  have hf2:Integrable (fun x=>(f N x)^2) μ:=integrable_sq_of_bounded (hf N) (hM N)
  let J:X→ℕ:=fun x=>finiteJumpCount (fun i:Time N=>f i.val x) (2*lam)
  have hJM0:Measurable J:=finiteJumpCount_measurable (N:=N) (E:=ℝ)
    (fun x i=>f i.val x) (fun i=>hm i.val) (2*lam)
  have hJMe:Measurable (fun x=>(J x:ℝ≥0∞)):=(measurable_of_countable (fun i:ℕ=>(i:ℝ≥0∞))).comp hJM0
  have hJ:∀x,lam^2*(J x:ℝ)≤ e x:=fun x=>finiteJump_totalGreedyEnergy_bound (fun k=>f k x) hlam.le N
  have h1:ENNReal.ofReal (lam^2)*(∫⁻x,(J x:ℝ≥0∞) ∂μ)=∫⁻x,ENNReal.ofReal (lam^2)*(J x:ℝ≥0∞) ∂μ:=
    (lintegral_const_mul (μ:=μ) _ hJMe).symm
  have h2:(∫⁻x,ENNReal.ofReal (lam^2)*(J x:ℝ≥0∞) ∂μ)≤∫⁻x,ENNReal.ofReal (e x) ∂μ:=by
    apply lintegral_mono
    intro x
    change ENNReal.ofReal (lam^2)*((J x:ℕ):ℝ≥0∞)≤ ENNReal.ofReal (e x)
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hJ x)
  have h3:(∫⁻x,ENNReal.ofReal (e x) ∂μ)≤∫⁻x,ENNReal.ofReal ((f N x)^2) ∂μ:=by
    have hL:=ofReal_integral_eq_lintegral_ofReal hE (Eventually.of_forall fun x=>totalGreedyEnergy_nonneg (fun k=>f k x) lam N)
    have hR:=ofReal_integral_eq_lintegral_ofReal hf2 (Eventually.of_forall fun x=>sq_nonneg (f N x))
    exact hL.symm.trans_le ((ENNReal.ofReal_le_ofReal heI).trans_eq hR)
  exact h1.trans_le (h2.trans h3)
end
end R324

end

/-! ## R324.ActualGaussianPath -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2100000
variable {n:ℕ}

def prefixShift (z:Fin (n+1)→Plane)(k:ℕ):Plane:=∑i∈Finset.univ.filter (fun i:Fin (n+1)=>i.val < k),z i
lemma prefixShift_measurable (k:ℕ):Measurable (fun z:Fin (n+1)→Plane=>prefixShift z k):=
  (Finset.univ.filter (fun i:Fin (n+1)=>i.val < k)).measurable_sum (fun i _=>measurable_pi_apply i)
lemma prefixShift_update_before (z:Fin (n+1)→Plane)(i:Fin (n+1))(t:Plane){k:ℕ}(hk:k ≤ i.val):
    prefixShift (Function.update z i t) k=prefixShift z k:=by
  unfold prefixShift
  apply Finset.sum_congr rfl
  intro l hl
  apply Function.update_of_ne
  intro he
  subst l
  have hh: i.val < k:=(Finset.mem_filter.mp hl).2
  omega
lemma prefixShift_succ (z:Fin (n+1)→Plane)(i:Fin (n+1)):
    prefixShift z (i.val+1)=prefixShift z i.val+z i:=by
  unfold prefixShift
  have he:Finset.univ.filter (fun l:Fin (n+1)=>l.val < i.val+1)=insert i (Finset.univ.filter (fun l:Fin (n+1)=>l.val < i.val)):=by
    ext l
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · intro h
      by_cases hEq:l=i
      · exact Or.inl hEq
      · exact Or.inr (by have hNe:l.val≠i.val:=fun hh=>hEq (Fin.ext hh);omega)
    · rintro (rfl|h)
      · omega
      · omega
  rw [he,Finset.sum_insert (by simp),add_comm]
lemma prefixShift_update_succ (z:Fin (n+1)→Plane)(i:Fin (n+1))(t:Plane):
    prefixShift (Function.update z i t) (i.val+1)=prefixShift z i.val+t:=by
  rw [prefixShift_succ,prefixShift_update_before z i t le_rfl,Function.update_self]

def gaussianSteps (s:ℕ→ℝ≥0)(i:Fin (n+1)):Measure Plane:=planeGaussian (s i.val-s (i.val+1))
instance gaussianSteps_probability (s:ℕ→ℝ≥0)(i:Fin (n+1)):IsProbabilityMeasure (gaussianSteps s i):=
  planeGaussian_probability _
def gaussianNoise (n:ℕ)(s:ℕ→ℝ≥0):Measure (Fin (n+1)→Plane):=Measure.pi (gaussianSteps s)
instance gaussianNoise_probability (s:ℕ→ℝ≥0):IsProbabilityMeasure (gaussianNoise n s):=by unfold gaussianNoise;infer_instance
def gaussianPathMeasure (n:ℕ)(s:ℕ→ℝ≥0):Measure (Plane×(Fin (n+1)→Plane)):=volume.prod (gaussianNoise n s)

def heatPath (s:ℕ→ℝ≥0)(f:Plane→ℝ)(k:ℕ)(p:Plane×(Fin (n+1)→Plane)):ℝ:=
  heatReal (s (min k (n+1))) f (p.1-prefixShift p.2 (min k (n+1)))
lemma heatPath_measurable (s:ℕ→ℝ≥0){f:Plane→ℝ}(hmf:Measurable f)(k:ℕ):
    Measurable (heatPath (n:=n) s f k):=
  (heatReal_measurable _ hmf).comp (measurable_fst.sub ((prefixShift_measurable _).comp measurable_snd))
lemma heatPath_bound (s:ℕ→ℝ≥0){f:Plane→ℝ}(hmf:Measurable f){M:ℝ}(hM:∀x,|f x| ≤ M)(k:ℕ)(p:Plane×(Fin (n+1)→Plane)):
    |heatPath s f k p| ≤ M:=heatReal_bound _ hmf hM _
lemma heatPath_integrable (s:ℕ→ℝ≥0){f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M:ℝ}(hM:∀x,|f x| ≤ M)(k:ℕ):
    Integrable (heatPath (n:=n) s f k) (gaussianPathMeasure n s):=by
  let g:=heatReal (s (min k (n+1))) f
  have hg:Integrable g:=heatReal_integrable _ hmf hf
  unfold gaussianPathMeasure
  apply (integrable_prod_iff' (heatPath_measurable s hmf k).aestronglyMeasurable).2
  refine ⟨Eventually.of_forall fun z=>hg.comp_sub_right (prefixShift z (min k (n+1))),?_⟩
  have he:∀z:Fin (n+1)→Plane,(∫x:Plane,‖heatPath s f k (x,z)‖)=∫x:Plane,‖g x‖:=by
    intro z
    change (∫x:Plane,‖g (x-prefixShift z (min k (n+1)))‖)=_
    exact integral_sub_right_eq_self (μ:=volume) (fun x:Plane=>‖g x‖) _
  simp_rw [he]
  exact integrable_const _

lemma heatPath_update_before (s:ℕ→ℝ≥0)(f:Plane→ℝ)(x:Plane)(z:Fin (n+1)→Plane)(i:Fin (n+1))(t:Plane)
    {k:ℕ}(hk:k ≤ i.val):
    heatPath s f k (x,Function.update z i t)=heatPath s f k (x,z):=by
  unfold heatPath
  rw [prefixShift_update_before z i t (le_trans (min_le_left _ _) hk)]
lemma heatPath_update_succ (s:ℕ→ℝ≥0)(f:Plane→ℝ)(x:Plane)(z:Fin (n+1)→Plane)(i:Fin (n+1))(t:Plane):
    heatPath s f (i.val+1) (x,Function.update z i t)=
      heatReal (s (i.val+1)) f ((x-prefixShift z i.val)-t):=by
  unfold heatPath
  rw [min_eq_left (by omega),prefixShift_update_succ,sub_sub]
lemma heatPath_at_step (s:ℕ→ℝ≥0)(f:Plane→ℝ)(x:Plane)(z:Fin (n+1)→Plane)(i:Fin (n+1)):
    heatPath s f i.val (x,z)=heatReal (s i.val) f (x-prefixShift z i.val):=by
  unfold heatPath
  rw [min_eq_left i.isLt.le]

/-- Actual conditionally zero transition of the reversed Gaussian
sampling chain, no abstract martingale axiom. -/
theorem heatPath_update_integral (s:ℕ→ℝ≥0)(hs:Antitone s){f:Plane→ℝ}(hmf:Measurable f)
    {M:ℝ}(hM:∀x,|f x| ≤ M)(x:Plane)(z:Fin (n+1)→Plane)(i:Fin (n+1)):
    (∫t,heatPath s f (i.val+1) (x,Function.update z i t) ∂gaussianSteps s i)=heatPath s f i.val (x,z):=by
  simp_rw [heatPath_update_succ]
  rw [heatPath_at_step]
  change heatReal (s i.val-s (i.val+1)) (heatReal (s (i.val+1)) f) (x-prefixShift z i.val)=_
  rw [actual_heatReal_semigroup _ _ hmf hM,tsub_add_cancel_of_le (hs (Nat.le_succ _))]
end
end R324

end

/-! ## R324.ActualGaussianPathJump -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {n:ℕ}

lemma heldValue_prefix_congr {a b:ℕ→ℝ}(lam:ℝ)(k:ℕ)(h:∀j,j≤ k→a j=b j):
    heldValue a lam k=heldValue b lam k:=by
  induction k with
  | zero=>exact h 0 le_rfl
  | succ k ih=>
    rw [heldValue,heldValue,h (k+1) le_rfl,ih (fun j hj=>h j (hj.trans (Nat.le_succ _)))]
lemma pendingValue_prefix_congr {a b:ℕ→ℝ}(lam:ℝ)(k:ℕ)(h:∀j,j≤ k→a j=b j):
    pendingValue a lam k=pendingValue b lam k:=by
  unfold pendingValue
  rw [h k le_rfl,heldValue_prefix_congr lam k h]

/-- A genuine finite Gaussian path has zero integrated cross term for
every bounded measurable predictable prefix functional. -/
theorem actual_heatPath_cross_zero (s:ℕ→ℝ≥0)(hs:Antitone s){f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f)
    {M:ℝ}(hM:∀x,|f x|≤ M)(k:ℕ)(B:Plane×(Fin (n+1)→Plane)→ℝ)
    (hmB:Measurable B){C:ℝ}(hB:∀p,|B p|≤ C)
    (hPrev:∀i:Fin (n+1),i.val=k→∀x z t,B (x,Function.update z i t)=B (x,z)):
    (∫p,B p*(heatPath s f (k+1) p-heatPath s f k p) ∂gaussianPathMeasure n s)=0:=by
  by_cases hk:k < n+1
  · let i:Fin (n+1):=⟨k,hk⟩
    let D:=fun p:Plane×(Fin (n+1)→Plane)=>heatPath s f (k+1) p-heatPath s f k p
    have hMD:Measurable D:=(heatPath_measurable s hmf _).sub (heatPath_measurable s hmf _)
    have hID:Integrable D (gaussianPathMeasure n s):=(heatPath_integrable s hmf hf hM _).sub (heatPath_integrable s hmf hf hM _)
    have hI:Integrable (fun p=>B p*D p) (gaussianPathMeasure n s):=
      by simpa only [mul_comm] using hID.bdd_mul_uniform hmB.aestronglyMeasurable ⟨C,fun p=>by simpa [Real.norm_eq_abs] using hB p⟩
    change (∫p,B p*D p ∂gaussianPathMeasure n s)=0
    unfold gaussianPathMeasure at *
    rw [integral_prod _ hI]
    have hF:∀x:Plane,(∫z,B (x,z)*D (x,z) ∂gaussianNoise n s)=0:=by
      intro x
      let P:(Fin (n+1)→Plane)→ℝ:=fun z=>B (x,z)*D (x,z)
      have hmP:Measurable P:=(hmB.mul hMD).comp (measurable_const.prodMk measurable_id)
      have hPI:Integrable P (gaussianNoise n s):=by
        apply (integrable_const (C*(2*M))).mono' hmP.aestronglyMeasurable
        apply Eventually.of_forall
        intro z
        have hD:|D (x,z)|≤2*M:=(abs_sub _ _).trans (by linarith [heatPath_bound s hmf hM (k+1) (x,z),heatPath_bound s hmf hM k (x,z)])
        unfold P
        rw [Real.norm_eq_abs,abs_mul]
        have hC:0≤ C:=(abs_nonneg (B (x,z))).trans (hB (x,z))
        exact mul_le_mul (hB (x,z)) hD (abs_nonneg (D (x,z))) hC
      apply actual_pi_fiber_integral_zero (gaussianSteps (n:=n) s) i (0:Plane) P hPI
      intro z
      have hP:∀t:Plane,P (Function.update z i t)=B (x,z)*(heatPath s f (i.val+1) (x,Function.update z i t)-heatPath s f i.val (x,z)):=by
        intro t
        unfold P D
        rw [hPrev i rfl,heatPath_update_before s f x z i t (by rfl:k ≤ i.val)]
      simp_rw [hP]
      rw [integral_const_mul]
      have hIi:Integrable (fun t=>heatPath s f (i.val+1) (x,Function.update z i t)) (gaussianSteps s i):=by
        apply (integrable_const M).mono'
        · exact ((heatPath_measurable s hmf _).comp (measurable_const.prodMk (measurable_update (a:=i) z))).aestronglyMeasurable
        · exact Eventually.of_forall fun t=>by simpa [Real.norm_eq_abs] using heatPath_bound s hmf hM _ (x,Function.update z i t)
      rw [integral_sub hIi (integrable_const _),heatPath_update_integral s hs hmf hM]
      simp
    simp_rw [hF]
    exact integral_zero _ _
  · have he:∀p:Plane×(Fin (n+1)→Plane),heatPath s f (k+1) p=heatPath s f k p:=by
      intro p
      unfold heatPath
      rw [min_eq_right (by omega:n+1 ≤ k+1),min_eq_right (by omega:n+1 ≤ k)]
    simp_rw [he,sub_self,mul_zero]
    exact integral_zero _ _

/-- The actual finite reversed Gaussian chain has genuine L² jump
control, paid by its final heat sample. -/
theorem actual_heatPath_jump_L2 (s:ℕ→ℝ≥0)(hs:Antitone s){f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f)
    {M lam:ℝ}(hM:∀x,|f x|≤ M)(hlam:0<lam):
    ENNReal.ofReal (lam^2)*(∫⁻p,(finiteJumpCount (fun i:Time (n+1)=>heatPath s f i.val p) (2*lam):ℝ≥0∞)
      ∂gaussianPathMeasure n s)≤
      ∫⁻p,ENNReal.ofReal ((heatPath s f (n+1) p)^2) ∂gaussianPathMeasure n s:=by
  apply actual_cross_zero_finite_jump_L2 (fun k=>heatPath_measurable s hmf k) (fun k=>heatPath_integrable s hmf hf hM k)
    (heatPath_bound s hmf hM) hlam (n+1)
  · intro k
    let B:=fun p:Plane×(Fin (n+1)→Plane)=>pendingValue (fun j=>heatPath s f j p) lam k
    apply actual_heatPath_cross_zero s hs hmf hf hM k B
      (pendingValue_measurable (fun j=>heatPath_measurable s hmf j) lam k)
      (fun p=>heldValue_error _ hlam.le k)
    intro i hi x z t
    apply pendingValue_prefix_congr
    intro j hj
    exact heatPath_update_before s f x z i t (hj.trans_eq hi.symm)
  · intro k
    apply actual_heatPath_cross_zero s hs hmf hf hM k (heatPath s f k) (heatPath_measurable s hmf k) (heatPath_bound s hmf hM k)
    intro i hi x z t
    exact heatPath_update_before s f x z i t hi.symm.le
end
end R324

end

/-! ## R324.ActualPredictableMaxL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000

def runningAbsMax (a:ℕ→ℝ):ℕ→ℝ
  | 0=>|a 0|
  | k+1=>max (runningAbsMax a k) |a (k+1)|
def runningAbsIncrement (a:ℕ→ℝ):ℕ→ℝ
  | 0=>|a 0|
  | k+1=>runningAbsMax a (k+1)-runningAbsMax a k
def maxPayCoeff (a:ℕ→ℝ)(k:ℕ):ℝ:=runningAbsIncrement a k*(if 0≤ a k then 1 else -1)

lemma runningAbsMax_nonneg (a:ℕ→ℝ)(k:ℕ):0≤ runningAbsMax a k:=by
  induction k with
  | zero=>exact abs_nonneg _
  | succ k ih=>exact ih.trans (le_max_left _ _)
lemma runningAbsMax_le (a:ℕ→ℝ){M:ℝ}(hM:∀k,|a k|≤ M)(k:ℕ):runningAbsMax a k≤ M:=by
  induction k with
  | zero=>exact hM _
  | succ k ih=>exact max_le ih (hM _)
lemma runningAbsMax_ge (a:ℕ→ℝ){j k:ℕ}(hjk:j≤ k):|a j|≤ runningAbsMax a k:=by
  induction k with
  | zero=>
    have h:j=0:=by omega
    subst j
    exact le_rfl
  | succ k ih=>
    by_cases h:j=k+1
    · subst j;exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)
lemma runningAbsIncrement_nonneg (a:ℕ→ℝ)(k:ℕ):0≤ runningAbsIncrement a k:=by
  cases k with
  | zero=>exact abs_nonneg _
  | succ k=>exact sub_nonneg.mpr (le_max_left _ _)
lemma runningAbsIncrement_le (a:ℕ→ℝ)(k:ℕ):runningAbsIncrement a k≤ runningAbsMax a k:=by
  cases k with
  | zero=>exact le_rfl
  | succ k=>exact sub_le_self _ (runningAbsMax_nonneg _ _)
lemma maxPayCoeff_abs (a:ℕ→ℝ)(k:ℕ):|maxPayCoeff a k|=runningAbsIncrement a k:=by
  unfold maxPayCoeff
  rw [abs_mul,abs_of_nonneg (runningAbsIncrement_nonneg _ _)]
  split_ifs <;> simp
lemma maxPayCoeff_mul (a:ℕ→ℝ)(k:ℕ):maxPayCoeff a k*a k=runningAbsIncrement a k*|a k|:=by
  unfold maxPayCoeff
  split_ifs with h
  · rw [abs_of_nonneg h,mul_one]
  · rw [abs_of_neg (lt_of_not_ge h)];ring
lemma runningAbsIncrement_sum (a:ℕ→ℝ)(k:ℕ):∑j∈Finset.range (k+1),runningAbsIncrement a j=runningAbsMax a k:=by
  induction k with
  | zero=>simp [runningAbsIncrement,runningAbsMax]
  | succ k ih=>
    rw [Finset.sum_range_succ,ih,runningAbsIncrement]
    ring
lemma runningAbsMax_sq_payment (a:ℕ→ℝ)(k:ℕ):
    (runningAbsMax a k)^2≤2*∑j∈Finset.range (k+1),runningAbsIncrement a j*|a j|:=by
  induction k with
  | zero=>simp [runningAbsMax,runningAbsIncrement];nlinarith only [sq_nonneg (a 0)]
  | succ k ih=>
    rw [Finset.sum_range_succ,mul_add,show runningAbsMax a (k+1)=max (runningAbsMax a k) |a (k+1)| by rfl]
    by_cases h:|a (k+1)|≤ runningAbsMax a k
    · rw [max_eq_left h,runningAbsIncrement,runningAbsMax,max_eq_left h,sub_self,zero_mul,mul_zero,add_zero]
      exact ih
    · rw [max_eq_right (le_of_not_ge h),runningAbsIncrement,runningAbsMax,max_eq_right (le_of_not_ge h)]
      nlinarith only [ih,sq_nonneg (|a (k+1)|-runningAbsMax a k)]

lemma runningAbsMax_prefix_congr {a b:ℕ→ℝ}(k:ℕ)(h:∀j≤ k,a j=b j):
    runningAbsMax a k=runningAbsMax b k:=by
  induction k with
  | zero=>simp [runningAbsMax,h 0 le_rfl]
  | succ k ih=>rw [runningAbsMax,runningAbsMax,h (k+1) le_rfl,ih fun j hj=>h j (hj.trans (Nat.le_succ _))]
lemma maxPayCoeff_prefix_congr {a b:ℕ→ℝ}(k:ℕ)(h:∀j≤ k,a j=b j):
    maxPayCoeff a k=maxPayCoeff b k:=by
  unfold maxPayCoeff
  rw [h k le_rfl]
  cases k with
  | zero=>simp [runningAbsIncrement,h 0 le_rfl]
  | succ k=>rw [runningAbsIncrement,runningAbsIncrement,runningAbsMax_prefix_congr (k+1) h,
    runningAbsMax_prefix_congr k (fun j hj=>h j (hj.trans (Nat.le_succ _)))]

variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}
lemma runningAbsMax_measurable (hm:∀k,Measurable (f k))(k:ℕ):
    Measurable (fun x=>runningAbsMax (fun j=>f j x) k):=by
  induction k with
  | zero=>exact (hm 0).abs
  | succ k ih=>exact ih.max (hm (k+1)).abs
lemma runningAbsIncrement_measurable (hm:∀k,Measurable (f k))(k:ℕ):
    Measurable (fun x=>runningAbsIncrement (fun j=>f j x) k):=by
  cases k with
  | zero=>exact (hm 0).abs
  | succ k=>exact (runningAbsMax_measurable hm (k+1)).sub (runningAbsMax_measurable hm k)
lemma maxPayCoeff_measurable (hm:∀k,Measurable (f k))(k:ℕ):
    Measurable (fun x=>maxPayCoeff (fun j=>f j x) k):=
  (runningAbsIncrement_measurable hm k).mul (Measurable.ite (measurableSet_le measurable_const (hm k)) measurable_const measurable_const)
lemma runningAbsMax_integrable (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)(k:ℕ):
    Integrable (fun x=>runningAbsMax (fun j=>f j x) k) μ:=by
  induction k with
  | zero=>exact (hf 0).abs
  | succ k ih=>
    apply ((ih).add (hf (k+1)).abs).mono'
    · exact (runningAbsMax_measurable hm (k+1)).aestronglyMeasurable
    · apply Eventually.of_forall
      intro x
      change ‖max (runningAbsMax (fun j=>f j x) k) |f (k+1) x|‖≤_
      rw [Real.norm_of_nonneg ((runningAbsMax_nonneg _ _).trans (le_max_left _ _))]
      exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (runningAbsMax_nonneg _ _))

/-- Doob L² maximal inequality from literal predictable signed payments.
Only cross-orthogonality of each bounded prefix coefficient against
later increments is required; valid on a possibly infinite measure
space and with actual signed real process. -/
theorem actual_predictable_max_L2 (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M:ℝ}(hM:∀k x,|f k x|≤ M)(N:ℕ)
    (hCross:∀k j,k≤ j→(∫x,maxPayCoeff (fun i=>f i x) k*(f (j+1) x-f j x) ∂μ)=0):
    (∫⁻x,ENNReal.ofReal ((runningAbsMax (fun i=>f i x) N)^2) ∂μ)≤
      4*(∫⁻x,ENNReal.ofReal ((f N x)^2) ∂μ):=by
  let a:=fun x k=>f k x
  let G:=fun x=>runningAbsMax (a x) N
  let D:=fun k x=>runningAbsIncrement (a x) k
  let B:=fun k x=>maxPayCoeff (a x) k
  have hGI:Integrable G μ:=runningAbsMax_integrable hm hf N
  have hM':∀x,|G x|≤ M:=fun x=>by unfold G;rw [abs_of_nonneg (runningAbsMax_nonneg _ _)];exact runningAbsMax_le _ (fun k=>hM k x) _
  have hG2:Integrable (fun x=>(G x)^2) μ:=integrable_sq_of_bounded hGI hM'
  have hF2:Integrable (fun x=>(f N x)^2) μ:=integrable_sq_of_bounded (hf N) (hM N)
  have hB:∀k x,|B k x|≤ M:=fun k x=>by rw [show |B k x|=D k x from maxPayCoeff_abs _ _];exact (runningAbsIncrement_le _ _).trans (runningAbsMax_le _ (fun j=>hM j x) _)
  have hBI:∀k j,Integrable (fun x=>B k x*f j x) μ:=fun k j=>by
    simpa only [mul_comm] using (hf j).bdd_mul_uniform (maxPayCoeff_measurable hm k).aestronglyMeasurable
      ⟨M,fun x=>by simpa only [Real.norm_eq_abs] using hB k x⟩
  have hPay:∀k j,k≤ j→(∫x,B k x*f k x ∂μ)=∫x,B k x*f j x ∂μ:=by
    intro k j hj
    obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le hj
    induction l with
    | zero=>simp
    | succ l ih=>
      rw [show k+(l+1)=k+l+1 by omega,ih (by omega)]
      have h:=hCross k (k+l) (by omega)
      simp_rw [mul_sub] at h
      rw [integral_sub (hBI _ _) (hBI _ _),sub_eq_zero] at h
      exact h.symm
  have hD:∀k,Integrable (fun x=>D k x*|f k x|) μ:=fun k=>(hBI k k).congr
    (Eventually.of_forall fun x=>maxPayCoeff_mul _ _)
  have hGprod:Integrable (fun x=>G x*|f N x|) μ:=by
    simpa only [mul_comm] using (hf N).abs.bdd_mul_uniform (runningAbsMax_measurable hm N).aestronglyMeasurable
      ⟨M,fun x=>by simpa only [Real.norm_eq_abs] using hM' x⟩
  have h1:(∫x,G x^2 ∂μ)≤2*∑k∈Finset.range (N+1),∫x,D k x*|f k x| ∂μ:=by
    rw [←integral_finsetSum _ (fun k _=>hD k),←integral_const_mul]
    exact integral_mono hG2 ((integrable_finsetSum _ (fun k _=>hD k)).const_mul 2)
      (fun x=>runningAbsMax_sq_payment (a x) N)
  have h2:∑k∈Finset.range (N+1),(∫x,D k x*|f k x| ∂μ)≤∫x,G x*|f N x| ∂μ:=by
    have hEq:∀k,(∫x,D k x*|f k x| ∂μ)=∫x,B k x*f k x ∂μ:=fun k=>integral_congr_ae (Eventually.of_forall fun x=>(maxPayCoeff_mul _ _).symm)
    simp_rw [hEq]
    have hEqPay:∀k∈Finset.range (N+1),(∫x,B k x*f k x ∂μ)=∫x,B k x*f N x ∂μ:=fun k hk=>hPay k N (by have h:=Finset.mem_range.mp hk;omega)
    rw [Finset.sum_congr rfl hEqPay,←integral_finsetSum _ (fun k _=>hBI k N)]
    apply integral_mono (integrable_finsetSum _ (fun k _=>hBI k N)) hGprod
    intro x
    calc
      _≤∑k∈Finset.range (N+1),|B k x| * |f N x|:=Finset.sum_le_sum (fun k _=>by rw [←abs_mul];exact le_abs_self _)
      _=(∑k∈Finset.range (N+1),D k x) * |f N x|:=by unfold B D;simp_rw [maxPayCoeff_abs];rw [Finset.sum_mul]
      _=_:=by rw [show (∑k∈Finset.range (N+1),D k x)=G x from runningAbsIncrement_sum _ _]
  have h3:(∫x,2*(G x*|f N x|) ∂μ)≤∫x,(1/2:ℝ)*G x^2+2*(f N x)^2 ∂μ:=by
    apply integral_mono (hGprod.const_mul 2) ((hG2.const_mul (1/2)).add (hF2.const_mul 2))
    intro x
    change 2*(G x * |f N x|)≤(1/2:ℝ)*G x^2+2*(f N x)^2
    nlinarith only [sq_nonneg (G x-2*|f N x|),sq_abs (f N x)]
  rw [integral_const_mul,integral_add (hG2.const_mul _) (hF2.const_mul _),integral_const_mul,integral_const_mul] at h3
  have h4:(∫x,G x^2 ∂μ)≤4*∫x,(f N x)^2 ∂μ:=by nlinarith only [h1,h2,h3]
  rw [←ofReal_integral_eq_lintegral_ofReal hG2 (Eventually.of_forall fun _=>sq_nonneg _),
    ←ofReal_integral_eq_lintegral_ofReal hF2 (Eventually.of_forall fun _=>sq_nonneg _),
    ←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
  exact ENNReal.ofReal_le_ofReal h4
end
end R324

end

/-! ## R324.ActualGaussianSuffixLaw -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {n:ℕ}

def suffixShift (z:Fin (n+1)→Plane)(k:ℕ):Plane:=∑i:Fin (n+1),if k ≤ i.val then z i else 0
lemma suffixShift_measurable (k:ℕ):Measurable (fun z:Fin (n+1)→Plane=>suffixShift z k):=
  Finset.univ.measurable_sum (fun i _=>by by_cases hi:k ≤ i.val <;> simp [hi,measurable_pi_apply,measurable_const])
lemma prefix_add_suffix (z:Fin (n+1)→Plane)(k:ℕ):prefixShift z k+suffixShift z k=∑i:Fin (n+1),z i:=by
  unfold prefixShift suffixShift
  rw [←Finset.sum_filter]
  have he:Finset.univ.filter (fun i:Fin (n+1)=>k ≤ i.val)=Finset.univ.filter (fun i:Fin (n+1)=>¬i.val < k):=by
    ext i
    simp
  rw [he,Finset.sum_filter_add_sum_filter_not]
lemma prefixShift_full (z:Fin (n+1)→Plane):prefixShift z (n+1)=∑i:Fin (n+1),z i:=by
  unfold prefixShift
  rw [Finset.filter_eq_self.mpr (fun i _=>i.isLt)]
lemma suffixShift_full (z:Fin (n+1)→Plane):suffixShift z (n+1)=0:=by
  unfold suffixShift
  apply Finset.sum_eq_zero
  intro i hi
  rw [if_neg (not_le_of_gt i.isLt)]

lemma actual_suffix_variance (s:ℕ→ℝ≥0)(hs:Antitone s){k:ℕ}(hk:k ≤ n+1):
    (∑i:Fin (n+1),if k ≤ i.val then s i.val-s (i.val+1) else 0)=s k-s (n+1):=by
  apply NNReal.coe_injective
  simp only [NNReal.coe_sum,NNReal.coe_sub (hs (Nat.le_succ _)),NNReal.coe_sub (hs hk)]
  have he:∀i:Fin (n+1),((if k ≤ i.val then s i.val-s (i.val+1) else 0:ℝ≥0):ℝ)=
      if k ≤ i.val then (s i.val:ℝ)-(s (i.val+1):ℝ) else 0:=by
    intro i
    split_ifs <;> simp [NNReal.coe_sub (hs (Nat.le_succ _))]
  simp_rw [he]
  have hR:=Fin.sum_univ_eq_sum_range (n:=n+1) (fun i:ℕ=>if k ≤ i then (s i:ℝ)-(s (i+1):ℝ) else 0)
  rw [hR]
  have hSplit:(∑i∈Finset.range (n+1),if k ≤ i then (s i:ℝ)-(s (i+1):ℝ) else 0)=
      (∑i∈Finset.Ico k (n+1),((s i:ℝ)-(s (i+1):ℝ))):=by
    rw [←Finset.sum_filter]
    have hh:(Finset.range (n+1)).filter (fun i=>k ≤ i)=Finset.Ico k (n+1):=by ext i;simp [and_comm]
    rw [hh]
  rw [hSplit]
  have hNeg:∀i:ℕ,(s i:ℝ)-(s (i+1):ℝ)=-((s (i+1):ℝ)-(s i:ℝ)):=fun i=>by ring
  have he2:(∑i∈Finset.Ico k (n+1),((s i:ℝ)-(s (i+1):ℝ)))=-(∑i∈Finset.Ico k (n+1),((s (i+1):ℝ)-(s i:ℝ))):=by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he2]
  rw [Finset.sum_Ico_eq_sub _ hk,Finset.sum_range_sub (fun i:ℕ=>(s i:ℝ)) (n+1),Finset.sum_range_sub (fun i:ℕ=>(s i:ℝ)) k]
  ring

/-- Actual suffix of a finite independent Gaussian path has exactly
the correct remaining variance, by product characteristic functions. -/
theorem actual_gaussian_suffix_law (s:ℕ→ℝ≥0)(hs:Antitone s){k:ℕ}(hk:k ≤ n+1):
    Measure.map (fun z:Fin (n+1)→Plane=>suffixShift z k) (gaussianNoise n s)=planeGaussian (s k-s (n+1)):=by
  haveI:IsProbabilityMeasure (Measure.map (fun z:Fin (n+1)→Plane=>suffixShift z k) (gaussianNoise n s)):=
    (Measure.isProbabilityMeasure_map_iff (suffixShift_measurable k).aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFun
  funext ξ
  rw [charFun_apply,integral_map (suffixShift_measurable k).aemeasurable (by fun_prop),planeGaussian_charFun]
  have hE:∀z:Fin (n+1)→Plane,cexp (↑⟪suffixShift z k,ξ⟫*I)=
      ∏i:Fin (n+1),if k ≤ i.val then cexp (↑⟪z i,ξ⟫*I) else 1:=by
    intro z
    unfold suffixShift
    rw [sum_inner]
    push_cast
    rw [Finset.sum_mul,Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i hi
    split_ifs <;> simp
  simp_rw [hE]
  unfold gaussianNoise
  let g:Fin (n+1)→Plane→ℂ:=fun i x=>if k ≤ i.val then cexp (↑⟪x,ξ⟫*I) else 1
  change (∫x:Fin (n+1)→Plane,∏i,g i (x i) ∂Measure.pi (gaussianSteps s))=_
  rw [integral_fintype_prod_eq_prod g]
  unfold g
  have hE2:∀i:Fin (n+1),(∫x:Plane,(if k ≤ i.val then cexp (↑⟪x,ξ⟫*I) else 1) ∂gaussianSteps s i)=
      cexp ((-(if k ≤ i.val then s i.val-s (i.val+1) else 0:ℝ≥0):ℝ)*‖ξ‖^2/2):=by
    intro i
    by_cases hi:k ≤ i.val
    · simp_rw [if_pos hi]
      exact (planeGaussian_charFun (s i.val-s (i.val+1)) ξ).trans (by rw [Complex.ofReal_exp];push_cast;ring)
    · simp [hi]
  simp_rw [hE2,←Complex.exp_sum]
  rw [Complex.ofReal_exp]
  congr 1
  have hA:=actual_suffix_variance (n:=n) s hs hk
  have hSum:∑i:Fin (n+1),(((if k ≤ i.val then s i.val-s (i.val+1) else 0:ℝ≥0):ℝ):ℂ)=
      ((s k-s (n+1):ℝ≥0):ℂ):=by
    exact_mod_cast hA
  push_cast
  rw [←Finset.sum_div,←Finset.sum_mul,Finset.sum_neg_distrib,hSum]
end
end R324

end

/-! ## R324.FiniteAveragePower -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]
variable {Y:Type*}[MeasurableSpace Y]

lemma finiteVariation_of_norm (a:Time N→E){r:ℝ}(hr:0<r):
    (finiteVariation a r)^r=finiteVariationPower a r:=by
  unfold finiteVariation
  rw [←ENNReal.rpow_mul,one_div_mul_cancel hr.ne',ENNReal.rpow_one]

lemma finiteVariation_ge_vector_norm (a:Time N→E){r:ℝ}(hr:0<r)
    (S:Finset (Interval N))(hS:DisjointFamily S):
    ENNReal.ofReal ((∑p∈S,‖a p.2-a p.1‖^r)^(1/r))≤ finiteVariation a r:=by
  unfold finiteVariation
  rw [←ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun p hp=>Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun p hp=>Real.rpow_nonneg (norm_nonneg _) _)]
  exact ENNReal.rpow_le_rpow (finiteVariationPower_ge (a:=a) (r:=r) hS) (by positivity)

/-- Exact Minkowski variation estimate for Bochner averages of finite
paths, obtained from the real ℓ^r norm on each actual disjoint family. -/
theorem finiteVariation_average_le (μ:Measure Y)(a:Y→Time N→E)
    (ha:∀i,Measurable (fun y=>a y i))(hi:∀i,Integrable (fun y=>a y i) μ)
    {r:ℝ}(hr:1≤ r):
    finiteVariation (fun i=>∫y,a y i ∂μ) r ≤∫⁻y,finiteVariation (a y) r ∂μ:=by
  have hr0:0<r:=zero_lt_one.trans_le hr
  let R:ℝ≥0∞:=ENNReal.ofReal r
  have hR:R.toReal=r:=ENNReal.toReal_ofReal hr0.le
  haveI : Fact (1≤ R):=⟨by exact_mod_cast ENNReal.ofReal_le_ofReal hr⟩
  unfold finiteVariation finiteVariationPower
  have hC:((allFamilies N).filter DisjointFamily).Nonempty:=
    ⟨∅,Finset.mem_filter.mpr ⟨mem_allFamilies _,disjointFamily_empty N⟩⟩
  obtain ⟨S,hS,hEq⟩:=Finset.exists_mem_eq_sup' hC (fun S=>
    ∑p∈S,ENNReal.ofReal (‖(∫y,a y p.2 ∂μ)-(∫y,a y p.1 ∂μ)‖^r))
  rw [←Finset.sup'_eq_sup hC,hEq]
  have hd:DisjointFamily S:=(Finset.mem_filter.mp hS).2
  let L:Type _:=PiLp R (fun _ : ↥S=>E)
  let eqv:L≃L[ℝ](↥S→E):=PiLp.continuousLinearEquiv R ℝ (fun _ : ↥S=>E)
  haveI : CompleteSpace L:=(completeSpace_congr (e:=eqv.toEquiv) eqv.isUniformEmbedding).mpr inferInstance
  let f:Y→L:=fun y=>(WithLp.equiv R (↥S→E)).symm (fun p=>a y p.val.2-a y p.val.1)
  let g:L:=(WithLp.equiv R (↥S→E)).symm (fun p=>(∫y,a y p.val.2 ∂μ)-(∫y,a y p.val.1 ∂μ))
  have hf:Integrable f μ:=by
    have hpi:Integrable (fun y (p:↥S)=>a y p.val.2-a y p.val.1) μ:=by
      have he:(fun y (p:↥S)=>a y p.val.2-a y p.val.1)=
          fun y=>∑p:↥S,Pi.single p (a y p.val.2-a y p.val.1):=by
        funext y p
        simp [Finset.sum_apply,Pi.single_apply]
      rw [he]
      apply integrable_finsetSum
      intro p hp
      exact ((ContinuousLinearMap.single ℝ (fun _:↥S=>E) p).integrable_comp ((hi p.val.2).sub (hi p.val.1)))
    exact eqv.symm.toContinuousLinearMap.integrable_comp hpi
  have hG:g=∫y,f y ∂μ:=by
    apply (WithLp.equiv R (↥S→E)).injective
    funext p
    have hproj:= (PiLp.proj (𝕜:=ℝ) R (fun _ : ↥S=>E) p).integral_comp_comm hf
    change (∫y,a y p.val.2-a y p.val.1 ∂μ)=((WithLp.equiv R (↥S→E)) (∫y,f y ∂μ)) p at hproj
    exact (integral_sub (hi p.val.2) (hi p.val.1)).symm.trans hproj
  have hNorm:(∑p∈S,ENNReal.ofReal (‖(∫y,a y p.2 ∂μ)-(∫y,a y p.1 ∂μ)‖^r))^(1/r)=ENNReal.ofReal ‖g‖:=by
    rw [PiLp.norm_eq_sum (by rw [hR];exact hr0),hR,←ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun p hp=>Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun p hp=>Real.rpow_nonneg (norm_nonneg _) _)]
    congr 1
    change _ = ∑i:↥S,ENNReal.ofReal (‖(∫y,a y i.val.2 ∂μ)-(∫y,a y i.val.1 ∂μ)‖^r)
    rw [←Finset.sum_attach S]
    rfl
  rw [hNorm,hG,ofReal_norm]
  exact (enorm_integral_le_lintegral_enorm (μ:=μ) f).trans (lintegral_mono fun y=>by
    rw [←ofReal_norm]
    rw [PiLp.norm_eq_sum (by rw [hR];exact hr0),hR]
    have he:(∑i:↥S,‖f y i‖^r)=(∑p∈S,‖a y p.2-a y p.1‖^r):=by
      change (∑i:↥S,‖a y i.val.2-a y i.val.1‖^r)=_
      rw [←Finset.sum_attach S]
      rfl
    rw [he]
    exact finiteVariation_ge_vector_norm (a y) hr0 S hd)
end
end R324

end
/-! ## R324.FiniteAverageMoment -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]
variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]

lemma lintegral_prob_power_le (ν:Measure Y)[IsProbabilityMeasure ν]
    (f:Y→ℝ≥0∞)(hf:Measurable f){m:ℝ}(hm:1 ≤ m):
    (∫⁻y,f y ∂ν)^m ≤∫⁻y,f y^m ∂ν:=by
  rcases eq_or_lt_of_le hm with h|h
  · simp [←h]
  have h0:0 < m:=zero_lt_one.trans h
  have hpq:=Real.HolderConjugate.conjExponent h
  have hh:=ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hf.aemeasurable
    (g:=fun _=>1) measurable_const.aemeasurable
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,measure_univ,ENNReal.one_rpow] at hh
  have hR:=ENNReal.rpow_le_rpow hh h0.le
  rwa [←ENNReal.rpow_mul,one_div_mul_cancel h0.ne',ENNReal.rpow_one] at hR

/-- Probability averaging of actual r-variation powers in L^s, when
r*s≥1. Valid even for s<1 because Minkowski is first in ℓ^r, then
Hölder in the probability variable at exponent r*s. -/
theorem finiteVariation_average_moment (μ:Measure X)(ν:Measure Y)[SigmaFinite μ][IsProbabilityMeasure ν]
    (a:Y×X→Time N→E)(ha:∀i,Measurable (fun z=>a z i))
    (hi:∀x i,Integrable (fun y=>a (y,x) i) ν)
    {r s:ℝ}(hr:1≤ r)(hs:0<s)(hrs:1≤ r*s)
    (B:ℝ≥0∞)(hB:∀ᵐy ∂ν,∫⁻x,(finiteVariationPower (a (y,x)) r)^s ∂μ ≤ B):
    (∫⁻x,(finiteVariationPower (fun i=>∫y,a (y,x) i ∂ν) r)^s ∂μ)≤ B:=by
  have hr0:0<r:=zero_lt_one.trans_le hr
  have hme:Measurable (fun z:Y×X=>finiteVariation (a z) r):=finiteVariation_measurable a ha r
  have hme2:Measurable (fun z:Y×X=>(finiteVariationPower (a z) r)^s):=
    (finiteVariationPower_measurable a ha r).pow_const s
  have hp:∀x,(finiteVariationPower (fun i=>∫y,a (y,x) i ∂ν) r)^s
      ≤∫⁻y,(finiteVariationPower (a (y,x)) r)^s ∂ν:=by
    intro x
    have H:=finiteVariation_average_le (μ:=ν) (fun y=>a (y,x)) 
      (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) (hi x) hr
    have hR:=ENNReal.rpow_le_rpow H (mul_pos hr0 hs).le
    rw [ENNReal.rpow_mul,finiteVariation_of_norm _ hr0] at hR
    refine hR.trans ?_
    have hv:=lintegral_prob_power_le ν (fun y=>finiteVariation (a (y,x)) r)
      (hme.comp (measurable_id.prodMk measurable_const)) hrs
    simpa only [ENNReal.rpow_mul,finiteVariation_of_norm _ hr0] using hv
  calc
    _≤∫⁻x,∫⁻y,(finiteVariationPower (a (y,x)) r)^s ∂ν ∂μ:=lintegral_mono hp
    _=∫⁻y,∫⁻x,(finiteVariationPower (a (y,x)) r)^s ∂μ ∂ν:=by
      rw [lintegral_lintegral_swap]
      exact hme2.comp measurable_swap |>.aemeasurable
    _≤∫⁻y,B ∂ν:=lintegral_mono_ae hB
    _=B:=by simp

lemma finiteJumpCount_perturb (a b:Time N→E){lam:ℝ}(hlam:0≤ lam)
    (h:∀i,‖a i-b i‖≤ lam):
    finiteJumpCount a (4*lam)≤ finiteJumpCount b (2*lam):=by
  unfold finiteJumpCount
  apply Finset.sup_mono
  intro S hS
  have hJ:FiniteJumpFamily a (4*lam) S:=(Finset.mem_filter.mp hS).2
  refine Finset.mem_filter.mpr ⟨mem_allFamilies _,hJ.1,?_⟩
  intro p hp
  have hh:‖a p.2-a p.1‖≤‖a p.2-b p.2‖+‖b p.2-b p.1‖+‖b p.1-a p.1‖:=by
    have he:a p.2-a p.1=(a p.2-b p.2)+(b p.2-b p.1)+(b p.1-a p.1):=by abel
    conv_lhs=>rw [he]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  rw [norm_sub_rev (b p.1) (a p.1)] at hh
  linarith [hJ.2 p hp,h p.1,h p.2]

lemma greedyApprox_integrable (ν:Measure Y)[IsFiniteMeasure ν]
    (a:Y→Time N→E)(ha:∀i,Measurable (fun y=>a y i))(hi:∀i,Integrable (fun y=>a y i) ν)
    {lam:ℝ}(hlam:0≤ lam)(i:Time N):
    Integrable (fun y=>greedyApprox (a y) lam i) ν:=by
  refine ((hi i).norm.add (integrable_const lam)).mono'
    ((greedyApprox_measurable a ha (fun _=>lam) measurable_const i).aestronglyMeasurable) ?_
  filter_upwards with y
  have he:greedyApprox (a y) lam i=a y i-(a y i-greedyApprox (a y) lam i):=by abel
  conv_lhs=>rw [he]
  exact (norm_sub_le _ _).trans (add_le_add_right (greedyApprox_error (a y) hlam i) _)

lemma greedy_average_error (ν:Measure Y)[IsProbabilityMeasure ν]
    (a:Y→Time N→E)(ha:∀i,Measurable (fun y=>a y i))(hi:∀i,Integrable (fun y=>a y i) ν)
    {lam:ℝ}(hlam:0≤ lam)(i:Time N):
    ‖(∫y,a y i ∂ν)-(∫y,greedyApprox (a y) lam i ∂ν)‖≤ lam:=by
  rw [←integral_sub (hi i) (greedyApprox_integrable ν a ha hi hlam i)]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _=>norm_nonneg _) (integrable_const lam)
      (Filter.Eventually.of_forall fun y=>greedyApprox_error (a y) hlam i)).trans (by simp))
end
end R324

end

/-! ## R324.ActualFiniteJumpAverage -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]
variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]

def geometricJumpFactor (r s:ℝ):ℝ≥0∞:=1+∑'k:ℕ,ENNReal.ofReal (((2:ℝ)^k)^((r-2)*min 1 s))

lemma geometricJumpFactor_ne_top {r s:ℝ}(hs:0<s)(hr2:r<2):geometricJumpFactor r s≠⊤:=by
  let e:ℝ:=(r-2)*min 1 s
  have he:e<0:=mul_neg_of_neg_of_pos (sub_neg.mpr hr2) (lt_min zero_lt_one hs)
  have hq:0<(2:ℝ)^e:=Real.rpow_pos_of_pos (by norm_num) _
  have hq1:(2:ℝ)^e<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) he
  have hEq:∀k:ℕ,ENNReal.ofReal (((2:ℝ)^k)^e)=(ENNReal.ofReal ((2:ℝ)^e))^k:=by
    intro k
    rw [←Real.rpow_natCast_mul (by norm_num:0≤(2:ℝ)),mul_comm (k:ℝ) e,Real.rpow_mul (by norm_num:0≤(2:ℝ)),
      Real.rpow_natCast,ENNReal.ofReal_pow hq.le]
  unfold geometricJumpFactor
  change 1+∑'k:ℕ,ENNReal.ofReal (((2:ℝ)^k)^e)≠⊤
  simp_rw [hEq,ENNReal.tsum_geometric]
  apply ENNReal.add_ne_top.mpr
  exact ⟨ENNReal.one_ne_top,ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt (by exact_mod_cast ENNReal.ofReal_lt_ofReal_iff (by norm_num:0<(1:ℝ)) |>.2 hq1)))⟩

lemma positiveMoment_le_iff (μ:Measure X){s:ℝ}(hs:0<s)(f:X→ℝ≥0∞)(B:ℝ≥0∞):
    positiveMoment μ s f≤ B ↔ ∫⁻x,f x^s ∂μ ≤ B^(max 1 s):=by
  unfold positiveMoment
  by_cases h:1≤ s
  · rw [if_pos h,max_eq_right h]
    constructor
    · intro hB
      have hh:=ENNReal.rpow_le_rpow hB hs.le
      rwa [←ENNReal.rpow_mul,one_div_mul_cancel hs.ne',ENNReal.rpow_one] at hh
    · intro hB
      have hh:=ENNReal.rpow_le_rpow hB (one_div_nonneg.mpr hs.le)
      rwa [←ENNReal.rpow_mul,mul_one_div_cancel hs.ne',ENNReal.rpow_one] at hh
  · rw [if_neg h,max_eq_left (le_of_not_ge h),ENNReal.rpow_one]

/-- True uniform jump averaging in a probability family: this is the
finite-path MSZ receiver needed by the random orthogonal frame reduction.
It does not postulate a norm equivalent to the jump quasi-seminorm. -/
theorem actual_normalized_finite_jump_average (μ:Measure X)(ν:Measure Y)[SigmaFinite μ][IsProbabilityMeasure ν]
    (a:Y×X→Time N→E)(ha:∀i,Measurable (fun z=>a z i))
    (hi:∀x i,Integrable (fun y=>a (y,x) i) ν)
    {r s lam J:ℝ}(hr:1≤ r)(hr2:r<2)(hs:0<s)(hrs:1≤ r*s)(hlam:0<lam)(hJ:0<J)
    (hJump:∀ᵐ y ∂ν,∀u,0<u→positiveMoment μ s (fun x=>(finiteJumpCount (a (y,x)) u:ℝ≥0∞))≤
      ENNReal.ofReal ((J/u)^(2*min 1 s))):
    positiveMoment μ s (fun x=>(finiteJumpCount (fun i=>∫y,a (y,x) i ∂ν) (4*lam):ℝ≥0∞))≤
      ENNReal.ofReal ((J/lam)^(2*min 1 s))*geometricJumpFactor r s:=by
  have hr0:0<r:=zero_lt_one.trans_le hr
  let b:Y×X→Time N→E:=fun z=>greedyApprox (a z) lam
  have hb:∀i,Measurable (fun z=>b z i):=fun i=>greedyApprox_measurable a ha (fun _=>lam) measurable_const i
  have hbi:∀x i,Integrable (fun y=>b (y,x) i) ν:=fun x i=>
    greedyApprox_integrable ν (fun y=>a (y,x))
      (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) (hi x) hlam.le i
  let C:ℝ≥0∞:=ENNReal.ofReal ((2^r*lam^(r-2)*J^2)^(min 1 s))*geometricJumpFactor r s
  have hB:∀ᵐ y ∂ν,positiveMoment μ s (fun x=>finiteVariationPower (b (y,x)) r)≤ C:=by
    filter_upwards [hJump] with y hY
    exact greedy_variation_moment_bound μ (fun x=>a (y,x))
      (fun i=>(ha i).comp (measurable_const.prodMk measurable_id)) hs hr0 hr2 hlam hJ hY
  have hBraw:∀ᵐ y ∂ν,∫⁻x,(finiteVariationPower (b (y,x)) r)^s ∂μ ≤ C^(max 1 s):=
    hB.mono fun y h=> (positiveMoment_le_iff μ hs _ C).1 h
  have hav:=finiteVariation_average_moment μ ν b hb hbi hr hs hrs _ hBraw
  have hVar:= (positiveMoment_le_iff μ hs _ C).2 hav
  let c:ℝ≥0∞:=ENNReal.ofReal ((2*lam)^r)
  let F:X→ℕ:=fun x=>finiteJumpCount (fun i=>∫y,a (y,x) i ∂ν) (4*lam)
  let G:X→ℕ:=fun x=>finiteJumpCount (fun i=>∫y,b (y,x) i ∂ν) (2*lam)
  have hFG:∀x,F x≤ G x:=by
    intro x
    exact finiteJumpCount_perturb _ _ hlam.le (fun i=>greedy_average_error ν (fun y=>a (y,x))
      (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) (hi x) hlam.le i)
  have hM:∀x,c*(F x:ℝ≥0∞)≤ finiteVariationPower (fun i=>∫y,b (y,x) i ∂ν) r:=by
    intro x
    exact (mul_le_mul_right (by exact_mod_cast hFG x) c).trans
      (finiteJumpCount_variation_power hr0 (by positivity))
  have hMe:Measurable (fun x=>(F x:ℝ≥0∞)):=jumpCount_ennreal_measurable _
    (fun i=>(ha i).stronglyMeasurable.integral_prod_left'.measurable) _
  have hP:positiveMoment μ s (fun x=>c*(F x:ℝ≥0∞))≤ C:=
    (positiveMoment_mono μ hs hM).trans hVar
  rw [positiveMoment_mul_const μ hs c hMe] at hP
  have hC:C=c^(min 1 s)*(ENNReal.ofReal ((J/lam)^(2*min 1 s))*geometricJumpFactor r s):=by
    unfold C c
    rw [←mul_assoc]
    congr 1
    have he:=layer_constant_budget hr0 hs hlam hJ (a:=1) (by norm_num)
    simpa using he.symm
  rw [hC] at hP
  have hc:0<c:=ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  have hcT:c≠⊤:=ENNReal.ofReal_ne_top
  have hct:0<c^(min 1 s):=ENNReal.rpow_pos hc hcT
  have hctT:c^(min 1 s)≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by positivity) hcT
  exact (ENNReal.mul_le_mul_iff_right (ne_of_gt hct) hctT).1 hP
end
end R324

end

/-! ## R324.ActualJointJumpAverageL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2100000
variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
variable {N:ℕ}
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]

/-- Probability averaging of genuine L² jump bounds on the JOINT space,
not a fiberwise uniform estimate. This is the receiver Rota needs. -/
theorem actual_joint_jump_average_L2 (μ:Measure X)(ν:Measure Y)[SigmaFinite μ][IsProbabilityMeasure ν]
    (a:Y×X→Time N→E)(ha:∀i,Measurable (fun z=>a z i))
    (hi:∀x i,Integrable (fun y=>a (y,x) i) ν){lam J:ℝ}(hlam:0<lam)(hJ:0<J)
    (hJump:∀u,0<u→(∫⁻z,(finiteJumpCount (a z) u:ℝ≥0∞) ∂ν.prod μ)≤ ENNReal.ofReal ((J/u)^2)):
    ENNReal.ofReal ((4*lam)^2)*(∫⁻x,(finiteJumpCount (fun i=>∫y,a (y,x) i ∂ν) (4*lam):ℝ≥0∞) ∂μ)≤
      ENNReal.ofReal (48*J^2):=by
  let b:Y×X→Time N→E:=fun z=>greedyApprox (a z) lam
  have hb:∀i,Measurable (fun z=>b z i):=fun i=>greedyApprox_measurable a ha (fun _=>lam) measurable_const i
  have hbi:∀x i,Integrable (fun y=>b (y,x) i) ν:=fun x i=>greedyApprox_integrable ν (fun y=>a (y,x))
    (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) (hi x) hlam.le i
  have hB:(∫⁻z,finiteVariationPower (b z) 1 ∂ν.prod μ)≤ ENNReal.ofReal (6*J^2/lam):=by
    have hJp:∀u,0<u→positiveMoment (ν.prod μ) 1 (fun z=>(finiteJumpCount (a z) u:ℝ≥0∞))≤
      ENNReal.ofReal ((J/u)^((2:ℝ)*min 1 1)):=by
      intro u hu
      simpa [positiveMoment,Real.rpow_two] using hJump u hu
    have hh:=greedy_variation_moment_bound (ν.prod μ) a ha (s:=1) (r:=1) (by norm_num) (by norm_num)
      (by norm_num) hlam hJ hJp
    have hGeo:(∑'k:ℕ,ENNReal.ofReal (((2:ℝ)^k)^(-1:ℝ)))=2:=by
      simp_rw [Real.rpow_neg (by positivity:0≤(2:ℝ)^_),Real.rpow_one,←inv_pow,
        ENNReal.ofReal_pow (by positivity:0≤(2:ℝ)⁻¹),ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat]
      rw [ENNReal.tsum_geometric]
      norm_num
    simp only [positiveMoment,le_refl,if_true,one_div_one,ENNReal.rpow_one,min_self,Real.rpow_one,
      one_mul] at hh
    have hEq:1-2=(-1:ℝ):=by norm_num
    simp_rw [hEq,mul_one] at hh
    rw [hGeo] at hh
    norm_num at hh
    refine hh.trans_eq ?_
    rw [←ENNReal.ofReal_ofNat (n:=3),←ENNReal.ofReal_mul (by positivity),Real.rpow_neg_one]
    congr 1
    ring
  have hAvg:(∫⁻x,finiteVariationPower (fun i=>∫y,b (y,x) i ∂ν) 1 ∂μ)≤
      ∫⁻z,finiteVariationPower (b z) 1 ∂ν.prod μ:=by
    have hp:∀x,finiteVariationPower (fun i=>∫y,b (y,x) i ∂ν) 1≤∫⁻y,finiteVariationPower (b (y,x)) 1 ∂ν:=by
      intro x
      simpa [finiteVariation] using finiteVariation_average_le (μ:=ν) (fun y=>b (y,x))
        (fun i=>(hb i).comp (measurable_id.prodMk measurable_const)) (hbi x) (r:=1) (by norm_num)
    exact (lintegral_mono hp).trans_eq (lintegral_prod_symm _ (finiteVariationPower_measurable b hb 1).aemeasurable).symm
  let F:X→ℕ:=fun x=>finiteJumpCount (fun i=>∫y,a (y,x) i ∂ν) (4*lam)
  have hM:∀x,ENNReal.ofReal (2*lam)*(F x:ℝ≥0∞)≤ finiteVariationPower (fun i=>∫y,b (y,x) i ∂ν) 1:=by
    intro x
    have hFG:F x≤ finiteJumpCount (fun i=>∫y,b (y,x) i ∂ν) (2*lam):=
      finiteJumpCount_perturb _ _ hlam.le (fun i=>greedy_average_error ν (fun y=>a (y,x))
        (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) (hi x) hlam.le i)
    have hFG':(F x:ℝ≥0∞)≤(finiteJumpCount (fun i=>∫y,b (y,x) i ∂ν) (2*lam):ℝ≥0∞):=by exact_mod_cast hFG
    exact (mul_le_mul_right hFG' _).trans (by
      simpa [Real.rpow_one] using finiteJumpCount_variation_power (a:=fun i=>∫y,b (y,x) i ∂ν) (r:=1) (lam:=2*lam) (by norm_num) (by positivity))
  have hMe:Measurable (fun x=>(F x:ℝ≥0∞)):=jumpCount_ennreal_measurable _
    (fun i=>(ha i).stronglyMeasurable.integral_prod_left'.measurable) _
  have hh:(ENNReal.ofReal (2*lam))*(∫⁻x,(F x:ℝ≥0∞) ∂μ)≤ ENNReal.ofReal (6*J^2/lam):=by
    rw [←lintegral_const_mul _ hMe]
    exact (lintegral_mono hM).trans (hAvg.trans hB)
  change ENNReal.ofReal ((4*lam)^2)*(∫⁻x,(F x:ℝ≥0∞) ∂μ)≤_
  calc
    _=ENNReal.ofReal (8*lam)*(ENNReal.ofReal (2*lam)*(∫⁻x,(F x:ℝ≥0∞) ∂μ)):=by
      rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring
    _≤ ENNReal.ofReal (8*lam)*ENNReal.ofReal (6*J^2/lam):=mul_le_mul_right hh _
    _=_:=by rw [←ENNReal.ofReal_mul (by positivity)];congr 1;field_simp [hlam.ne'] <;> ring
end
end R324

end

/-! ## R324.ActualGaussianPathAveraging -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {n:ℕ}

def rootedHeatPath (s:ℕ→ℝ≥0)(f:Plane→ℝ)(k:ℕ)(p:(Fin (n+1)→Plane)×Plane):ℝ:=
  heatPath s f k (p.2+(∑i:Fin (n+1),p.1 i),p.1)
lemma rootedHeatPath_measurable (s:ℕ→ℝ≥0){f:Plane→ℝ}(hmf:Measurable f)(k:ℕ):
    Measurable (rootedHeatPath (n:=n) s f k):=by
  have hS:Measurable (fun z:Fin (n+1)→Plane=>∑i:Fin (n+1),z i):=Finset.univ.measurable_sum (fun i _=>measurable_pi_apply i)
  exact (heatPath_measurable s hmf k).comp ((measurable_snd.add (hS.comp measurable_fst)).prodMk measurable_fst)
lemma rootedHeatPath_eq (s:ℕ→ℝ≥0)(f:Plane→ℝ){k:ℕ}(hk:k ≤ n+1)(z:Fin (n+1)→Plane)(x:Plane):
    rootedHeatPath s f k (z,x)=heatReal (s k) f (x+suffixShift z k):=by
  unfold rootedHeatPath heatPath
  simp only [min_eq_left hk]
  rw [←prefix_add_suffix z k]
  congr 1
  abel

lemma actual_shifted_path_lintegral (s:ℕ→ℝ≥0)(F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞)(hmF:Measurable F):
    (∫⁻p,F (p.2+(∑i:Fin (n+1),p.1 i),p.1) ∂(gaussianNoise n s).prod volume)=
      ∫⁻p,F p ∂gaussianPathMeasure n s:=by
  let G:(Fin (n+1)→Plane)×Plane→ℝ≥0∞:=fun p=>F (p.2+(∑i:Fin (n+1),p.1 i),p.1)
  have hS:Measurable (fun z:Fin (n+1)→Plane=>∑i:Fin (n+1),z i):=Finset.univ.measurable_sum (fun i _=>measurable_pi_apply i)
  have hmG:Measurable G:=hmF.comp ((measurable_snd.add (hS.comp measurable_fst)).prodMk measurable_fst)
  change (∫⁻p,G p ∂(gaussianNoise n s).prod volume)=_
  unfold gaussianPathMeasure
  rw [lintegral_prod _ hmG.aemeasurable,lintegral_prod_symm _ hmF.aemeasurable]
  apply lintegral_congr
  intro z
  change (∫⁻x:Plane,F (x+(∑i:Fin (n+1),z i),z))=(∫⁻x:Plane,F (x,z))
  exact lintegral_add_right_eq_self (μ:=volume) (fun x:Plane=>F (x,z)) _

lemma actual_terminal_path_energy (s:ℕ→ℝ≥0)(hEnd:s (n+1)=0)(f:Plane→ℝ)(hmf:Measurable f):
    (∫⁻p,ENNReal.ofReal ((heatPath (n:=n) s f (n+1) p)^2) ∂gaussianPathMeasure n s)=∫⁻x,ENNReal.ofReal ((f x)^2):=by
  let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun p=>ENNReal.ofReal ((heatPath s f (n+1) p)^2)
  have hmF:Measurable F:=((heatPath_measurable s hmf _).pow_const 2).ennreal_ofReal
  have he:∀p:(Fin (n+1)→Plane)×Plane,F (p.2+(∑i:Fin (n+1),p.1 i),p.1)=ENNReal.ofReal ((f p.2)^2):=by
    intro p
    unfold F
    change ENNReal.ofReal ((rootedHeatPath s f (n+1) p)^2)=_
    rw [rootedHeatPath_eq s f le_rfl p.1 p.2,hEnd,heatReal_zero,suffixShift_full,add_zero]
  change (∫⁻p,F p ∂gaussianPathMeasure n s)=_
  rw [←actual_shifted_path_lintegral s F hmF]
  simp_rw [he]
  have hm:Measurable (fun p:(Fin (n+1)→Plane)×Plane=>ENNReal.ofReal (f p.2^2)):=((hmf.comp measurable_snd).pow_const 2).ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  simp

/-- The true heat sample after conditioning on the path root is the
double-time heat convolution. -/
theorem actual_rootedHeatPath_average (s:ℕ→ℝ≥0)(hs:Antitone s)(hEnd:s (n+1)=0)
    {f:Plane→ℝ}(hmf:Measurable f){M:ℝ}(hM:∀x,|f x|≤ M){k:ℕ}(hk:k ≤ n+1)(x:Plane):
    (∫z,rootedHeatPath (n:=n) s f k (z,x) ∂gaussianNoise n s)=heatReal (s k+s k) f x:=by
  simp_rw [rootedHeatPath_eq s f hk]
  have hm:Measurable (fun y:Plane=>heatReal (s k) f (x+y)):=(heatReal_measurable _ hmf).comp (measurable_const.add measurable_id)
  rw [←integral_map (suffixShift_measurable k).aemeasurable hm.aestronglyMeasurable,actual_gaussian_suffix_law s hs hk,hEnd,tsub_zero]
  rw [←planeGaussian_symmetric (s k)]
  rw [integral_map (show Measurable (fun y:Plane=>-y) by fun_prop).aemeasurable hm.aestronglyMeasurable]
  simp_rw [←sub_eq_add_neg]
  exact actual_heatReal_semigroup _ _ hmf hM x
end
end R324

end

/-! ## R324.ActualHeatLongJumpL2 -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {n:ℕ}

/-- The real heat semigroup at arbitrary finite reversed times ending at
zero has uniform L² jump control. All Gaussian path law and averaging
premises are discharged in this theorem. -/
theorem actual_heatReal_long_jump_L2 (s:ℕ→ℝ≥0)(hs:Antitone s)(hEnd:s (n+1)=0)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M lam J:ℝ}(hM:∀x,|f x|≤ M)
    (hlam:0<lam)(hJ:0<J)(hBudget:(∫⁻x,ENNReal.ofReal ((f x)^2))≤ ENNReal.ofReal ((J/2)^2)):
    ENNReal.ofReal ((4*lam)^2)*(∫⁻x,(finiteJumpCount (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x) (4*lam):ℝ≥0∞))≤
      ENNReal.ofReal (48*J^2):=by
  let ν:=gaussianNoise n s
  let a:(Fin (n+1)→Plane)×Plane→Time (n+1)→ℝ:=fun p i=>rootedHeatPath s f i.val p
  have ha:∀i,Measurable (fun p=>a p i):=fun i=>rootedHeatPath_measurable s hmf i.val
  have hi:∀x i,Integrable (fun z=>a (z,x) i) ν:=by
    intro x i
    apply (integrable_const M).mono' ((ha i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    have hh:=heatPath_bound s hmf hM i.val (x+(∑j:Fin (n+1),z j),z)
    simpa only [a,rootedHeatPath,Real.norm_eq_abs,Function.comp_def,id_eq,Prod.fst,Prod.snd] using hh
  have hJump:∀u,0<u→(∫⁻p,(finiteJumpCount (a p) u:ℝ≥0∞) ∂ν.prod volume)≤ ENNReal.ofReal ((J/u)^2):=by
    intro u hu
    let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun p=>(finiteJumpCount (fun i:Time (n+1)=>heatPath s f i.val p) u:ℝ≥0∞)
    have hmF:Measurable F:=jumpCount_ennreal_measurable _ (fun i=>heatPath_measurable s hmf i.val) _
    have hE:∀p:(Fin (n+1)→Plane)×Plane,(finiteJumpCount (a p) u:ℝ≥0∞)=F (p.2+(∑i:Fin (n+1),p.1 i),p.1):=fun _=>rfl
    simp_rw [hE]
    change (∫⁻p,F (p.2+(∑i:Fin (n+1),p.1 i),p.1) ∂(gaussianNoise n s).prod volume)≤_
    rw [actual_shifted_path_lintegral s F hmF]
    have hh:=actual_heatPath_jump_L2 (n:=n) s hs hmf hf hM (lam:=u/2) (by positivity)
    rw [show 2*(u/2)=u by ring,actual_terminal_path_energy s hEnd f hmf] at hh
    have hP:ENNReal.ofReal ((u/2)^2)*(∫⁻p,F p ∂gaussianPathMeasure n s)≤ ENNReal.ofReal ((J/2)^2):=hh.trans hBudget
    have hEq:ENNReal.ofReal ((J/2)^2)=ENNReal.ofReal ((u/2)^2)*ENNReal.ofReal ((J/u)^2):=by
      rw [←ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      field_simp [hu.ne']
      <;> ring
    rw [hEq] at hP
    exact (ENNReal.mul_le_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))) ENNReal.ofReal_ne_top).1 hP
  have hh:=actual_joint_jump_average_L2 volume ν a ha hi hlam hJ hJump
  have he:∀x i,(∫z,a (z,x) i ∂ν)=heatReal (s i.val+s i.val) f x:=fun x i=>
    actual_rootedHeatPath_average s hs hEnd hmf hM (Nat.le_of_lt_succ i.isLt) x
  simp_rw [he] at hh
  exact hh
end
end R324

end

/-! ## R324.ActualJumpPerturbation -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

/-- Exact splitting of each accepted original jump, by the triangle
inequality. No false subadditivity of the jump quasi-norm is used. -/
lemma finiteJumpCount_add (a b:Time N→E)(s t:ℝ):
    finiteJumpCount (fun i=>a i+b i) (s+t)≤ finiteJumpCount a s+finiteJumpCount b t:=by
  unfold finiteJumpCount
  apply Finset.sup_le
  intro S hS
  have hJ:FiniteJumpFamily (fun i=>a i+b i) (s+t) S:=(Finset.mem_filter.mp hS).2
  let L:=S.filter (fun p=>s<‖a p.2-a p.1‖)
  let R:=S.filter (fun p=>¬s<‖a p.2-a p.1‖)
  have hL:FiniteJumpFamily a s L:=⟨disjointFamily_subset hJ.1 (Finset.filter_subset _ _),fun p hp=>(Finset.mem_filter.mp hp).2⟩
  have hR:FiniteJumpFamily b t R:=by
    refine ⟨disjointFamily_subset hJ.1 (Finset.filter_subset _ _),?_⟩
    intro p hp
    have H:=Finset.mem_filter.mp hp
    have hh:‖a p.2+b p.2-(a p.1+b p.1)‖≤‖a p.2-a p.1‖+‖b p.2-b p.1‖:=by
      rw [show a p.2+b p.2-(a p.1+b p.1)=(a p.2-a p.1)+(b p.2-b p.1) by abel]
      exact norm_add_le _ _
    linarith [hJ.2 p H.1,le_of_not_gt H.2]
  have hCL:L.card≤((allFamilies N).filter (FiniteJumpFamily a s)).sup Finset.card:=finiteJumpCount_ge hL
  have hCR:R.card≤((allFamilies N).filter (FiniteJumpFamily b t)).sup Finset.card:=finiteJumpCount_ge hR
  rw [←Finset.card_filter_add_card_filter_not (s:=S) (fun p=>s<‖a p.2-a p.1‖)]
  exact add_le_add hCL hCR

lemma disjointFamily_injective_fst {S:Finset (Interval N)}(h:DisjointFamily S):
    Set.InjOn Prod.fst (S:Set (Interval N)):=by
  intro p hp q hq he
  by_contra hn
  rcases h.2 p hp q hq hn with h1|h1
  · rw [←he] at h1
    exact (not_le_of_gt (h.1 p hp)) h1
  · rw [he] at h1
    exact (not_le_of_gt (h.1 q hq)) h1

lemma disjointFamily_injective_snd {S:Finset (Interval N)}(h:DisjointFamily S):
    Set.InjOn Prod.snd (S:Set (Interval N)):=by
  intro p hp q hq he
  by_contra hn
  rcases h.2 p hp q hq hn with h1|h1
  · rw [he] at h1
    exact (not_le_of_gt (h.1 q hq)) h1
  · rw [←he] at h1
    exact (not_le_of_gt (h.1 p hp)) h1

/-- Actual jump square budget for any error path: each left endpoint and
each right endpoint used at most once. -/
theorem finiteJumpCount_square_error (b:Time N→E){lam:ℝ}(hlam:0<lam):
    ENNReal.ofReal (lam^2)*(finiteJumpCount b lam:ℝ≥0∞)≤
      ENNReal.ofReal (4*∑i:Time N,‖b i‖^2):=by
  unfold finiteJumpCount
  have hn:((allFamilies N).filter (FiniteJumpFamily b lam)).Nonempty:=
    ⟨∅,Finset.mem_filter.mpr ⟨mem_allFamilies _,disjointFamily_empty N,by simp⟩⟩
  obtain ⟨S,hS,he⟩:=Finset.exists_mem_eq_sup' hn Finset.card
  rw [←Finset.sup'_eq_sup hn,he,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hJ:FiniteJumpFamily b lam S:=(Finset.mem_filter.mp hS).2
  have h1:(lam^2*(S.card:ℝ))≤∑p∈S,‖b p.2-b p.1‖^2:=by
    rw [mul_comm,←nsmul_eq_mul,←Finset.sum_const]
    exact Finset.sum_le_sum (fun p hp=>pow_le_pow_left₀ hlam.le (hJ.2 p hp).le 2)
  have h2:∀p:Interval N,‖b p.2-b p.1‖^2≤2*(‖b p.2‖^2+‖b p.1‖^2):=by
    intro p
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by nlinarith [sq_nonneg (‖b p.2‖-‖b p.1‖)])
  have h3:(∑p∈S,‖b p.2‖^2)≤∑i:Time N,‖b i‖^2:=by
    have he:(∑i∈S.image Prod.snd,‖b i‖^2)=∑p∈S,‖b p.2‖^2:=by
      rw [Finset.sum_image]
      exact fun i hi j hj hij=>disjointFamily_injective_snd hJ.1 hi hj hij
    rw [←he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
  have h4:(∑p∈S,‖b p.1‖^2)≤∑i:Time N,‖b i‖^2:=by
    have he:(∑i∈S.image Prod.fst,‖b i‖^2)=∑p∈S,‖b p.1‖^2:=by
      rw [Finset.sum_image]
      exact fun i hi j hj hij=>disjointFamily_injective_fst hJ.1 hi hj hij
    rw [←he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
  refine h1.trans ((Finset.sum_le_sum (fun p _=>h2 p)).trans ?_)
  rw [←Finset.mul_sum,Finset.sum_add_distrib]
  linarith

variable {X:Type*}[MeasurableSpace X][MeasurableSpace E][BorelSpace E][MeasurableSub₂ E][MeasurableAdd₂ E]

/-- Integrated L² receiver: replacing actual paths by an L² square error
preserves uniform jump estimates, with explicit finite constants. -/
theorem actual_jump_L2_perturbation (μ:Measure X)(a b:X→Time N→E)
    (ha:∀i,Measurable (fun x=>a x i))(hb:∀i,Measurable (fun x=>b x i))
    {lam:ℝ}(hlam:0<lam):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i=>a x i+b x i) (2*lam):ℝ≥0∞) ∂μ)≤
      ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (a x) lam:ℝ≥0∞) ∂μ)+
        4*∑i:Time N,∫⁻x,ENNReal.ofReal (‖b x i‖^2) ∂μ:=by
  let c:=ENNReal.ofReal (lam^2)
  have hA:Measurable (fun x=>(finiteJumpCount (a x) lam:ℝ≥0∞)):=jumpCount_ennreal_measurable a ha lam
  have hB:Measurable (fun x=>(finiteJumpCount (b x) lam:ℝ≥0∞)):=jumpCount_ennreal_measurable b hb lam
  have hAB:Measurable (fun x=>(finiteJumpCount (fun i=>a x i+b x i) (2*lam):ℝ≥0∞)):=
    jumpCount_ennreal_measurable _ (fun i=>(ha i).add (hb i)) _
  change c*(∫⁻x,(finiteJumpCount (fun i=>a x i+b x i) (2*lam):ℝ≥0∞) ∂μ)≤_
  rw [←lintegral_const_mul _ hAB,←lintegral_const_mul _ hA]
  have hP:∀x,c*(finiteJumpCount (fun i=>a x i+b x i) (2*lam):ℝ≥0∞)≤
      c*(finiteJumpCount (a x) lam:ℝ≥0∞)+ENNReal.ofReal (4*∑i:Time N,‖b x i‖^2):=by
    intro x
    have hh:=finiteJumpCount_add (a x) (b x) lam lam
    rw [←two_mul] at hh
    have hh':(finiteJumpCount (fun i=>a x i+b x i) (2*lam):ℝ≥0∞)≤(finiteJumpCount (a x) lam:ℝ≥0∞)+(finiteJumpCount (b x) lam:ℝ≥0∞):=by exact_mod_cast hh
    refine (mul_le_mul_right hh' c).trans ?_
    rw [mul_add]
    exact add_le_add_right (finiteJumpCount_square_error (b x) hlam) _
  refine (lintegral_mono hP).trans ?_
  rw [lintegral_add_left (f := fun x => c * (finiteJumpCount (a x) lam : ℝ≥0∞)) (measurable_const.mul hA) _]
  apply add_le_add_right
  simp_rw [ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ)),ENNReal.ofReal_sum_of_nonneg (fun i _=>sq_nonneg _)]
  rw [lintegral_const_mul _ (Finset.univ.measurable_sum (fun i _=>((hb i).norm.pow_const (2:ℕ)).ennreal_ofReal)),lintegral_finsetSum _ (fun i _=>((hb i).norm.pow_const (2:ℕ)).ennreal_ofReal)]
  norm_num
end
end R324

end

