module
public import R552.ActualRootPotentialOrder
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_logRootPotential_conj {n : ℕ} (p : StrictExponent) (s : ℂ) :
    extremalLogRootPotential n p (conj s)=extremalLogRootPotential n p s := by
  let f (t : CirclePoint) := extremalDensity n p t*Real.log ‖(AddCircle.toCircle t:ℂ)-conj s‖
  have he (t : CirclePoint) : f (-t)=extremalDensity n p t*Real.log ‖(AddCircle.toCircle t:ℂ)-s‖ := by
    unfold f
    rw [actual_extremalDensity_even,AddCircle.toCircle_neg,Circle.coe_inv_eq_conj,←map_sub,Complex.norm_conj]
  letI : Measure.IsAddHaarMeasure circleProbability := inferInstanceAs (Measure.IsAddHaarMeasure
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  letI : Measure.IsNegInvariant circleProbability := inferInstanceAs (Measure.IsNegInvariant
    (@AddCircle.haarAddCircle (2*Real.pi) ⟨by positivity⟩))
  have hi := (Measure.measurePreserving_neg circleProbability).integral_comp
    (Homeomorph.neg CirclePoint).measurableEmbedding f
  simp_rw [he] at hi
  unfold extremalLogRootPotential
  rw [←map_one (conj : ℂ→+*ℂ),←map_sub,Complex.norm_conj]
  change Real.log ‖1-s‖-(∫ t,f t ∂circleProbability)/circleMinimum n p=_
  rw [←hi]
  simp only [map_one]

theorem actual_rootPotential_period_reflect {n : ℕ} (p : StrictExponent) (t : ℝ) :
    actualBoundaryPotential n p (2*Real.pi-t)=actualBoundaryPotential n p t := by
  have h : periodicExp ((2*Real.pi-t:ℝ):ℂ)=conj (periodicExp t) := by
    rw [show ((2*Real.pi-t:ℝ):ℂ)=((-t:ℝ):ℂ)+((2*Real.pi:ℝ):ℂ) by push_cast; ring,
      periodicExp_period,periodicExp_neg_real]
  unfold actualBoundaryPotential actualAngularLogPotential
  rw [actualDiskLogPotential_re,actualDiskLogPotential_re,h,actual_logRootPotential_conj]

theorem actual_toothNodes_reflect_mem {n : ℕ} (p : StrictExponent) {t : ℝ} (ht : t∈toothNodes n p) :
    2*Real.pi-t∈toothNodes n p := by
  simp only [toothNodes,Finset.mem_insert] at ht ⊢
  rcases ht with rfl|rfl|ht
  · right; left; ring
  · left; ring
  · right; right
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    have hR := actual_extremal_root_property p (by simpa using hs)
    have H := actual_rootAngle_conj hR.1 hR.2
    exact Finset.mem_image.mpr ⟨conj s,actual_root_conj_mem p hs,by linarith⟩

theorem actual_toothNode_reverse {n : ℕ} (p : StrictExponent) (i : Fin (n+2)) :
    toothNode n p i.rev=2*Real.pi-toothNode n p i := by
  let F := toothNode n p
  let g (i : Fin (n+2)) := 2*Real.pi-F i.rev
  have hg (i : Fin (n+2)) : g i∈toothNodes n p :=
    actual_toothNodes_reflect_mem p (actual_toothNodes_mem p i.rev)
  have hm : StrictMono g := by
    intro i j hij
    have H := F.strictMono (Fin.rev_lt_rev.mpr hij)
    dsimp [g]; linarith
  have H := Finset.orderEmbOfFin_unique (actual_toothNodes_card n p) hg hm
  have He := congrFun H i
  change 2*Real.pi-F i.rev=F i at He
  change F i.rev=2*Real.pi-F i
  linarith

theorem actual_rootPotential_node_reverse {n : ℕ} (p : StrictExponent) (i : Fin (n+2)) :
    actualBoundaryPotential n p (toothNode n p i.rev)=actualBoundaryPotential n p (toothNode n p i) := by
  rw [actual_toothNode_reverse,actual_rootPotential_period_reflect]

theorem actual_toothNode_internal_of_root {n : ℕ} (p : StrictExponent) {s : ℂ}
    (hs : s∈(extremalPolynomial n p).roots) :
    ∃ i : Fin (n+2), 0 < i.val ∧ i.val≤n ∧ toothNode n p i=rootAngle s := by
  have hm : rootAngle s∈toothNodes n p := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨s,by simpa using hs,rfl⟩))
  obtain ⟨i,hi⟩ : rootAngle s∈Set.range (toothNode n p) := (actual_toothNodes_range n p).symm ▸ hm
  have hS := actual_extremal_root_property p hs
  have hB := actual_rootAngle_bounds hS.1 hS.2
  refine ⟨i,?_,?_,hi⟩
  · by_contra! h
    have he : i=0 := Fin.ext (by change i.val=0; omega)
    rw [he,actual_toothNode_zero] at hi
    linarith
  · by_contra! h
    have he : i=Fin.last (n+1) := Fin.ext (by have H := i.isLt; simp; omega)
    rw [he,actual_toothNode_last] at hi
    linarith

def actual_middle_node (n : ℕ) : Fin (n+2) := ⟨(n+1)/2,by omega⟩

theorem actual_rootPotential_below_middle {n : ℕ} (hn : 0<n) (p : StrictExponent) (i : Fin (n+2))
    (hi : 0 < i.val) (hiM : i.val≤(actual_middle_node n).val) :
    actualBoundaryPotential n p (toothNode n p i)≤actualBoundaryPotential n p (toothNode n p (actual_middle_node n)) := by
  let F (k : ℕ) : ℝ := if h : k<n+2 then actualBoundaryPotential n p (toothNode n p ⟨k,h⟩) else 0
  have H (k : ℕ) (hik : i.val≤k) (hk : k<(actual_middle_node n).val) : F k≤F (k+1) := by
    have hm : (actual_middle_node n).val=(n+1)/2 := rfl
    have hk0 : 0<k := lt_of_lt_of_le hi hik
    have hk1 : k<n+1 := by omega
    let j : Fin (n+1) := ⟨k,hk1⟩
    have hj : 2*j.val≤n := by dsimp [j]; omega
    have H := actual_rootPotential_ordered hn p j hk0 hj
    unfold F
    rw [dif_pos (by omega),dif_pos (by omega)]
    exact H
  have hF : F i.val≤F (actual_middle_node n).val := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hiM
    rw [hd]
    have hall : ∀ k≤d,F i.val≤F (i.val+k) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        exact (ih (by omega)).trans (H (i.val+k) (by omega) (by omega))
    exact hall d le_rfl
  unfold F at hF
  rw [dif_pos i.isLt,dif_pos (actual_middle_node n).isLt] at hF
  exact hF

theorem actual_rootPotential_middle_upper {n : ℕ} (hn : 0<n) (p : StrictExponent) {s : ℂ}
    (hs : s∈(extremalPolynomial n p).roots) :
    extremalLogRootPotential n p s≤actualBoundaryPotential n p (toothNode n p (actual_middle_node n)) := by
  obtain ⟨i,hi,hi',he⟩ := actual_toothNode_internal_of_root p hs
  have hS := actual_extremal_root_property p hs
  have hEq : actualBoundaryPotential n p (toothNode n p i)=extremalLogRootPotential n p s := by
    unfold actualBoundaryPotential actualAngularLogPotential
    rw [actualDiskLogPotential_re,he,actual_rootAngle_exp hS.1]
  rw [←hEq]
  by_cases h : i.val≤(actual_middle_node n).val
  · exact actual_rootPotential_below_middle hn p i hi h
  · rw [←actual_rootPotential_node_reverse p i]
    have hr : i.rev.val=n+1-i.val := by simp [Fin.rev]
    have hM : (actual_middle_node n).val=(n+1)/2 := rfl
    exact actual_rootPotential_below_middle hn p i.rev (by omega) (by omega)
end R552
