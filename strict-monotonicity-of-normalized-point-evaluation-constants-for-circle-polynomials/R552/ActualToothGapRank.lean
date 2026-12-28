module
public import R552.ActualOrderedToothNodes
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_toothNode_filter_rank {n : ℕ} (p : StrictExponent) (j : Fin (n+1)) {t : ℝ}
    (ht : t∈Ioo (toothNode n p j.castSucc) (toothNode n p j.succ)) :
    ((toothNodes n p).filter (·<t)).card=j.val+1 := by
  let F := toothNode n p
  have he : (toothNodes n p).filter (·<t) = (Finset.Iio j.succ).image F := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_Iio]
    constructor
    · rintro ⟨hx,hxt⟩
      obtain ⟨i,hi⟩ : x∈Set.range F := (actual_toothNodes_range n p).symm ▸ hx
      refine ⟨i,?_,hi⟩
      exact F.strictMono.lt_iff_lt.mp (hi.symm ▸ hxt.trans ht.2)
    · rintro ⟨i,hi,rfl⟩
      have hle : i≤j.castSucc := by
        change i.val<j.val+1 at hi
        change i.val≤j.val
        omega
      exact ⟨actual_toothNodes_mem p i,(F.monotone hle).trans_lt ht.1⟩
  rw [he,Finset.card_image_of_injective _ F.injective,Fin.card_Iio]
  rfl

theorem actual_rootsBefore_gap_rank {n : ℕ} (p : StrictExponent) (j : Fin (n+1)) {t : ℝ}
    (ht : t∈Ioo (toothNode n p j.castSucc) (toothNode n p j.succ)) : rootsBefore n p t=j.val := by
  have hgap := actual_toothGap_between_nodes p j ht
  have hr := actual_toothNode_filter_rank p j ht
  have h0 : (0:ℝ)∉(toothRootAngles n p).filter (·<t) := by
    intro h
    exact lt_irrefl _ (actual_toothRootAngles_bounds p (Finset.mem_filter.mp h).1).1
  rw [toothNodes,Finset.filter_insert,if_pos hgap.1,Finset.filter_insert,
    if_neg (not_lt.mpr hgap.2.1.le),Finset.card_insert_of_notMem h0] at hr
  unfold toothRootAngles at hr
  rw [Finset.filter_image,Finset.card_image_of_injOn (fun a ha b hb hab =>
    actual_rootAngle_injOn p (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab)] at hr
  unfold rootsBefore
  omega

theorem actual_toothGap_angle_surjective {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1)) :
    Ioo (-Real.pi/2) (Real.pi/2) ⊆ toothBoundaryAngle n p ''
      Ioo (toothNode n p j.castSucc) (toothNode n p j.succ) := by
  let a := toothNode n p j.castSucc
  let b := toothNode n p j.succ
  have hab : a<b := (toothNode n p).strictMono (by exact Fin.castSucc_lt_succ)
  have h1 := actual_toothBoundaryAngle_right hn p (actual_toothNode_root p j.castSucc)
  have h2 := actual_toothBoundaryAngle_left hn p (actual_toothNode_root p j.succ)
  have hc : ContinuousOn (toothBoundaryAngle n p) (Ioo a b) :=
    (actual_toothBoundaryAngle_continuousOn p).mono (fun t ht => actual_toothGap_between_nodes p j ht)
  exact isPreconnected_Ioo.intermediate_value_Ioo
    (le_principal_iff.mpr (Ioo_mem_nhdsGT hab)) (le_principal_iff.mpr (Ioo_mem_nhdsLT hab)) hc h1 h2

theorem actual_tooth_arc_surjective {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1)) {θ : ℝ}
    (hθ : θ∈Ioo (-Real.pi/2) (Real.pi/2)) :
    ∃ t∈Ioo (toothNode n p j.castSucc) (toothNode n p j.succ),
      toothBoundaryMap n p t=((toothCenter p j.val+θ:ℝ):ℂ)+Complex.I*(Real.log (Real.cos θ):ℂ) := by
  obtain ⟨t,ht,he⟩ := actual_toothGap_angle_surjective hn p j hθ
  refine ⟨t,ht,?_⟩
  rw [actual_tooth_boundary_arc p (actual_toothGap_between_nodes p j ht),actual_rootsBefore_gap_rank p j ht,he]
end R552
