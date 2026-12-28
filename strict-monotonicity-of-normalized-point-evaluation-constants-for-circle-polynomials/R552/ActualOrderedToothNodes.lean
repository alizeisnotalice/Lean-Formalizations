module
public import R552.ActualToothAngleLimits
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def toothRootAngles (n : ℕ) (p : StrictExponent) : Finset ℝ :=
  (extremalPolynomial n p).roots.toFinset.image rootAngle

theorem actual_rootAngle_injOn {n : ℕ} (p : StrictExponent) :
    Set.InjOn rootAngle ((extremalPolynomial n p).roots.toFinset : Set ℂ) := by
  intro a ha b hb h
  have ha' := actual_rootAngle_exp (actual_extremal_root_property p (by simpa using ha)).1
  have hb' := actual_rootAngle_exp (actual_extremal_root_property p (by simpa using hb)).1
  rw [←ha',←hb',h]

theorem actual_toothRootAngles_card (n : ℕ) (p : StrictExponent) : (toothRootAngles n p).card=n := by
  unfold toothRootAngles
  rw [Finset.card_image_of_injOn (actual_rootAngle_injOn p),Multiset.toFinset_card_of_nodup (actual_extremal_roots_nodup n p)]
  exact actual_extremal_roots_card n p

theorem actual_toothRootAngles_bounds {n : ℕ} (p : StrictExponent) {t : ℝ} (ht : t∈toothRootAngles n p) :
    0<t ∧ t<2*Real.pi := by
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
  have H := actual_extremal_root_property p (by simpa using hs)
  exact actual_rootAngle_bounds H.1 H.2

def toothNodes (n : ℕ) (p : StrictExponent) : Finset ℝ :=
  insert 0 (insert (2*Real.pi) (toothRootAngles n p))

theorem actual_toothNodes_card (n : ℕ) (p : StrictExponent) : (toothNodes n p).card=n+2 := by
  have h0 : (0:ℝ)∉toothRootAngles n p := fun h => lt_irrefl _ (actual_toothRootAngles_bounds p h).1
  have hT : 2*Real.pi∉toothRootAngles n p := fun h => lt_irrefl _ (actual_toothRootAngles_bounds p h).2
  unfold toothNodes
  rw [Finset.card_insert_of_notMem (by simp [h0,show (0:ℝ)≠2*Real.pi by positivity]),
    Finset.card_insert_of_notMem hT,actual_toothRootAngles_card]

def toothNode (n : ℕ) (p : StrictExponent) : Fin (n+2) ↪o ℝ :=
  (toothNodes n p).orderEmbOfFin (actual_toothNodes_card n p)

theorem actual_toothNodes_mem {n : ℕ} (p : StrictExponent) (i : Fin (n+2)) : toothNode n p i∈toothNodes n p :=
  Finset.orderEmbOfFin_mem _ _ _

theorem actual_toothNodes_range (n : ℕ) (p : StrictExponent) :
    Set.range (toothNode n p)=toothNodes n p := Finset.range_orderEmbOfFin _ _

theorem actual_toothNodes_bounds {n : ℕ} (p : StrictExponent) (i : Fin (n+2)) :
    0≤toothNode n p i ∧ toothNode n p i≤2*Real.pi := by
  have H := actual_toothNodes_mem p i
  simp only [toothNodes,Finset.mem_insert] at H
  rcases H with H|H|H
  · rw [H]; constructor <;> linarith [Real.pi_pos]
  · rw [H]; constructor <;> linarith [Real.pi_pos]
  · exact ⟨(actual_toothRootAngles_bounds p H).1.le,(actual_toothRootAngles_bounds p H).2.le⟩

theorem actual_toothNode_zero (n : ℕ) (p : StrictExponent) : toothNode n p 0=0 := by
  obtain ⟨i,hi⟩ : 0∈Set.range (toothNode n p) := by rw [actual_toothNodes_range]; simp [toothNodes]
  exact le_antisymm (hi ▸ (toothNode n p).monotone (Fin.zero_le i)) (actual_toothNodes_bounds p 0).1

theorem actual_toothNode_last (n : ℕ) (p : StrictExponent) : toothNode n p (Fin.last (n+1))=2*Real.pi := by
  obtain ⟨i,hi⟩ : 2*Real.pi∈Set.range (toothNode n p) := by rw [actual_toothNodes_range]; simp [toothNodes]
  exact le_antisymm (actual_toothNodes_bounds p _).2 (hi ▸ (toothNode n p).monotone (Fin.le_last i))

theorem actual_toothNode_root {n : ℕ} (p : StrictExponent) (i : Fin (n+2)) :
    periodicExp (toothNode n p i:ℂ)=1 ∨ periodicExp (toothNode n p i:ℂ)∈(extremalPolynomial n p).roots := by
  have H := actual_toothNodes_mem p i
  simp only [toothNodes,Finset.mem_insert] at H
  rcases H with H|H|H
  · left; rw [H]; simp [periodicExp]
  · left; rw [H]; exact (by simpa [periodicExp] using periodicExp_period (0:ℂ))
  · right
    obtain ⟨s,hs,hst⟩ := Finset.mem_image.mp H
    rw [←hst,actual_rootAngle_exp (actual_extremal_root_property p (by simpa using hs)).1]
    simpa using hs

theorem actual_toothGap_between_nodes {n : ℕ} (p : StrictExponent) (j : Fin (n+1)) {t : ℝ}
    (ht : t∈Ioo (toothNode n p j.castSucc) (toothNode n p j.succ)) : toothGap n p t := by
  have h0 := (actual_toothNodes_bounds p j.castSucc).1.trans_lt ht.1
  have hT := ht.2.trans_le (actual_toothNodes_bounds p j.succ).2
  refine ⟨h0,hT,?_⟩
  intro hp
  have hs := (Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mpr hp
  have hab := actual_rootAngle_bounds (periodicExp_real_unit t) (periodicExp_real_ne_one h0 hT)
  have hθ : rootAngle (periodicExp t)=t := by
    by_contra hne
    exact periodicExp_real_ne_of_ne_close hne (by rw [abs_lt]; constructor <;> linarith [hab.1,hab.2])
      (actual_rootAngle_exp (periodicExp_real_unit t))
  have hmem : t∈toothNodes n p := by
    unfold toothNodes toothRootAngles
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨periodicExp t,by simpa using hs,hθ⟩))
  obtain ⟨i,hi⟩ : t∈Set.range (toothNode n p) := (actual_toothNodes_range n p).symm ▸ hmem
  have hleft : j.castSucc < i := (toothNode n p).strictMono.lt_iff_lt.mp (hi.symm ▸ ht.1)
  have hright : i < j.succ := (toothNode n p).strictMono.lt_iff_lt.mp (hi.symm ▸ ht.2)
  change j.val < i.val at hleft
  change i.val < j.val+1 at hright
  omega
end R552
