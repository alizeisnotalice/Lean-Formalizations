module

public import Mathlib
public import R132Weights
public import R136.BVLipschitzPolar

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Finset R17
open scoped Topology ENNReal NNReal Classical BigOperators
namespace PTZ.R132.MeasureGrid
variable {d M : ℕ} [Nonempty (Fin d)]
set_option maxHeartbeats 3400000

set_option backward.isDefEq.respectTransparency false in
/-- The padded hat compensating for the missing mass has derivative equal to
the negative sum of the other derivatives, including outside the finite box. -/
lemma padded_total {s : ℝ} (hs : 0 < s) (z₀ : LatticeIndex d M) {x : Space d}
    (hd : ∀ z, DifferentiableAt ℝ (paddedHat s z₀ z) x) :
    s * (∑ z, ‖fderiv ℝ (paddedHat s z₀ z) x‖) ≤ 2 * 2^d * (d:ℝ) := by
  let D (z) := fderiv ℝ (paddedHat s z₀ z) x
  let F (z : LatticeIndex d M) := ‖fderiv ℝ (tensorHat s z.val) x‖
  have hpart : (∑ z, D z) = 0 := by
    have h : HasFDerivAt (fun y => ∑ z, paddedHat s z₀ z y) (∑ z, D z) x := by
      have H := HasFDerivAt.sum (u:=Finset.univ) (fun z _ => (hd z).hasFDerivAt)
      have he : (∑ z, paddedHat s z₀ z) = (fun y => ∑ z, paddedHat s z₀ z y) := by
        funext y
        rw [Finset.sum_apply]
      rw [he] at H
      exact H
    simp_rw [paddedHat_sum] at h
    exact h.unique (hasFDerivAt_const (1:ℝ) x)
  let U := (univ : Finset (LatticeIndex d M)).erase z₀
  have he : (∑ z ∈ U, D z) = -D z₀ :=
    eq_neg_of_add_eq_zero_left ((sum_erase_add _ _ (Finset.mem_univ z₀)).trans hpart)
  have h1 : ‖D z₀‖ ≤ ∑ z ∈ U, ‖D z‖ := by
    simpa only [he,norm_neg] using norm_sum_le U D
  have h2 : (∑ z ∈ U, ‖D z‖) ≤ ∑ z, F z := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
      (fun z _ _ => show 0 ≤ F z from norm_nonneg _))
    apply sum_le_sum
    intro z hz
    have hne := (Finset.mem_erase.mp hz).1
    have hp : paddedHat s z₀ z = tensorHat s z.val := by funext y; simp [paddedHat,hne]
    exact le_of_eq (by unfold D F; rw [hp])
  let S := (univ : Finset (LatticeIndex d M)).filter (fun z => tensorHat s z.val x ≠ 0)
  have h3 : (∑ z, F z) ≤ (2:ℝ)^d * ((d:ℝ)/s) := by
    have hz : (∑ z, F z) = ∑ z ∈ S, F z := by
      symm
      apply sum_subset (Finset.subset_univ S)
      intro z _ h
      have hh : tensorHat s z.val x = 0 := by simpa [S] using h
      unfold F
      rw [nonnegative_zero_fderiv (tensorHat_nonneg _ _) hh,norm_zero]
    rw [hz]
    have hb (z : LatticeIndex d M) : F z ≤ (d:ℝ)/s := by
      have H := norm_fderiv_le_of_lipschitz ℝ (tensorHat_lipschitz hs z.val) (x₀ := x)
      have hcoef : (((d • (⟨s⁻¹,inv_nonneg.mpr hs.le⟩:ℝ≥0)):ℝ≥0):ℝ) = (d:ℝ)*s⁻¹ := by
        rw [Nonneg.coe_nsmul,nsmul_eq_mul]
      change F z ≤ (((d • (⟨s⁻¹,inv_nonneg.mpr hs.le⟩:ℝ≥0)):ℝ≥0):ℝ) at H
      rw [hcoef] at H
      simpa only [div_eq_mul_inv] using H
    apply (sum_le_sum (fun z _ => hb z)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast subtype_active_hats_card (M := M) s x)
      (by positivity)
  have h4 : (∑ z, ‖D z‖) ≤ 2 * ((2:ℝ)^d * ((d:ℝ)/s)) := by
    rw [← sum_erase_add _ _ (Finset.mem_univ z₀)]
    change (∑ z ∈ U, ‖D z‖) + ‖D z₀‖ ≤ _
    linarith
  apply (mul_le_mul_of_nonneg_left h4 hs.le).trans_eq
  field_simp
  <;> ring

/-- Uniform bound for the mixed row on the whole space, with no interior
assumption on the position. -/
lemma global_row {I : Type} [Fintype I] [DecidableEq I] {s τ : ℝ}
    (hs : 0 < s) (hτ : 0 < τ) (z₀ : LatticeIndex d M) (lab : I → X d)
    (θ : LatticeIndex d M → X d) (ν : LatticeIndex d M → I) (k : ℕ) {x : X d}
    (hd : ∀ z, DifferentiableAt ℝ (paddedHat s z₀ z) x) (i : I) :
    gridMixedCost s τ z₀ lab θ ν k x i ≤ 1 + 4 * (2:ℝ)^d * d := by
  have hh := padded_total hs z₀ hd
  refine add_le_add (gridMixedRate_le_one hτ z₀ lab θ k x i) ?_
  unfold gridMixedRow
  by_cases hk : k = 0
  · simp only [if_pos hk]
    apply (mul_le_mul_of_nonneg_left (forcedRow_derivative ν _ hd i) hs.le).trans
    nlinarith [show 0 ≤ (2:ℝ)^d * d by positivity]
  · simp only [if_neg hk]
    have H := replacementRow_gradient (τ := τ) lab θ ν (paddedHat s z₀)
      (Eventually.of_forall (paddedHat_sum s z₀)) hd i
    apply (mul_le_mul_of_nonneg_left H hs.le).trans
    have he := sum_le_sum (s := (univ : Finset (LatticeIndex d M))) (fun z _ =>
      mul_le_of_le_one_left (norm_nonneg (fderiv ℝ (paddedHat s z₀ z) x))
        (replaceProbability_le_one hτ (lab i) (θ z)))
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
      (by norm_num : (0:ℝ) ≤ 2)) hs.le).trans
    linarith

/-- The probability of an actual state change is at most the probability of
performing a replacement, which also permits reselection of the same label. -/
lemma offdiagonal {I : Type} [Fintype I] [DecidableEq I] (s τ : ℝ)
    (z₀ : LatticeIndex d M) (lab : I → X d) (θ : LatticeIndex d M → X d)
    (ν : LatticeIndex d M → I) {k : ℕ} (hk : k ≠ 0) (x : X d) (i : I) :
    (∑ j, if j = i then 0 else gridMixedRow s τ z₀ lab θ ν k x i j) ≤
      gridMixedRate s τ z₀ lab θ k x i := by
  simp only [gridMixedRow,gridMixedRate,hk,ite_false,gridReplacementRow,gridReplacementRate,
    replacementRow,replacementRate]
  let f := fun z => paddedHat s z₀ z x * replaceProbability τ (lab i) (θ z)
  have h (j : I) :
      (if j = i then (0:ℝ) else
        ∑ z, paddedHat s z₀ z x * ((1-replaceProbability τ (lab i) (θ z))*pointMass i j +
          replaceProbability τ (lab i) (θ z)*pointMass (ν z) j)) ≤
        ∑ z, f z * pointMass (ν z) j := by
    split_ifs with he
    · exact sum_nonneg fun z _ => mul_nonneg
        (mul_nonneg (paddedHat_nonneg _ _ _ _) (replaceProbability_nonneg _ _ _))
        (pointMass_nonneg _ _)
    · simp [f,pointMass,he,mul_assoc]
  apply (sum_le_sum (fun j _ => h j)).trans
  rw [sum_comm]
  simp_rw [← mul_sum,pointMass_sum,mul_one]
  exact le_rfl

variable {A : Finset (Space d)}

/-- Extension by zero of a finite-label transition to all possible states. -/
def transition (R : ℕ → Space d → ↥A → ↥A → ℝ) : Transitions d :=
  fun k n m x => if hn : n ∈ A then
    if hm : m ∈ A then R (k-1) x ⟨n,hn⟩ ⟨m,hm⟩ else 0 else 0

/-- Extension by zero of the finite-label probability law. -/
def law (R : ℕ → Space d → ↥A → ↥A → ℝ) (u : ↥A → ℝ) : Marginals d :=
  fun k n x => if hn : n ∈ A then marginals (fun l => R l x) u k ⟨n,hn⟩ else 0

/-- The physical row with index k+1 is the source row indexed by k. -/
lemma transition_eq (R : ℕ → Space d → ↥A → ↥A → ℝ) (k : ℕ) (i j : ↥A) :
    transition R (k+1) i.val j.val = fun x => R k x i j := by
  funext x
  simp [transition,i.property,j.property]

/-- Marginals at a selected label agree with the subtype law. -/
lemma law_eq (R : ℕ → Space d → ↥A → ↥A → ℝ) (u : ↥A → ℝ)
    (k : ℕ) (i : ↥A) (x : Space d) :
    law R u k i.val x = marginals (fun l => R l x) u k i := by simp [law,i.property]

/-- Switch between the labels in A and their subtype. -/
lemma sum_labels {E : Type*} [AddCommMonoid E] (A : Finset (Space d)) (f : Space d → E) :
    ∑ i ∈ A, f i = ∑ i : ↥A, f i.val := (Finset.sum_attach A f).symm

/-- Stochasticity and Lipschitz continuity descend to the prescribed finite set. -/
lemma chain_of_rows (R : ℕ → Space d → ↥A → ↥A → ℝ) (i₀ : ↥A)
    (hp : ∀ k x, RowStochastic (R k x))
    (hl : ∀ k i j, ∃ K : ℝ≥0, LipschitzWith K (fun x => R k x i j)) (N : ℕ) :
    Chain N A i₀.val (transition R) (law R (pointMass i₀)) := by
  refine ⟨?_,?_⟩
  · intro i hi x
    rw [law_eq R _ 0 ⟨i,hi⟩ x]
    simp [marginals,pointMass,Subtype.ext_iff]
  · intro k hk i hi
    obtain _|k := k
    · simp at hk
    have he (j : ↥A) := transition_eq R k ⟨i,hi⟩ j
    refine ⟨?_,?_,?_⟩
    · intro j hj
      rw [he ⟨j,hj⟩]
      exact ⟨hl k _ _,fun x => (hp k x).1 _ _⟩
    · intro x
      rw [sum_labels]
      simp_rw [he]
      exact (hp k x).2 _
    · intro x
      rw [sum_labels,law_eq R _ (k+1) ⟨i,hi⟩ x]
      simp only [Nat.add_sub_cancel,law_eq]
      change (∑ j : ↥A, marginals (fun l => R l x) (pointMass i₀) k j * R k x j ⟨i,hi⟩) = _
      apply sum_congr rfl
      intro j _
      rw [show transition R (k+1) j.val i x = R k x j ⟨i,hi⟩ from congrFun (transition_eq R k j ⟨i,hi⟩) x]

/-- The nonnegative real-valued cost in the frozen statement is bounded by
the expected row cost used in the prefix argument. -/
lemma cost_le (s : ℕ → ℝ) (hs : ∀ k, s k = scale (k+1)) {τ : ℝ} (hτ : 0 < τ)
    (z₀ : LatticeIndex d M) (θ : ℕ → LatticeIndex d M → X d)
    (ν : ℕ → LatticeIndex d M → ↥A) (u : ↥A → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hum : ∑ i, u i = 1) (k : ℕ) (x : Space d) :
    let R := fun l => gridMixedRow (s l) τ z₀ Subtype.val (θ l) (ν l) l
    cost A (transition R) (law R u) (k+1) x ≤
      gridExpectedCost s τ z₀ Subtype.val θ ν u k x := by
  let R := fun l => gridMixedRow (s l) τ z₀ Subtype.val (θ l) (ν l) l
  let P := fun l => R l x
  let a := marginals P u k
  let r : ↥A → ℝ := gridMixedRate (s k) τ z₀ Subtype.val (θ k) k x
  have hp (l) : RowStochastic (P l) := gridMixedRow_stochastic hτ _ _ _ _ _ _
  have ha := marginals_nonneg P u hu hp k
  have hchange : changeCost A (transition R) (law R u) (k+1) x ≤ ∑ i, a i * r i := by
    by_cases hk : k = 0
    · subst k
      simpa [changeCost,a,marginals,r,gridMixedRate] using hum.symm.le
    · have hk' : k+1 ≠ 1 := by omega
      rw [changeCost,if_neg hk',sum_labels]
      apply sum_le_sum
      intro i _
      rw [sum_labels,law_eq,Nat.add_sub_cancel]
      simp only [transition_eq,Subtype.val_inj]
      exact mul_le_mul_of_nonneg_left (offdiagonal _ _ _ _ _ _ hk x i) (ha i)
  change cost A (transition R) (law R u) (k+1) x ≤ _
  unfold cost gridExpectedCost gridMixedCost
  simp only [mul_add,sum_add_distrib]
  apply add_le_add hchange
  rw [sum_labels,mul_sum]
  apply sum_le_sum
  intro i _
  rw [sum_labels,law_eq,Nat.add_sub_cancel,← hs]
  simp only [transition_eq,R,R136.bv_gradient_norm]
  exact le_of_eq (mul_left_comm _ _ _)

end PTZ.R132.MeasureGrid
