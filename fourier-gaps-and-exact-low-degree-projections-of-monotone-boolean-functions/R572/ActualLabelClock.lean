module
public import R572.ActualThresholdConstruction
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def positiveSet {n:ℕ} (x:Cube n) : Finset (Fin n) := Finset.univ.filter (fun i=>x i=true)
theorem positiveSet_card {n:ℕ} (x:Cube n) : (positiveSet x).card=weight x := rfl
theorem positiveSet_subset {n:ℕ} {x y:Cube n} (h:x ≤ y) : positiveSet x⊆positiveSet y := by
  intro i hi
  have hx: x i=true := by simpa [positiveSet] using hi
  have hy:=h i
  rw [hx] at hy
  have hy':y i=true := by cases h':y i <;> simp_all <;> exact (by decide : ¬(true ≤ false)) hy
  simp [positiveSet,hy']
theorem positiveSet_injective {n:ℕ} : Function.Injective (@positiveSet n) := by
  intro x y h
  funext i
  have hh:i∈positiveSet x↔i∈positiveSet y := by rw [h]
  simp only [positiveSet,Finset.mem_filter,Finset.mem_univ,true_and] at hh
  cases hx:x i <;> cases hy:y i <;> simp_all
theorem weight_strictMono {n:ℕ} : StrictMono (@weight n) := by
  intro x y h
  have hs:positiveSet x⊂positiveSet y := Finset.ssubset_iff_subset_ne.mpr ⟨positiveSet_subset h.le,(fun H=>h.ne (positiveSet_injective H))⟩
  exact Finset.card_lt_card hs

abbrev LabelBit (n:ℕ):=Finset (Fin n)×Fin (n+1)
abbrev LabelSample (n:ℕ):=LabelBit n → Bool
def clockPrefix (n r:ℕ) : Finset (Fin (n+1)) := Finset.univ.filter (fun j=>j.val ≤ r)
def hazard (τ:ℕ → ℝ) (j:ℕ) : ℝ := τ j-(if j=0 then 0 else τ (j-1))
def clockHazard {n:ℕ} (τ:ℕ → ℝ) (q:LabelBit n) : ℝ := hazard τ q.2.val
def labelWeight {n:ℕ} (τ:ℕ → ℝ) : LabelSample n → ℝ :=
  productWeight fun q=>bitWeight (1-Real.exp (-clockHazard τ q))
def eligibleLabels {n:ℕ} (K:ℕ) (x:Cube n) : Finset (Finset (Fin n)) := (positiveSet x).powersetCard K
def avoidanceSet {n:ℕ} (K:ℕ) (x:Cube n) (j:ℕ) : Finset (LabelBit n) :=
  (eligibleLabels K x).product (clockPrefix n j)

theorem hazard_nonneg {τ:ℕ → ℝ} (hmono:Monotone τ) (hnonneg:∀ j,0 ≤ τ j) (j:ℕ) : 0 ≤ hazard τ j := by
  unfold hazard;split_ifs with h
  · linarith [hnonneg j]
  · exact sub_nonneg.mpr (hmono (Nat.sub_le j 1))

theorem sum_hazard_range (τ:ℕ → ℝ) (r:ℕ) :
    ∑ j∈Finset.range (r+1),hazard τ j=τ r := by
  induction r with
  | zero=>simp [hazard]
  | succ r ih=>rw [Finset.sum_range_succ,ih];simp [hazard] <;> ring

theorem sum_clockPrefix_hazard {n r:ℕ} (hr:r ≤ n) (τ:ℕ → ℝ) :
    (∑ i∈clockPrefix n r,hazard τ i.val)=τ r := by
  rw [←sum_hazard_range τ r]
  refine Finset.sum_bij (fun i _=>i.val) ?_ ?_ ?_ ?_
  · intro i hi;simp [clockPrefix] at hi ⊢;omega
  · intro i hi j hj h;exact Fin.ext h
  · intro j hj
    have hJ:j < r+1:=Finset.mem_range.mp hj
    refine ⟨⟨j,by omega⟩,?_,rfl⟩;simp [clockPrefix] <;> omega
  · simp

theorem labelWeight_probability {n:ℕ} (τ:ℕ → ℝ) (hM:Monotone τ) (hP:∀ j,0 ≤ τ j) :
    probabilityWeight (labelWeight (n:=n) τ) := by
  unfold labelWeight
  apply productWeight_probability
  intro q;apply bitWeight_probability
  have h:=hazard_nonneg hM hP q.2.val
  have he:Real.exp (-clockHazard τ q) ≤ 1 := by
    rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (by unfold clockHazard;linarith)
  exact ⟨by linarith,by linarith [Real.exp_nonneg (-clockHazard τ q)]⟩

theorem avoidanceSet_mass {n K j:ℕ} (x:Cube n) (hj:j ≤ n) (τ:ℕ → ℝ) :
    ∑ q∈avoidanceSet K x j,clockHazard τ q=labelMass K (weight x)*τ j := by
  change (∑ q∈eligibleLabels K x ×ˢ clockPrefix n j,hazard τ q.2.val)=_
  rw [Finset.sum_product]
  simp_rw [sum_clockPrefix_hazard hj,Finset.sum_const,nsmul_eq_mul,eligibleLabels,Finset.card_powersetCard,positiveSet_card,labelMass]

theorem label_avoidance_mean {n K j:ℕ} (x:Cube n) (hj:j ≤ n) (τ:ℕ → ℝ)
    (hM:Monotone τ) (hP:∀ r,0 ≤ τ r) :
    finiteExpectation (labelWeight τ) (avoidance (avoidanceSet K x j))=
      Real.exp (-(labelMass K (weight x)*τ j)) := by
  unfold labelWeight
  rw [exp_avoidance (clockHazard τ) (fun q=>hazard_nonneg hM hP q.2.val),avoidanceSet_mass x hj τ]

theorem avoidanceSet_mono {n K a b:ℕ} {x y:Cube n} (hxy:x ≤ y) (hab:a ≤ b) :
    avoidanceSet K x a⊆avoidanceSet K y b := by
  intro v hv
  have hv' := Finset.mem_product.mp hv
  apply Finset.mem_product.mpr
  refine ⟨?_,?_⟩
  · have H:=Finset.mem_powersetCard.mp hv'.1
    exact Finset.mem_powersetCard.mpr ⟨H.1.trans (positiveSet_subset hxy),H.2⟩
  · simp [clockPrefix] at hv' ⊢
    exact hv'.2.trans hab

theorem avoidance_mono_reverse {ι:Type*} {A B:Finset ι} (h:A⊆B) (ω:ι → Bool) :
    avoidance B ω ≤ avoidance A ω := by
  unfold avoidance
  by_cases H:∀ i∈B,ω i=false
  · rw [if_pos H,if_pos (fun i hi=>H i (h hi))]
  · rw [if_neg H];split_ifs <;> norm_num

theorem avoidance_values {ι:Type*} (A:Finset ι) (ω:ι → Bool) :
    avoidance A ω=0∨avoidance A ω=1 := by unfold avoidance;split_ifs <;> simp

theorem label_common_mass {n K a b:ℕ} (x y:Cube n) (hb:b ≤ n) (τ:ℕ → ℝ)
    (hM:Monotone τ) (hP:∀ j,0 ≤ τ j) :
    ∑ q∈avoidanceSet K x a∩avoidanceSet K y b,clockHazard τ q  ≤ 
      (((positiveSet x∩positiveSet y).card.choose K:ℕ):ℝ)*τ b := by
  let C := (positiveSet x∩positiveSet y).powersetCard K
  have hSub : avoidanceSet K x a∩avoidanceSet K y b⊆C.product (clockPrefix n b) := by
    intro q hq
    have H1:=Finset.mem_product.mp (Finset.mem_inter.mp hq).1
    have H2:=Finset.mem_product.mp (Finset.mem_inter.mp hq).2
    have hx:=Finset.mem_powersetCard.mp H1.1
    have hy:=Finset.mem_powersetCard.mp H2.1
    exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_inter hx.1 hy.1,hx.2⟩,H2.2⟩
  calc _ ≤ ∑ q∈C.product (clockPrefix n b),clockHazard τ q :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub fun q _ _=>hazard_nonneg hM hP q.2.val
    _=_ := by
      change (∑ q∈C ×ˢ clockPrefix n b,hazard τ q.2.val)=_
      rw [Finset.sum_product]
      simp_rw [sum_clockPrefix_hazard hb,Finset.sum_const,nsmul_eq_mul]
      simp [C,Finset.card_powersetCard]

theorem label_avoidance_cov {n K a b:ℕ} (x y:Cube n) (hb:b ≤ n) (τ:ℕ → ℝ) (hM:Monotone τ) (hP:∀ j,0 ≤ τ j) :
    0 ≤ covariance (labelWeight τ) (avoidance (avoidanceSet K x a)) (avoidance (avoidanceSet K y b)) ∧
    covariance (labelWeight τ) (avoidance (avoidanceSet K x a)) (avoidance (avoidanceSet K y b))
       ≤ ((positiveSet x∩positiveSet y).card.choose K:ℝ)*τ b := by
  obtain ⟨h1,h2⟩:=exp_avoidance_cov_bound (clockHazard τ) (fun q=>hazard_nonneg hM hP q.2.val)
    (avoidanceSet K x a) (avoidanceSet K y b)
  exact ⟨h1,h2.trans (label_common_mass x y hb τ hM hP)⟩
end R572
