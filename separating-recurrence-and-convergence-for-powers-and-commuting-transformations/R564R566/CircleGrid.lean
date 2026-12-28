module
public import R564R566.PollardCount
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal Pointwise
open Set MeasureTheory Finset

namespace PTZ.R564R566

def gridCell {p : ℕ} (a : ZMod p) : Set ℝ := Ico (a.val/(p:ℝ)) ((a.val+1)/(p:ℝ))

theorem gridCell_measurable {p : ℕ} (a : ZMod p) : MeasurableSet (gridCell a) := measurableSet_Ico

theorem gridCell_subset {p : ℕ} [NeZero p] (a : ZMod p) :
    gridCell a ⊆ Ico (0:ℝ) 1 := by
  intro x hx
  have hp : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  have h1 : (a.val+1 : ℝ)≤p := by exact_mod_cast (Nat.succ_le_of_lt a.val_lt)
  exact ⟨(by positivity : (0:ℝ)≤a.val/(p:ℝ)).trans hx.1,
    hx.2.trans_le ((div_le_one hp).mpr h1)⟩

theorem gridCell_measure {p : ℕ} [NeZero p] (a : ZMod p) :
    volume (gridCell a) = ENNReal.ofReal (1/(p:ℝ)) := by
  rw [gridCell,Real.volume_Ico]
  congr 1; ring

theorem gridCell_cover {p : ℕ} [NeZero p] {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    ∃ a : ZMod p, x∈gridCell a := by
  let m := ⌊(p:ℝ)*x⌋₊
  have hp : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  have hn : 0≤(p:ℝ)*x := mul_nonneg hp.le hx.1
  have hm : m<p := by
    apply (Nat.floor_lt hn).mpr
    nlinarith [mul_lt_mul_of_pos_left hx.2 hp]
  let a : ZMod p := m
  have ha : a.val=m := ZMod.val_natCast_of_lt hm
  refine ⟨a,?_⟩
  change a.val/(p:ℝ)≤x ∧ x<(a.val+1)/(p:ℝ)
  rw [ha]
  exact ⟨(div_le_iff₀ hp).mpr (by simpa [m,mul_comm] using Nat.floor_le hn),
    (lt_div_iff₀ hp).mpr (by simpa [m,mul_comm] using Nat.lt_floor_add_one ((p:ℝ)*x))⟩

theorem circle_coe_dist_le (x y : ℝ) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) ≤ |x-y| := by
  rw [dist_eq_norm,←AddCircle.coe_sub]
  exact (QuotientAddGroup.norm_mk_le_norm : ‖((x-y:ℝ):UnitAddCircle)‖≤‖x-y‖)

theorem gridCell_dist {p : ℕ} [NeZero p] {a : ZMod p} {x : ℝ} (hx : x∈gridCell a) :
    dist (ZMod.toAddCircle a) (x : UnitAddCircle)<1/(p:ℝ) := by
  rw [ZMod.toAddCircle_apply]
  refine (circle_coe_dist_le _ _).trans_lt ?_
  rw [abs_of_nonpos (sub_nonpos.mpr hx.1)]
  have hh := hx.2
  change x<(a.val+1)/(p:ℝ) at hh
  rw [add_div] at hh
  linarith

theorem circle_grid_approx {p : ℕ} [NeZero p] (ξ : UnitAddCircle) :
    ∃ a : ZMod p,dist (ZMod.toAddCircle a) ξ < 1/(p:ℝ) := by
  let y := AddCircle.equivIco (1:ℝ) 0 ξ
  have hy : (y.val:ℝ)∈Ico (0:ℝ) 1 := by simpa using y.property
  obtain ⟨a,ha⟩ := gridCell_cover (p:=p) hy
  refine ⟨a,?_⟩
  have h := gridCell_dist ha
  simpa [y,AddCircle.coe_equivIco] using h

def gridNear (p : ℕ) [NeZero p] (K : Set UnitAddCircle) (r : ℝ) : Finset (ZMod p) := by
  classical
  exact univ.filter fun a=>∃ x∈K,dist (ZMod.toAddCircle a) x < r

def gridPairs {p : ℕ} [NeZero p] (A B C : Finset (ZMod p)) : Finset (ZMod p × ZMod p) :=
  univ.filter fun z=>z.1∈A ∧ z.2∈B ∧ -(z.1+z.2)∈C

theorem gridPairs_card {p : ℕ} [Fact p.Prime] (A B C : Finset (ZMod p)) :
    (gridPairs A B C).card =
      ∑ x : ZMod p, ∑ y : ZMod p, (countIndicator A x * countIndicator B y * countIndicator C (-x-y)) := by
  classical
  rw [show (gridPairs A B C).card = ∑ z∈gridPairs A B C,(1:ℕ) by simp]
  unfold gridPairs
  rw [sum_filter]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  simp only [countIndicator]
  rw [show -(x+y)=-x-y by abel]
  split_ifs <;> simp_all

end PTZ.R564R566
