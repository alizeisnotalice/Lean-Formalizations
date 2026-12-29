module
public import R532.ActualCFJLZSelectionFinal

@[expose] public section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset
open scoped Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 2000000

/-- Same L-adic geometry as the actual d=3/2 branch, independently
replayed here for all β and arbitrary physical center masses. -/
structure BetaFrequencyTree where
  branching:ℕ
  branching_ge:2 ≤ branching
  depth:ℕ

def BetaFrequencyTree.H (T:BetaFrequencyTree):ℝ:=(T.branching:ℝ)^T.depth

def BetaFrequencyTree.scale (T:BetaFrequencyTree)(r:ℕ):ℝ:=(T.branching:ℝ)^(T.depth-r)

def BetaFrequencyTree.nodeCount (T:BetaFrequencyTree)(r:ℕ):ℕ:=T.branching^(T.depth-r)

def BetaFrequencyTree.left (T:BetaFrequencyTree)(r k:ℕ):ℝ:= -2+4*(k:ℝ)/T.scale r

def BetaFrequencyTree.right (T:BetaFrequencyTree)(r k:ℕ):ℝ:= -2+4*((k:ℝ)+1)/T.scale r

def BetaFrequencyTree.center (T:BetaFrequencyTree)(r k:ℕ):ℝ:= -2+(4*(k:ℝ)+2)/T.scale r

def BetaFrequencyTree.interval (T:BetaFrequencyTree)(r k:ℕ):Set ℝ:=Ico (T.left r k) (T.right r k)

def BetaFrequencyTree.child (T:BetaFrequencyTree)(k j:ℕ):ℕ:=T.branching*k+j

def BetaFrequencyTree.block (T:BetaFrequencyTree)(r k:ℕ):Set ℕ:=Set.Ico (k*T.branching^r) ((k+1)*T.branching^r)

theorem BetaFrequencyTree.branching_pos (T:BetaFrequencyTree):0 < (T.branching:ℝ):=by exact_mod_cast (show 0<T.branching by have := T.branching_ge; omega)

theorem BetaFrequencyTree.branching_one_le (T:BetaFrequencyTree):1 ≤ (T.branching:ℝ):=by exact_mod_cast (show 1≤T.branching by have := T.branching_ge; omega)

theorem BetaFrequencyTree.scale_pos (T:BetaFrequencyTree)(r:ℕ):0 < T.scale r:=pow_pos T.branching_pos _

theorem BetaFrequencyTree.scale_one_le (T:BetaFrequencyTree)(r:ℕ):1 ≤ T.scale r:=one_le_pow₀ T.branching_one_le

theorem BetaFrequencyTree.H_pos (T:BetaFrequencyTree):0 < T.H:=pow_pos T.branching_pos _

theorem BetaFrequencyTree.scale_le_H (T:BetaFrequencyTree)(r:ℕ):T.scale r ≤ T.H:=pow_le_pow_right₀ T.branching_one_le (Nat.sub_le _ _)

@[simp] theorem BetaFrequencyTree.scale_zero (T:BetaFrequencyTree):T.scale 0=T.H:=by simp [BetaFrequencyTree.scale,BetaFrequencyTree.H]

theorem BetaFrequencyTree.scale_mul (T:BetaFrequencyTree){r:ℕ}(hr:r≤T.depth):
    T.scale r*(T.branching:ℝ)^r=T.H:=by
  rw [BetaFrequencyTree.scale,BetaFrequencyTree.H,←pow_add,Nat.sub_add_cancel hr]

theorem BetaFrequencyTree.scale_child (T:BetaFrequencyTree){r:ℕ}(hr:r+1≤T.depth):
    T.scale r=T.scale (r+1)*(T.branching:ℝ):=by
  unfold BetaFrequencyTree.scale
  rw [←pow_succ,show T.depth-r=T.depth-(r+1)+1 by omega]

theorem BetaFrequencyTree.nodeCount_child (T:BetaFrequencyTree){r:ℕ}(hr:r+1≤T.depth):
    T.nodeCount r=T.nodeCount (r+1)*T.branching:=by
  unfold BetaFrequencyTree.nodeCount
  rw [←pow_succ,show T.depth-r=T.depth-(r+1)+1 by omega]

theorem BetaFrequencyTree.child_valid (T:BetaFrequencyTree){r k j:ℕ}(hr:r+1≤T.depth)
    (hk:k<T.nodeCount (r+1))(hj:j<T.branching):
    T.child k j<T.nodeCount r:=by
  rw [T.nodeCount_child hr]
  unfold BetaFrequencyTree.child
  have hh:=Nat.mul_le_mul_left T.branching (show k+1≤T.nodeCount (r+1) by omega)
  rw [Nat.mul_comm (T.nodeCount (r+1))]
  rw [Nat.mul_add, Nat.mul_one] at hh
  omega

theorem BetaFrequencyTree.child_interval (T:BetaFrequencyTree){r k j:ℕ}(hr:r+1≤T.depth)(hj:j<T.branching):
    T.interval r (T.child k j) ⊆ T.interval (r+1) k:=by
  intro x hx
  rcases hx with ⟨hlo,hhi⟩
  have hA:=T.scale_pos (r+1)
  have hB:=T.branching_pos
  have hj':(j:ℝ)+1 ≤ T.branching:=by exact_mod_cast (show j+1≤T.branching by omega)
  unfold BetaFrequencyTree.left BetaFrequencyTree.right BetaFrequencyTree.child at *
  rw [T.scale_child hr] at hlo hhi
  push_cast at hlo hhi
  change _ ≤ x ∧ x < _
  simp only [BetaFrequencyTree.left, BetaFrequencyTree.right]
  constructor
  · have he:4*(k:ℝ)/T.scale (r+1) ≤ 4*((T.branching:ℝ)*k+j)/(T.scale (r+1)*T.branching):=by
      rw [le_div_iff₀ (mul_pos hA hB)]
      field_simp [hA.ne']; nlinarith [Nat.cast_nonneg (α:=ℝ) j]
    linarith
  · have he:4*((T.branching:ℝ)*k+j+1)/(T.scale (r+1)*T.branching) ≤ 4*((k:ℝ)+1)/T.scale (r+1):=by
      rw [div_le_iff₀ (mul_pos hA hB)]
      field_simp [hA.ne']; nlinarith
    linarith

theorem BetaFrequencyTree.center_mem_interval (T:BetaFrequencyTree)(r k:ℕ):
    T.center r k∈T.interval r k:=by
  unfold BetaFrequencyTree.center BetaFrequencyTree.interval BetaFrequencyTree.left BetaFrequencyTree.right
  refine ⟨?_,?_⟩ <;> have hA:=T.scale_pos r
  · have hh:=div_le_div_of_nonneg_right (show 4*(k:ℝ) ≤ 4*(k:ℝ)+2 by linarith) hA.le
    linarith
  · have hh:=div_lt_div_of_pos_right (show 4*(k:ℝ)+2 < 4*((k:ℝ)+1) by linarith) hA
    linarith

theorem BetaFrequencyTree.interval_center_dist (T:BetaFrequencyTree){r k:ℕ}{x:ℝ}(hx:x∈T.interval r k):
    |x-T.center r k| ≤ 2/T.scale r:=by
  rcases hx with ⟨hlo,hhi⟩
  unfold BetaFrequencyTree.left BetaFrequencyTree.right BetaFrequencyTree.center at *
  have he:(4*(k:ℝ)+2)/T.scale r=4*(k:ℝ)/T.scale r+2/T.scale r:=by ring
  have he':4*((k:ℝ)+1)/T.scale r=4*(k:ℝ)/T.scale r+4/T.scale r:=by ring
  rw [he]
  rw [he'] at hhi
  apply abs_le.mpr
  constructor <;> linarith [show 4/T.scale r=2/T.scale r+2/T.scale r by ring]

theorem BetaFrequencyTree.center_child_dist (T:BetaFrequencyTree){r k j:ℕ}(hr:r+1≤T.depth)(hj:j<T.branching):
    |T.center r (T.child k j)-T.center (r+1) k| ≤ 2/T.scale (r+1):=
  T.interval_center_dist (T.child_interval hr hj (T.center_mem_interval _ _))

theorem BetaFrequencyTree.center_child_spacing (T:BetaFrequencyTree){r k i j:ℕ}(hr:r+1≤T.depth)(hij:i≠j):
    4/(T.scale (r+1)*(T.branching:ℝ)) ≤ |T.center r (T.child k i)-T.center r (T.child k j)|:=by
  have hA:=T.scale_pos r
  unfold BetaFrequencyTree.center BetaFrequencyTree.child
  push_cast
  rw [show -2+(4*((T.branching:ℝ)*k+i)+2)/T.scale r-(-2+(4*((T.branching:ℝ)*k+j)+2)/T.scale r)=
      (4/T.scale r)*((i:ℝ)-j) by ring,abs_mul,abs_of_nonneg (by positivity)]
  have hdist:1 ≤ |(i:ℝ)-j|:=by
    rcases lt_or_gt_of_ne hij with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h.le))]
      have hh:(i:ℝ)+1 ≤ j :=by exact_mod_cast (show i+1 ≤ j by omega)
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))]
      have hh:(j:ℝ)+1 ≤ i :=by exact_mod_cast (show j+1 ≤ i by omega)
      linarith
  rw [←T.scale_child hr]
  nlinarith [mul_le_mul_of_nonneg_left hdist (show 0 ≤ 4/T.scale r by positivity)]

theorem BetaFrequencyTree.interval_bound (T:BetaFrequencyTree){r k:ℕ}(hk:k<T.nodeCount r){x:ℝ}(hx:x∈T.interval r k):
    |x|≤2:=by
  have hA:=T.scale_pos r
  have hk':(k:ℝ)+1 ≤ T.scale r:=by
    unfold BetaFrequencyTree.scale
    have hh : k+1 ≤ T.branching^(T.depth-r) := by simpa only [BetaFrequencyTree.nodeCount] using (Nat.succ_le_of_lt hk)
    exact_mod_cast hh
  rcases hx with ⟨hlo,hhi⟩
  unfold BetaFrequencyTree.left BetaFrequencyTree.right at *
  have h₀:0 ≤ 4*(k:ℝ)/T.scale r:=by positivity
  have h₁:4*((k:ℝ)+1)/T.scale r≤4:=(div_le_iff₀ hA).2 (by linarith)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem BetaFrequencyTree.center_bound (T:BetaFrequencyTree){r k:ℕ}(hk:k<T.nodeCount r):
    |T.center r k|≤2:=T.interval_bound hk (T.center_mem_interval _ _)

theorem BetaFrequencyTree.block_child_subset (T:BetaFrequencyTree)(r k j:ℕ)(hj:j<T.branching):
    T.block r (T.child k j)⊆T.block (r+1) k:=by
  intro a ha
  change _ ≤ a ∧ a < _ at ha
  rcases ha with ⟨hlo,hhi⟩
  unfold BetaFrequencyTree.child at *
  rw [BetaFrequencyTree.block,pow_succ]
  constructor <;> nlinarith [Nat.zero_le (j * T.branching^r),
    Nat.mul_le_mul_right (T.branching^r) (show j+1≤T.branching by omega)]

theorem BetaFrequencyTree.leaf_in_block_interval (T:BetaFrequencyTree){r k j:ℕ}(hr:r≤T.depth)
    (hj:j∈T.block r k){ν:ℝ}(hν:ν∈T.interval 0 j):ν∈T.interval r k:=by
  have hAr:=T.scale_pos r
  have hHp:=T.H_pos
  have hH:=T.scale_mul hr
  change _ ≤ j ∧ j < _ at hj
  rcases hj with ⟨hlo,hhi⟩
  rcases hν with ⟨hnlo,hnhi⟩
  have hlo':(k:ℝ)*(T.branching:ℝ)^r ≤ j:=by exact_mod_cast hlo
  have hhi':(j:ℝ)+1≤((k:ℝ)+1)*(T.branching:ℝ)^r:=by exact_mod_cast (Nat.succ_le_of_lt hhi)
  unfold BetaFrequencyTree.left BetaFrequencyTree.right at *
  rw [T.scale_zero] at hnlo hnhi
  change _ ≤ ν ∧ ν < _
  simp only [BetaFrequencyTree.left, BetaFrequencyTree.right]
  constructor
  · have he:4*(k:ℝ)/T.scale r ≤ 4*(j:ℝ)/T.H:=by
      apply (div_le_div_iff₀ hAr hHp).2
      rw [←hH]
      nlinarith [mul_le_mul_of_nonneg_right hlo' hAr.le]
    linarith
  · have he:4*((j:ℝ)+1)/T.H ≤ 4*((k:ℝ)+1)/T.scale r:=by
      apply (div_le_div_iff₀ hHp hAr).2
      rw [←hH]
      nlinarith [mul_le_mul_of_nonneg_right hhi' hAr.le]
    linarith

end
end R532.CFJLZSelection
