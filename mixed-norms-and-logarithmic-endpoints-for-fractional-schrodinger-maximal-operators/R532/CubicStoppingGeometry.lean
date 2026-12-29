module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section
namespace R532
open Set Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 6000000

/-- A genuine retained spatial interval with its constant rational
time. Its end points are included; overlaps at end points do not
contribute measure. -/
structure CubicParent where
  lo : ℝ
  hi : ℝ
  time : ℚ

def CubicParent.interval (p:CubicParent):Set ℝ:=Icc p.lo p.hi
def CubicParent.length (p:CubicParent):ℝ:=p.hi-p.lo

structure CubicPacketCell where
  parent:CubicParent
  index:ℕ

def CubicPacketCell.left (r trim:ℝ)(p:CubicPacketCell):ℝ:=p.parent.lo+trim+r*p.index
def CubicPacketCell.right (r trim:ℝ)(p:CubicPacketCell):ℝ:=p.parent.lo+trim+r*(p.index+1)
def CubicPacketCell.center (r trim:ℝ)(p:CubicPacketCell):ℝ:=p.left r trim+r/2
def CubicPacketCell.interval (r trim:ℝ)(p:CubicPacketCell):Set ℝ:=Icc (p.left r trim) (p.right r trim)
def CubicPacketCell.focusTime (p:CubicPacketCell):ℝ:=(p.parent.time:ℝ)
def CubicPacketCell.shiftedCenter (r trim v:ℝ)(p:CubicPacketCell):ℝ:=p.center r trim+v*p.focusTime

def cubicTileCount (r trim:ℝ)(p:CubicParent):ℕ:=⌊(p.length-2*trim)/r⌋₊
def cubicTileParent (r trim:ℝ)(p:CubicParent):Finset CubicPacketCell:=
  (Finset.range (cubicTileCount r trim p)).image (fun i=>⟨p,i⟩)
def cubicTileFamily (r trim:ℝ)(P:Finset CubicParent):Finset CubicPacketCell:=
  P.biUnion (cubicTileParent r trim)

theorem cubicTileParent_mem {r trim:ℝ}{p:CubicParent}{i:CubicPacketCell}:
    i ∈ cubicTileParent r trim p ↔ i.parent=p ∧ i.index<cubicTileCount r trim p:=by
  constructor
  · intro h;obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp h;exact ⟨rfl,Finset.mem_range.mp hj⟩
  · intro h;exact Finset.mem_image.mpr ⟨i.index,Finset.mem_range.mpr h.2,by cases i;cases h.1;rfl⟩

theorem cubicTileFamily_mem {r trim:ℝ}{P:Finset CubicParent}{i:CubicPacketCell}:
    i ∈ cubicTileFamily r trim P ↔ i.parent ∈ P ∧ i.index<cubicTileCount r trim i.parent:=by
  simp only [cubicTileFamily,Finset.mem_biUnion,cubicTileParent_mem]
  exact ⟨fun ⟨p,hp,he,hi⟩=>⟨he.symm ▸ hp,he.symm ▸ hi⟩,fun ⟨hp,hi⟩=>⟨i.parent,hp,rfl,hi⟩⟩

theorem cubicTile_count_upper {r trim:ℝ}(hr:0<r)(htrim:0 ≤ trim){p:CubicParent}
    (hp:0 ≤ p.length):
    (cubicTileCount r trim p:ℝ)*r ≤ p.length:=by
  unfold cubicTileCount
  by_cases h:0 ≤ (p.length-2*trim)/r
  · have H:((⌊(p.length-2*trim)/r⌋₊:ℕ):ℝ) ≤ (p.length-2*trim)/r:=Nat.floor_le h
    linarith [(le_div_iff₀ hr).mp H]
  · rw [Nat.floor_of_nonpos (le_of_not_ge h),Nat.cast_zero,zero_mul]; exact hp

theorem cubicTile_count_lower {r trim:ℝ}(hr:0<r)(p:CubicParent):
    p.length ≤ 2*trim+r*(cubicTileCount r trim p+1):=by
  have H:=Nat.lt_floor_add_one ((p.length-2*trim)/r)
  have H':p.length-2*trim < (cubicTileCount r trim p+1)*r:=(div_lt_iff₀ hr).mp H
  linarith

theorem cubicTileParent_geometry {r trim:ℝ}(hr:0<r)(htrim:0 ≤ trim){p:CubicParent}{i:CubicPacketCell}
    (hi:i ∈ cubicTileParent r trim p):
    p.lo+trim ≤ i.left r trim ∧ i.right r trim ≤ p.hi-trim ∧
    i.right r trim-i.left r trim=r ∧ i.center r trim=(i.left r trim+i.right r trim)/2:=by
  obtain ⟨he,hk⟩:=cubicTileParent_mem.mp hi
  have hPos:0<cubicTileCount r trim p:=lt_of_le_of_lt (Nat.zero_le _) hk
  have hFloor:0 ≤ (p.length-2*trim)/r:=by
    by_contra! h
    have H: cubicTileCount r trim p=0:=Nat.floor_of_nonpos h.le
    omega
  have hUpper:=Nat.floor_le hFloor
  have hCast:((i.index:ℝ)+1) ≤ (cubicTileCount r trim p:ℝ):=by exact_mod_cast Nat.succ_le_of_lt hk
  have H:=mul_le_mul_of_nonneg_right (hCast.trans hUpper) hr.le
  have H':((p.length-2*trim)/r)*r=p.length-2*trim:=div_mul_cancel₀ _ hr.ne'
  rw [H'] at H
  unfold CubicPacketCell.center CubicPacketCell.left CubicPacketCell.right CubicParent.length at *
  rw [he]
  refine ⟨by linarith [mul_nonneg hr.le (Nat.cast_nonneg (α:=ℝ) i.index)],by linarith,by ring,by ring⟩

theorem cubicTileFamily_inside {r trim:ℝ}(hr:0<r)(htrim:0 ≤ trim)
    (P:Finset CubicParent)(i:CubicPacketCell)(hi:i ∈ cubicTileFamily r trim P):
    i.interval r trim⊆i.parent.interval:=by
  have hI:=cubicTileParent_geometry hr htrim (cubicTileParent_mem.mpr ⟨rfl,(cubicTileFamily_mem.mp hi).2⟩)
  intro x hx;exact ⟨by linarith [hx.1,hI.1],by linarith [hx.2,hI.2.1]⟩

theorem cubicTileCenter_order_sep {r trim:ℝ}(hr:0<r){i j:CubicPacketCell}
    (hP:i.parent=j.parent)(hIJ:i≠j):
    r ≤ |i.center r trim-j.center r trim|:=by
  have hNe:i.index≠j.index:=by intro h;apply hIJ;cases i;cases j;cases hP;cases h;rfl
  have hD:1 ≤ |(i.index:ℝ)-j.index|:=by
    rcases lt_or_gt_of_ne hNe with h|h
    · have H:((i.index:ℝ)+1) ≤ j.index:=by exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_of_nonpos (by linarith)];linarith
    · have H:((j.index:ℝ)+1) ≤ i.index:=by exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_of_nonneg (by linarith)];linarith
  have hE:i.center r trim-j.center r trim=r*((i.index:ℝ)-j.index):=by
    unfold CubicPacketCell.center CubicPacketCell.left;rw[hP];ring
  rw [hE,abs_mul,abs_of_pos hr]
  exact le_mul_of_one_le_right hr.le hD

/-- The stated cross-parent separation is exactly the trim of 10av
at each end, reduced by at most one av in the time shift. -/
theorem cubicTile_shifted_geometry {r a v B:ℝ}(hr:0<r)(ha:0<a)(hv:0<v)(hrv:r ≤ 19*a*v)
    (P:Finset CubicParent)
    (hP:∀p ∈ P,-B ≤ p.lo ∧ p.lo ≤ p.hi ∧ p.hi ≤ B ∧ a < (p.time:ℝ) ∧ (p.time:ℝ) < 2*a)
    (hOrder:∀p ∈ P,∀q ∈ P,p≠q → p.hi ≤ q.lo ∨ q.hi ≤ p.lo):
    let trim:=10*a*v
    let Q:=cubicTileFamily r trim P
    (∀i ∈ Q,i.shiftedCenter r trim v ∈ i.parent.interval∧i.shiftedCenter r trim v ∈ Icc (-B) B)∧
    (∀i ∈ Q,∀j ∈ Q,i≠j →
      r ≤ |i.shiftedCenter r trim v-j.shiftedCenter r trim v| ∧
      (i.parent=j.parent → i.focusTime=j.focusTime ∧ r ≤ |i.center r trim-j.center r trim|) ∧
      (i.parent≠j.parent → 19*a*v ≤ |i.shiftedCenter r trim v-j.shiftedCenter r trim v|)):=by
  intro trim Q
  have htrim:0 ≤ trim:=by unfold trim;positivity
  have hGeom:∀i ∈ Q,i.parent.lo+trim+r/2 ≤ i.center r trim ∧
      i.center r trim ≤ i.parent.hi-trim-r/2:=by
    intro i hi
    have H:=cubicTileParent_geometry hr htrim (cubicTileParent_mem.mpr ⟨rfl,(cubicTileFamily_mem.mp hi).2⟩)
    rw [H.2.2.2]
    constructor <;> linarith [H.1,H.2.1,H.2.2.1]
  have hTime:∀i ∈ Q,a < i.focusTime∧i.focusTime < 2*a:=fun i hi=>(hP i.parent (cubicTileFamily_mem.mp hi).1).2.2.2
  have hShift:∀i ∈ Q,a*v ≤ v*i.focusTime∧v*i.focusTime ≤ 2*a*v:=by
    intro i hi
    exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left (hTime i hi).1.le hv.le],
      by nlinarith only [mul_le_mul_of_nonneg_left (hTime i hi).2.le hv.le]⟩
  have hInside:∀i ∈ Q,i.shiftedCenter r trim v ∈ i.parent.interval:=by
    intro i hi
    obtain ⟨hl,hu⟩:=hGeom i hi
    obtain ⟨htl,htu⟩:=hShift i hi
    unfold CubicPacketCell.shiftedCenter CubicParent.interval
    unfold trim at hl hu
    exact ⟨by nlinarith [mul_nonneg ha.le hv.le],by nlinarith [mul_nonneg ha.le hv.le]⟩
  refine ⟨fun i hi=>⟨hInside i hi,⟨(hP _ (cubicTileFamily_mem.mp hi).1).1.trans (hInside i hi).1,
    (hInside i hi).2.trans (hP _ (cubicTileFamily_mem.mp hi).1).2.2.1⟩⟩,?_⟩
  intro i hi j hj hij
  have hSame:i.parent=j.parent → i.focusTime=j.focusTime∧r ≤ |i.center r trim-j.center r trim|:=fun h=>⟨by unfold CubicPacketCell.focusTime;rw[h],cubicTileCenter_order_sep hr h hij⟩
  have hDiff:i.parent≠j.parent → 19*a*v ≤ |i.shiftedCenter r trim v-j.shiftedCenter r trim v|:=by
    intro h
    have hOrd:=hOrder i.parent (cubicTileFamily_mem.mp hi).1 j.parent (cubicTileFamily_mem.mp hj).1 h
    obtain ⟨hil,hiu⟩:=hGeom i hi
    obtain ⟨hjl,hju⟩:=hGeom j hj
    obtain ⟨hitl,hitu⟩:=hShift i hi
    obtain ⟨hjtl,hjtu⟩:=hShift j hj
    unfold CubicPacketCell.shiftedCenter
    unfold trim at hil hiu hjl hju
    change 19*a*v ≤ |i.center r (10*a*v)+v*i.focusTime-(j.center r (10*a*v)+v*j.focusTime)|
    rcases hOrd with h|h
    · have H:i.center r (10*a*v)+v*i.focusTime ≤ j.center r (10*a*v)+v*j.focusTime:=by nlinarith [mul_nonneg ha.le hv.le]
      rw [abs_of_nonpos (sub_nonpos.mpr H)]
      nlinarith
    · have H:j.center r (10*a*v)+v*j.focusTime ≤ i.center r (10*a*v)+v*i.focusTime:=by nlinarith [mul_nonneg ha.le hv.le]
      rw [abs_of_nonneg (sub_nonneg.mpr H)]
      nlinarith
  refine ⟨?_,hSame,hDiff⟩
  by_cases h:i.parent=j.parent
  · obtain ⟨ht,hs⟩:=hSame h
    unfold CubicPacketCell.shiftedCenter
    rw [ht,add_sub_add_right_eq_sub]
    exact hs
  · exact hrv.trans (hDiff h)

end
end R532
