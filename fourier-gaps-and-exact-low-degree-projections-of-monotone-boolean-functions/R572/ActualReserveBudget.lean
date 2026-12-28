module
public import R572.ActualReservePairGeometry
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def reserveStepFactor (n d:ℕ):ℕ := 1+4^d*(lowIndex n d).card
def reserveBudget (n d k:ℕ):ℕ := (lowIndex n d).card*(reserveStepFactor n d)^k
def reserveCopies (n d:ℕ):ℕ := reserveBudget n d d

abbrev ReserveOperation (n d:ℕ):Type := ↥(lowIndex n d)×Bool×Fin (reserveCopies n d)
def reserveMonomial {n d:ℕ} (op:ReserveOperation n d):Finset (Fin n):=op.1.val
def reservePolarity {n d:ℕ} (op:ReserveOperation n d):Bool:=op.2.1
def reserveDegree {n d:ℕ} (op:ReserveOperation n d):ℕ:=(reserveMonomial op).card
abbrev ReserveDirection (n d:ℕ):Type := Σ op:ReserveOperation n d,Cube (reserveDegree op)
abbrev ReservePoint (n d:ℕ):Type := Σ op:ReserveOperation n d,Cube (reserveDegree op)×Cube (reserveDegree op)

theorem reserveDegree_le {n d:ℕ} (op:ReserveOperation n d) : reserveDegree op≤d :=
  (Finset.mem_filter.mp op.1.property).2
theorem lowIndex_card_pos (n d:ℕ):0<(lowIndex n d).card :=
  Finset.card_pos.mpr ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩⟩
theorem reserveBudget_pos (n d k:ℕ):0<reserveBudget n d k := by
  unfold reserveBudget reserveStepFactor
  exact Nat.mul_pos (lowIndex_card_pos n d) (pow_pos (by omega) _)
theorem reserveBudget_mono {n d k l:ℕ} (h:k≤l):reserveBudget n d k≤reserveBudget n d l := by
  unfold reserveBudget reserveStepFactor
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
theorem reserveBudget_succ (n d k:ℕ):
    reserveBudget n d (k+1)=reserveBudget n d k+4^d*(lowIndex n d).card*reserveBudget n d k := by
  unfold reserveBudget reserveStepFactor
  rw [pow_succ]
  ring
theorem reserveDegree_nonempty (n d:ℕ) : Nonempty (ReserveOperation n d) := by
  have h:0<reserveCopies n d:=reserveBudget_pos _ _ _
  refine ⟨⟨⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩⟩,true,⟨0,h⟩⟩⟩
theorem reservePoint_nonempty (n d:ℕ):Nonempty (ReservePoint n d) := by
  obtain ⟨op⟩:=reserveDegree_nonempty n d
  exact ⟨⟨op,fun _=>false,fun _=>false⟩⟩

theorem reserve_lowIndex_bound {n d:ℕ} (hd:d≤n) :
    (lowIndex n d).card≤(n+1)^(d+1) := by
  have h:=(lowIndex_card_bound n d).trans (Nat.mul_le_mul_right ((n+1)^d) (by omega:d+1≤n+1))
  simpa [pow_succ,mul_comm] using h

theorem reserveCopy_bound {n d:ℕ} (hn:4≤n) (hd:1≤d) (hdn:d≤n) :
    reserveCopies n d≤(n+1)^(7*d^2) := by
  have hM:=reserve_lowIndex_bound hdn
  have h4:4^d≤(n+1)^d:=Nat.pow_le_pow_left (by omega) _
  have hA:4^d*(lowIndex n d).card≤(n+1)^(2*d+1) := by
    have h:=Nat.mul_le_mul h4 hM
    rw [←pow_add] at h
    convert h using 2 <;> omega
  have hB:reserveStepFactor n d≤(n+1)^(2*d+2) := by
    unfold reserveStepFactor
    rw [show 2*d+2=(2*d+1)+1 by omega,pow_succ]
    have hPos:1≤(n+1)^(2*d+1):=Nat.one_le_pow _ _ (by omega)
    have hF:=Nat.mul_le_mul_left ((n+1)^(2*d+1)) (by omega:2≤n+1)
    omega
  have hPow:=Nat.pow_le_pow_left hB d
  unfold reserveCopies reserveBudget
  have h:=Nat.mul_le_mul hM hPow
  rw [←pow_mul,←pow_add] at h
  apply h.trans
  apply Nat.pow_le_pow_right (by omega)
  have hh: d≤d^2:=by nlinarith
  nlinarith

theorem reserveDirection_card_bound {n d:ℕ} (hn:4≤n) (hd:1≤d) (hdn:d≤n) :
    Fintype.card (ReserveDirection n d)≤(n+1)^(12*d^2) := by
  have hOp:Fintype.card (ReserveOperation n d)≤(n+1)^(10*d^2) := by
    have hM:=reserve_lowIndex_bound hdn
    have hC:=reserveCopy_bound hn hd hdn
    change (Fintype.card (↥(lowIndex n d)×Bool×Fin (reserveCopies n d)))≤_
    simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Fintype.card_fin]
    have h:=Nat.mul_le_mul hM (Nat.mul_le_mul (by omega:2≤n+1) hC)
    rw [←pow_succ',←pow_add] at h
    apply h.trans
    apply Nat.pow_le_pow_right (by omega)
    nlinarith
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ op:ReserveOperation n d,(n+1)^d := by
      apply Finset.sum_le_sum;intro op _
      simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
      exact (Nat.pow_le_pow_left (by omega : 2≤n+1) _).trans (Nat.pow_le_pow_right (by omega) (reserveDegree_le op))
    _ = Fintype.card (ReserveOperation n d)*(n+1)^d := by simp
    _ ≤ (n+1)^(10*d^2)*(n+1)^d := Nat.mul_le_mul_right _ hOp
    _ ≤ _ := by rw [←pow_add];exact Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem reservePoint_card_bound {n d:ℕ} (hn:4≤n) (hd:1≤d) (hdn:d≤n) :
    Fintype.card (ReservePoint n d)≤(n+1)^(14*d^2) := by
  have hDirection:=reserveDirection_card_bound hn hd hdn
  have hSum : Fintype.card (ReservePoint n d)≤Fintype.card (ReserveDirection n d)*(n+1)^d := by
    rw [Fintype.card_sigma,Fintype.card_sigma,Finset.sum_mul]
    apply Finset.sum_le_sum;intro op _
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega : 2≤n+1) _).trans (Nat.pow_le_pow_right (by omega) (reserveDegree_le op)))
  exact hSum.trans ((Nat.mul_le_mul_right _ hDirection).trans (by rw [←pow_add];exact Nat.pow_le_pow_right (by omega) (by nlinarith)))

theorem reserve_hamming_card_bound {n d:ℕ} (hd:1≤d) (hdn:6*d≤n) :
    (lowIndex (n/2) (6*d)).card≤(n+1)^(7*d^2) := by
  have h:=lowIndex_card_bound (n/2) (6*d)
  have hA:6*d+1≤n+1:=by omega
  have hB: (n/2+1)^(6*d)≤(n+1)^(6*d):=Nat.pow_le_pow_left (by omega) _
  have h1:=h.trans (Nat.mul_le_mul hA hB)
  rw [←pow_succ'] at h1
  exact h1.trans (Nat.pow_le_pow_right (by omega) (by nlinarith))

end R572
