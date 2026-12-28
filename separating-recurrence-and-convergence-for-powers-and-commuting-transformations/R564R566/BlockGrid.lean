module
public import R564R566.BlockEncoding
public import R564R566.SymbolicLimit
public import R564R566.CircleHexagon
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset Set MeasureTheory
namespace PTZ.R564R566

abbrev CircleBlockFunctions (m:ℕ→ℕ) := ∀j,(Fin (m j)→ℤ)→(Fin (m j)→ℤ)→UnitAddCircle
abbrev CircleBlockLabels (m:ℕ→ℕ) := ∀j,(Fin (m j)→ℤ)→UnitAddCircle

def blockExtract {m b:ℕ→ℕ} {P₀ N:ℕ} (v:RadixBox b P₀ (blockOffset m N)) (j:Fin N) : Fin (m j)→ℤ :=
  fun i=>(v.2 (blockSlot m N j i)).val

def finiteBlockDigits (m:ℕ→ℕ) (N:ℕ) (h:∀j,Fin (m j)→ℤ) : Fin (blockOffset m N)→ℤ :=
  fun i=>blockFlatten m N h i

theorem finiteBlockDigits_slot (m:ℕ→ℕ) (N:ℕ) (h:∀j,Fin (m j)→ℤ) (j:Fin N) (i:Fin (m j)) :
    finiteBlockDigits m N h (blockSlot m N j i)=h j i := by
  exact (blockFlatten_at m N h j i).trans (if_pos j.isLt)

theorem blockExtract_shift {m b H:ℕ→ℕ} {P₀ N:ℕ} (v:RadixBox b P₀ (blockOffset m N)) (hv:radixGood H v)
    (h:∀j,Fin (m j)→ℤ) (hh:∀i,|finiteBlockDigits m N h i|≤(H i:ℤ)) (j:Fin N) :
    blockExtract (shiftedBox H v hv (finiteBlockDigits m N h) hh) j = blockExtract v j+h j := by
  funext i
  change (((shiftedBox H v hv (finiteBlockDigits m N h) hh).2 (blockSlot m N j i)).val:ℤ) = _
  rw [shiftedBox_digit,finiteBlockDigits_slot]
  rfl

theorem finiteBlockDigits_code (m P:ℕ→ℕ) (N:ℕ) (h:∀j,Fin (m j)→ℤ) :
    (∑ i:Fin (blockOffset m N),(P i:ℤ)*finiteBlockDigits m N h i)=blockPrefixCode m P N h := by
  unfold blockPrefixCode
  rw [←blockFlatten_code]
  rw [radixEncode_eq_prefix P (blockFlatten m N h) (blockOffset m N) (blockFlatten_zero_above m N h)]
  exact Fin.sum_univ_eq_sum_range (fun i=>(P i:ℤ)*blockFlatten m N h i) (blockOffset m N)

def blockGridEquiv {b:ℕ→ℕ} {P₀ L:ℕ} (hP:0<P₀) (hb:∀i,0<b i) : RadixBox b P₀ L ≃ ZMod (radixPos b P₀ L) := by
  letI : NeZero (radixPos b P₀ L) := ⟨(radixPos_pos hP hb L).ne'⟩
  exact (radixBoxEquiv hP hb).trans (ZMod.finEquiv _).toEquiv

theorem finEquiv_natCast (n:ℕ) [NeZero n] (v:Fin n) : ZMod.finEquiv n v=(v.val:ZMod n) := by
  cases n with
  | zero=>exact Fin.elim0 v
  | succ n=>
    apply ZMod.val_injective (n+1)
    rw [ZMod.val_natCast_of_lt v.isLt]
    rfl

theorem blockGridEquiv_apply {b:ℕ→ℕ} {P₀ L:ℕ} (hP:0<P₀) (hb:∀i,0<b i) (v:RadixBox b P₀ L) :
    blockGridEquiv hP hb v=((radixBoxEncode hb v).val:ZMod (radixPos b P₀ L)) := by
  letI : NeZero (radixPos b P₀ L) := ⟨(radixPos_pos hP hb L).ne'⟩
  exact finEquiv_natCast _ _

theorem blockGrid_shift {m b H:ℕ→ℕ} {P₀ N:ℕ} (hP:0<P₀) (hb:∀i,0<b i)
    (x:ZMod (radixPos b P₀ (blockOffset m N))) (hx:radixGood H ((blockGridEquiv hP hb).symm x))
    (h:∀j,Fin (m j)→ℤ) (hh:∀i,|finiteBlockDigits m N h i|≤(H i:ℤ)) :
    (blockGridEquiv hP hb).symm (x+(blockPrefixCode m (radixPos b P₀) N h:ZMod (radixPos b P₀ (blockOffset m N)))) =
      shiftedBox H ((blockGridEquiv hP hb).symm x) hx (finiteBlockDigits m N h) hh := by
  apply (blockGridEquiv hP hb).injective
  rw [Equiv.apply_symm_apply,blockGridEquiv_apply]
  have he := radix_no_carry hP hb H ((blockGridEquiv hP hb).symm x) hx (finiteBlockDigits m N h) hh
  rw [←blockGridEquiv_apply hP hb ((blockGridEquiv hP hb).symm x),Equiv.apply_symm_apply,finiteBlockDigits_code] at he
  exact he.symm

def finiteGridA {m b:ℕ→ℕ} {P₀ N:ℕ} (hP:0<P₀) (hb:∀i,0<b i) (A:CircleBlockFunctions m)
    (x y:ZMod (radixPos b P₀ (blockOffset m N))) : UnitAddCircle :=
  ∑j:Fin N,A j (blockExtract ((blockGridEquiv hP hb).symm x) j) (blockExtract ((blockGridEquiv hP hb).symm y) j)

def finiteGridGood {m b H:ℕ→ℕ} {P₀ N:ℕ} (hP:0<P₀) (hb:∀i,0<b i)
    (x y:ZMod (radixPos b P₀ (blockOffset m N))) : Prop :=
  radixGood H ((blockGridEquiv hP hb).symm x) ∧ radixGood H ((blockGridEquiv hP hb).symm y)

def blockPrefixLabel (m:ℕ→ℕ) (q:CircleBlockLabels m) (N:ℕ) (h:∀j,Fin (m j)→ℤ) : UnitAddCircle := ∑j:Fin N,q j (h j)

theorem blockCircleNormal : (AddSubgroup.zmultiples (1:ℝ)).Normal := inferInstance

def BlockCircuit (m:ℕ→ℕ) (S:∀j,Finset (Fin (m j)→ℤ)) (A B:CircleBlockFunctions m) (q:CircleBlockLabels m) : Prop :=
  letI : (AddSubgroup.zmultiples (1:ℝ)).Normal := blockCircleNormal
  ∀ j (h:Fin (m j)→ℤ),h∈S j→∀ x y,A j (x+h) y-A j x y+B j x (y+h)-B j x y=q j h

theorem blockCircuit_literal (m:ℕ→ℕ) (S:∀j,Finset (Fin (m j)→ℤ)) (A B:CircleBlockFunctions m) (q:CircleBlockLabels m) :
    BlockCircuit m S A B q ↔ (∀ j (h:Fin (m j)→ℤ),h∈S j→∀ x y,A j (x+h) y-A j x y+B j x (y+h)-B j x y=q j h) := Iff.rfl

theorem finite_grid_circuit {m b:ℕ→ℕ} {P₀ N:ℕ} (hP:0<P₀) (hb:∀i,0<b i)
    (S:∀j,Finset (Fin (m j)→ℤ)) (A B:CircleBlockFunctions m) (q:CircleBlockLabels m) (hC:BlockCircuit m S A B q)
    (h:∀j,Fin (m j)→ℤ) (hh:∀j,h j∈S j) (x y:ZMod (radixPos b P₀ (blockOffset m N)))
    (hg:finiteGridGood (H:=universalDigitBound m S) hP hb x y) :
    let n := (blockPrefixCode m (radixPos b P₀) N h:ZMod (radixPos b P₀ (blockOffset m N)))
    finiteGridA hP hb A (x+n) y-finiteGridA hP hb A x y+
      finiteGridA hP hb B x (y+n)-finiteGridA hP hb B x y=blockPrefixLabel m q N h := by
  classical
  change radixGood (universalDigitBound m S) ((blockGridEquiv hP hb).symm x) ∧ radixGood (universalDigitBound m S) ((blockGridEquiv hP hb).symm y) at hg
  have hD : ∀i:Fin (blockOffset m N),|finiteBlockDigits m N h i|≤(universalDigitBound m S i:ℤ) := fun i=>blockFlatten_bounded m S N h hh i
  dsimp only
  unfold finiteGridA blockPrefixLabel
  rw [blockGrid_shift hP hb x hg.1 h hD]
  rw [blockGrid_shift hP hb y hg.2 h hD]
  simp_rw [blockExtract_shift,←sum_sub_distrib,←sum_add_distrib]
  rw [←sum_sub_distrib]
  apply sum_congr rfl; intro j hj
  exact hC j (h j) (hh j) _ _

end PTZ.R564R566
