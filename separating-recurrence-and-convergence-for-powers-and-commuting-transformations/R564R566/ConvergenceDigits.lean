module
public import R564R566.ConvergenceMasterMeasurable
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
namespace PTZ.R564R566

abbrev convDim {k:ℕ} (T:ConvergenceTable k) : ℕ := tensorBlockDim T.r (2*T.p-2)+1

def convDigit {k:ℕ} (T:ConvergenceTable k) (a:MasterSample T) (s:ℤ) : Fin (convDim T)→ℤ :=
  Fin.snoc (tensorPack T.r (2*T.p-2) (masterEffective T a)) s

def convDigitSet {k:ℕ} (T:ConvergenceTable k) (J:ℕ) : Finset (Fin (convDim T)→ℤ) :=
  insert 0 ((univ : Finset (MasterSample T×Fin J)).image (fun a=>convDigit T a.1 (a.2.val+1)))

def convDigitA {k:ℕ} (T:ConvergenceTable k) (x y:Fin (convDim T)→ℤ) : UnitAddCircle :=
  tensorBlockA T.p T.r (Fin.init x) (Fin.init y)

def convDigitB {k:ℕ} (T:ConvergenceTable k) (x y:Fin (convDim T)→ℤ) : UnitAddCircle :=
  tensorBlockB T.p T.r (Fin.init x) (Fin.init y)

def convDigitLabel {k:ℕ} (T:ConvergenceTable k) (h:Fin (convDim T)→ℤ) : UnitAddCircle :=
  tensorBlockLabel T.p T.r (Fin.init h)

theorem convDigit_order {k:ℕ} (T:ConvergenceTable k) (a:MasterSample T) (s:ℤ) :
    convDigit T a s (Fin.last (tensorBlockDim T.r (2*T.p-2)))=s := Fin.snoc_last _ _

theorem convDigit_label {k:ℕ} (T:ConvergenceTable k) (a:MasterSample T) (s:ℤ) :
    convDigitLabel T (convDigit T a s)=ZMod.toAddCircle (masterLabel T a) := by
  unfold convDigitLabel convDigit
  rw [Fin.init_snoc,tensorBlockLabel_pack]
  congr 1
  exact (convTable_effective_label T 1 a).symm

theorem convDigit_label_zero {k:ℕ} (T:ConvergenceTable k) : convDigitLabel T 0=0 := by
  unfold convDigitLabel tensorBlockLabel
  have h : labelQ T.p (0:Lattice (2*T.p-2))=0 := by simpa using (direction_diag (p:=T.p) (by linarith [T.primeLarge]) (0:Lattice (2*T.p-2)) 0).2
  have he (j:Fin T.r) : tensorUnpack T.r (2*T.p-2) (Fin.init (0:Fin (convDim T)→ℤ)) j=0 := by ext i;rfl
  simp [he,h]

theorem directional_circuit_any {p:ℕ} [Fact p.Prime] (hp:2 < p) (h x y:Lattice (2*p-2))
    (hd:∃ t:ℤ,(∃i,h=t • axis i) ∨ h=t • diagonal (2*p-2)) :
    circularA p (x+h) y-circularA p x y+circularB p x (y+h)-circularB p x y=ZMod.toAddCircle (labelQ p h) := by
  obtain ⟨t,⟨i,rfl⟩|rfl⟩:=hd
  · exact circle_increment_of_label (direction_axis hp x t i).1
  · exact circle_increment_of_label (direction_diag hp x t).1

set_option maxHeartbeats 2000000 in
theorem convDigit_circuit {k:ℕ} (T:ConvergenceTable k) (a:MasterSample T) (s:ℤ)
    (x y:Fin (convDim T)→ℤ) :
    convDigitA T (x+convDigit T a s) y-convDigitA T x y+
      convDigitB T x (y+convDigit T a s)-convDigitB T x y=convDigitLabel T (convDigit T a s) := by
  have hX : Fin.init (x+convDigit T a s)=Fin.init x+tensorPack T.r (2*T.p-2) (masterEffective T a) := by
    rw [show Fin.init (x+convDigit T a s)=Fin.init x+Fin.init (convDigit T a s) by rfl,convDigit,Fin.init_snoc]
  have hY : Fin.init (y+convDigit T a s)=Fin.init y+tensorPack T.r (2*T.p-2) (masterEffective T a) := by
    rw [show Fin.init (y+convDigit T a s)=Fin.init y+Fin.init (convDigit T a s) by rfl,convDigit,Fin.init_snoc]
  unfold convDigitA convDigitB
  rw [hX,hY,convDigit_label]
  rw [show ZMod.toAddCircle (masterLabel T a)=ZMod.toAddCircle (∑j,labelQ T.p (masterEffective T a j)) by
    rw [show masterLabel T a=∑j,labelQ T.p (masterEffective T a j) from convTable_effective_label T 1 a]]
  unfold tensorBlockA tensorBlockB
  simp only [←sum_sub_distrib,←sum_add_distrib,map_sum]
  have hUnpack (z:Fin (tensorBlockDim T.r (2*T.p-2))→ℤ) :
      tensorUnpack T.r _ (z+tensorPack T.r _ (masterEffective T a))=
        tensorUnpack T.r _ z+masterEffective T a := by
    change (tensorPackAdd T.r _).symm (z+tensorPack T.r _ (masterEffective T a))=_
    rw [map_add]
    exact congrArg (_+·) ((tensorPackAdd T.r _).left_inv (masterEffective T a))
  rw [hUnpack,hUnpack]
  apply sum_congr rfl
  intro j hj
  have hd : ∃ t:ℤ,(∃ i,masterEffective T a j=t • axis i) ∨ masterEffective T a j=t • diagonal (2*T.p-2) := by
    obtain ⟨t,⟨i,hi⟩|hi⟩:=convTable_hdir T (a.2 j)
    · refine ⟨(tupleMultiplier (fun _=>convH T 1) a.1 j)*t,Or.inl ⟨i,?_⟩⟩
      change tupleMultiplier (fun _=>convH T 1) a.1 j • convDirection T (a.2 j)=_
      rw [hi,smul_smul]
    · refine ⟨(tupleMultiplier (fun _=>convH T 1) a.1 j)*t,Or.inr ?_⟩
      change tupleMultiplier (fun _=>convH T 1) a.1 j • convDirection T (a.2 j)=_
      rw [hi,smul_smul]
  let X : Lattice (2*T.p-2) := tensorUnpack T.r _ (Fin.init x) j
  let Y : Lattice (2*T.p-2) := tensorUnpack T.r _ (Fin.init y) j
  let H : Lattice (2*T.p-2) := masterEffective T a j
  change circularA T.p (X+H) Y-circularA T.p X Y+circularB T.p X (Y+H)-circularB T.p X Y=ZMod.toAddCircle (labelQ T.p H)
  exact directional_circuit_any (p:=T.p) (by linarith [T.primeLarge]) H X Y hd

theorem convDigitSet_circuit {k:ℕ} (T:ConvergenceTable k) (J:ℕ) :
    ∀ h∈convDigitSet T J,∀ x y,
      convDigitA T (x+h) y-convDigitA T x y+convDigitB T x (y+h)-convDigitB T x y=convDigitLabel T h := by
  intro h hh x y
  rw [convDigitSet,mem_insert] at hh
  rcases hh with rfl|hh
  · simp [convDigit_label_zero]
  · obtain ⟨a,ha,rfl⟩:=mem_image.mp hh
    exact convDigit_circuit T a.1 _ x y

end PTZ.R564R566
