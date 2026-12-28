module
public import R529.DyadicBits

@[expose] public section
namespace R529
open Set MeasureTheory Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

def takeBits {N k:ℕ}(hk:k≤N)(a:AxisBits N):AxisBits k:=fun i=>a (Fin.castLE hk i)

lemma dyadicCell_nested {N k:ℕ}(hk:k≤N)(a:AxisBits N):
    dyadicCell a⊆dyadicCell (takeBits hk a):=by
  induction k generalizing N with
  | zero=>simpa [dyadicCell,dyadicLeft,dyadicLength] using dyadicCell_subset a
  | succ k ih=>
    cases N with
    | zero=>omega
    | succ N=>
      have hKN:k≤N:=by omega
      have hsub:=ih hKN (fun i:Fin N=>a i.succ)
      have hhead:takeBits hk a 0=a 0:=rfl
      have htail:(fun i:Fin k=>takeBits hk a i.succ)=takeBits hKN (fun i:Fin N=>a i.succ):=rfl
      intro t ht
      have ht':2*t-bitDigit (a 0)∈dyadicCell (fun i:Fin N=>a i.succ):=by
        simp only [dyadicCell,dyadicLeft_succ,dyadicLength_succ,Set.mem_Ioc] at ht
        exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
      have H:=hsub ht'
      simp only [dyadicCell,dyadicLeft_succ,dyadicLength_succ,Set.mem_Ioc,hhead,htail]
      exact ⟨by linarith [H.1],by linarith [H.2]⟩

lemma takeBits_flip {N k:ℕ}(hk:k≤N)(j:Fin N)(hj:k ≤ j.val)(a:AxisBits N):
    takeBits hk (flipBit j a)=takeBits hk a:=by
  funext i
  unfold takeBits
  apply flipBit_other
  intro he
  have h:=congrArg Fin.val he
  change i.val=j.val at h
  have hi:=i.isLt
  omega

abbrev TensorBits (n N:ℕ):=Fin n→AxisBits N

def unitCube (n:ℕ):Set (Fin n→ℝ):=Set.pi Set.univ (fun _=>Set.Ioc 0 1)
def bitBox {n N:ℕ}(a:TensorBits n N):Set (Fin n→ℝ):=Set.pi Set.univ (fun i=>dyadicCell (a i))

lemma bitBox_measurable {n N:ℕ}(a:TensorBits n N):MeasurableSet (bitBox a):=
  MeasurableSet.univ_pi fun _=>measurableSet_Ioc

lemma unitCube_measurable (n:ℕ):MeasurableSet (unitCube n):=
  MeasurableSet.univ_pi fun _=>measurableSet_Ioc

lemma bitBox_subset {n N:ℕ}(a:TensorBits n N):bitBox a⊆unitCube n:=
  fun _ hx i hi=>dyadicCell_subset _ (hx i hi)

lemma bitBox_disjoint {n N:ℕ}:Pairwise (fun a b:TensorBits n N=>Disjoint (bitBox a) (bitBox b)):=by
  intro a b hab
  obtain ⟨i,hi⟩:∃i,a i≠b i:=by
    by_contra! hn
    exact hab (funext hn)
  rw [Set.disjoint_left]
  intro x ha hb
  exact Set.disjoint_left.mp (dyadicCells_disjoint hi) (ha i (mem_univ _)) (hb i (mem_univ _))

lemma bitBox_cover (n N:ℕ):(⋃a:TensorBits n N,bitBox a)=unitCube n:=by
  apply Subset.antisymm (iUnion_subset bitBox_subset)
  intro x hx
  have h:∀i:Fin n,∃a:AxisBits N,x i∈dyadicCell a:=fun i=>
    mem_iUnion.mp (dyadicCells_cover.symm ▸ hx i (mem_univ _))
  choose a ha using h
  exact mem_iUnion.mpr ⟨a,fun i _=>ha i⟩

lemma bitBox_volume {n N:ℕ}(a:TensorBits n N):
    volume (bitBox a)=ENNReal.ofReal ((dyadicLength N)^n):=by
  unfold bitBox
  rw [volume_pi,Measure.pi_pi]
  simp [dyadicCell_measure,←ENNReal.ofReal_pow (dyadicLength_pos N).le]

lemma unitCube_volume (n:ℕ):volume (unitCube n)=1:=by
  unfold unitCube
  rw [volume_pi,Measure.pi_pi]
  simp [Real.volume_Ioc]

lemma tensor_card_measure (n N:ℕ):(Fintype.card (TensorBits n N):ℝ)⁻¹=(dyadicLength N)^n:=by
  simp [TensorBits,AxisBits,Bits,Fintype.card_fun,dyadicLength,one_div,←pow_mul,Nat.cast_pow]

end
end R529
