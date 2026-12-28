module
public import R529.WalshTail
public import R529.CubeMeasure

@[expose] public section
namespace R529
open Set MeasureTheory Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

def bitDigit (b:Bool):ℝ:=if b then 1 else 0

def dyadicLength (N:ℕ):ℝ:=(1/2)^N

def dyadicLeft {N:ℕ}(a:AxisBits N):ℝ :=
  ∑i:Fin N,bitDigit (a i)*dyadicLength (i.val+1)

def dyadicCell {N:ℕ}(a:AxisBits N):Set ℝ:=Set.Ioc (dyadicLeft a) (dyadicLeft a+dyadicLength N)

lemma dyadicLength_pos (N:ℕ):0<dyadicLength N:=by unfold dyadicLength;positivity
lemma dyadicLength_succ (N:ℕ):dyadicLength (N+1)=dyadicLength N/2:=by unfold dyadicLength;rw [pow_succ];ring

lemma dyadicLeft_succ {N:ℕ}(a:AxisBits (N+1)):
    dyadicLeft a=(bitDigit (a 0)+dyadicLeft (fun i:Fin N=>a i.succ))/2:=by
  unfold dyadicLeft
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,dyadicLength_succ,dyadicLength]
  rw [add_div,sum_div]
  congr 1
  · norm_num;ring
  · apply sum_congr rfl;intro i hi;rw [pow_succ];ring

lemma dyadicLeft_bounds {N:ℕ}(a:AxisBits N):
    0≤dyadicLeft a ∧ dyadicLeft a+dyadicLength N≤1:=by
  induction N with
  | zero=>simp [dyadicLeft,dyadicLength]
  | succ N ih=>
    have h:=ih (fun i:Fin N=>a i.succ)
    rw [dyadicLeft_succ,dyadicLength_succ]
    cases ha:a 0 <;> simp [bitDigit,ha] <;> constructor <;> linarith [h.1,h.2,dyadicLength_pos N]

lemma dyadicCell_subset {N:ℕ}(a:AxisBits N):dyadicCell a⊆Set.Ioc 0 1:=
  Set.Ioc_subset_Ioc (dyadicLeft_bounds a).1 (dyadicLeft_bounds a).2

lemma dyadicCell_measure {N:ℕ}(a:AxisBits N):volume (dyadicCell a)=ENNReal.ofReal (dyadicLength N):=by
  unfold dyadicCell
  rw [Real.volume_Ioc,add_sub_cancel_left]

lemma dyadicCells_disjoint {N:ℕ}:Pairwise (fun a b:AxisBits N=>Disjoint (dyadicCell a) (dyadicCell b)):=by
  induction N with
  | zero=>intro a b h;exact False.elim (h (Subsingleton.elim _ _))
  | succ N ih=>
    intro a b hab
    rw [Set.disjoint_left]
    intro t ha hb
    have hA:=dyadicLeft_bounds (fun i:Fin N=>a i.succ)
    have hB:=dyadicLeft_bounds (fun i:Fin N=>b i.succ)
    have ha':(bitDigit (a 0)+dyadicLeft (fun i:Fin N=>a i.succ))/2<t ∧
      t≤(bitDigit (a 0)+dyadicLeft (fun i:Fin N=>a i.succ))/2+dyadicLength N/2:=by
      simpa only [dyadicCell,Set.mem_Ioc,dyadicLeft_succ,dyadicLength_succ] using ha
    have hb':(bitDigit (b 0)+dyadicLeft (fun i:Fin N=>b i.succ))/2<t ∧
      t≤(bitDigit (b 0)+dyadicLeft (fun i:Fin N=>b i.succ))/2+dyadicLength N/2:=by
      simpa only [dyadicCell,Set.mem_Ioc,dyadicLeft_succ,dyadicLength_succ] using hb
    by_cases h:a 0=b 0
    · have hne:(fun i:Fin N=>a i.succ)≠(fun i:Fin N=>b i.succ):=by
        intro htail;apply hab;funext i
        exact Fin.cases h (congrFun htail) i
      have hd:=Set.disjoint_left.mp (ih hne)
      apply hd (a:=2*t-bitDigit (a 0))
      · exact ⟨by linarith [ha'.1],by linarith [ha'.2]⟩
      · rw [h];exact ⟨by linarith [hb'.1],by linarith [hb'.2]⟩
    · cases h1:a 0 <;> cases h2:b 0 <;> simp [bitDigit,h1,h2] at ha' hb' h <;>
        linarith [ha'.1,ha'.2,hb'.1,hb'.2,hA.1,hA.2,hB.1,hB.2]

lemma dyadicCells_cover {N:ℕ}:(⋃a:AxisBits N,dyadicCell a)=Set.Ioc 0 1:=by
  apply Subset.antisymm (iUnion_subset dyadicCell_subset)
  intro t ht
  induction N generalizing t with
  | zero=>
    refine mem_iUnion.mpr ⟨fun i=>Fin.elim0 i,?_⟩
    simpa [dyadicCell,dyadicLeft,dyadicLength] using ht
  | succ N ih=>
    by_cases h:t≤1/2
    · have ht':2*t∈Set.Ioc (0:ℝ) 1:=⟨by linarith [ht.1],by linarith⟩
      obtain ⟨a,ha⟩:=mem_iUnion.mp (ih ht')
      refine mem_iUnion.mpr ⟨Fin.cons false a,?_⟩
      simp only [dyadicCell,dyadicLeft_succ,Fin.cons_zero,Fin.cons_succ,bitDigit,Bool.false_eq_true,
        if_false,zero_add,dyadicLength_succ,Set.mem_Ioc] at *
      exact ⟨by linarith [ha.1],by linarith [ha.2]⟩
    · have ht':2*t-1∈Set.Ioc (0:ℝ) 1:=⟨by linarith [lt_of_not_ge h],by linarith [ht.2]⟩
      obtain ⟨a,ha⟩:=mem_iUnion.mp (ih ht')
      refine mem_iUnion.mpr ⟨Fin.cons true a,?_⟩
      simp only [dyadicCell,dyadicLeft_succ,Fin.cons_zero,Fin.cons_succ,bitDigit,if_true,
        dyadicLength_succ,Set.mem_Ioc] at *
      exact ⟨by linarith [ha.1],by linarith [ha.2]⟩

end
end R529
