module
public import R532.ActualAnnularCubicInputNorm

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical
noncomputable section

def cubicGridCenter (L:ℝ)(l:ℤ):ℝ:=((l:ℝ)+1/2)*L

def cubicGridCell (L:ℝ)(l:ℤ):Set ℝ:=Ico ((l:ℝ)*L) (((l:ℝ)+1)*L)

theorem cubicGridCell_center (L:ℝ)(hL:0<L)(l:ℤ){x:ℝ}(hx:x∈cubicGridCell L l):
    |x-cubicGridCenter L l|≤L/2:=by
  apply abs_le.mpr
  unfold cubicGridCenter
  exact ⟨by linarith[hx.1],by linarith[hx.2]⟩

theorem cubicGridCell_floor (L:ℝ)(hL:0<L)(x:ℝ):
    x∈cubicGridCell L ⌊x/L⌋:=by
  exact ⟨(le_div_iff₀ hL).mp (Int.floor_le _),(div_lt_iff₀ hL).mp (Int.lt_floor_add_one _)⟩

theorem cubicGridCell_index (L:ℝ)(hL:0<L)(l:ℤ){x:ℝ}(hx:x∈cubicGridCell L l):
    ⌊x/L⌋=l:=by
  apply Int.floor_eq_iff.mpr
  exact ⟨(le_div_iff₀ hL).mpr hx.1,(div_lt_iff₀ hL).mpr hx.2⟩

theorem cubicGridCell_disjoint (L:ℝ)(hL:0<L){l k:ℤ}(h:l≠k):
    Disjoint (cubicGridCell L l) (cubicGridCell L k):=by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact h ((cubicGridCell_index L hL l hx).symm.trans (cubicGridCell_index L hL k hy))

def cubicPartitionPiece (E:Set ℝ)(arg:ℝ→ℕ)(X:ℕ→ℝ→ℝ)(L:ℝ)(i:ℕ×ℤ):Set ℝ:=
  E∩{u|arg u=i.1}∩(X i.1)⁻¹'(cubicGridCell L i.2)

theorem cubicPartitionPiece_measurable (E:Set ℝ)(hE:MeasurableSet E)(arg:ℝ→ℕ)(harg:Measurable arg)
    (X:ℕ→ℝ→ℝ)(hX:∀k,Measurable (X k))(L:ℝ)(i:ℕ×ℤ):
    MeasurableSet (cubicPartitionPiece E arg X L i):=
  (hE.inter (harg (measurableSet_singleton _))).inter (hX _ measurableSet_Ico)

theorem cubicPartitionPiece_sub (E:Set ℝ)(arg:ℝ→ℕ)(X:ℕ→ℝ→ℝ)(L:ℝ)(i:ℕ×ℤ):
    cubicPartitionPiece E arg X L i⊆E:=fun _ h=>h.1.1

theorem cubicPartitionPiece_pairwise (E:Set ℝ)(arg:ℝ→ℕ)(X:ℕ→ℝ→ℝ)(L:ℝ)(hL:0<L):
    Pairwise (Disjoint on cubicPartitionPiece E arg X L):=by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro u hi hj
  have he:i.1=j.1:=hi.1.2.symm.trans hj.1.2
  have hl:i.2=j.2:=by
    have H:=cubicGridCell_index L hL i.2 hi.2
    have H':X i.1 u∈cubicGridCell L j.2:=by rw[he];exact hj.2
    exact H.symm.trans (cubicGridCell_index L hL j.2 H')
  exact hij (Prod.ext he hl)

theorem cubicPartition_finite (E:Set ℝ)(arg:ℝ→ℕ)(X:ℕ→ℝ→ℝ)(L:ℝ)(hL:0<L)
    (N:ℕ)(harg:∀u∈E,arg u<N)(B:ℝ)(hB:0≤B)(hX:∀u∈E,|X (arg u) u|≤B):
    ∃P:Finset (ℕ×ℤ),E=⋃i∈P,cubicPartitionPiece E arg X L i∧
      (∀i∈P,i.1<N):=by
  obtain ⟨M,hM⟩:=exists_nat_gt (B/L+2)
  let P:Finset (ℕ×ℤ):=(Finset.range N).product (Finset.Icc (-(M:ℤ)) (M:ℤ))
  refine ⟨P,?_,fun i hi=>Finset.mem_range.mp (Finset.mem_product.mp hi).1⟩
  ext u
  constructor
  · intro hu
    let l:ℤ:=⌊X (arg u) u/L⌋
    have hB' := abs_le.mp (hX u hu)
    have hlo:-(B/L)≤X (arg u) u/L:=by
      rw[←neg_div]
      exact div_le_div_of_nonneg_right hB'.1 hL.le
    have hhi:X (arg u) u/L≤B/L:=div_le_div_of_nonneg_right hB'.2 hL.le
    have hl₁:(l:ℝ)≤X (arg u) u/L:=Int.floor_le _
    have hl₂:X (arg u) u/L<(l:ℝ)+1:=Int.lt_floor_add_one _
    have hl:(-(M:ℤ))≤l:=by
      exact_mod_cast (show -(M:ℝ)≤(l:ℝ) by linarith)
    have hlt:l≤(M:ℤ):=by exact_mod_cast (show (l:ℝ)≤(M:ℝ) by linarith)
    rw[mem_iUnion]
    refine ⟨(arg u,l),mem_iUnion.mpr ?_⟩
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (harg u hu),Finset.mem_Icc.mpr ⟨hl,hlt⟩⟩,
      ⟨⟨hu,rfl⟩,cubicGridCell_floor L hL _⟩⟩
  · intro hu
    rcases mem_iUnion.mp hu with ⟨i,hi⟩
    exact cubicPartitionPiece_sub E arg X L i (mem_iUnion.mp hi).choose_spec

end
end R532
