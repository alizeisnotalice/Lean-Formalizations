module
public import R532.ActualCFJLZCountableFatou

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform Filter
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology
noncomputable section
set_option maxHeartbeats 2600000

theorem partial_active_mem {ι:Type*}(D:CFJLZTreeData ι)(S:Set ι)(s:Finset ι)(r k:ℕ)
    {i:ι}(hi:i∈(partialTree D S s).active r k):i∈S ∧ i∈s:=by
  have h₁:=Finset.mem_filter.mp hi
  have h₂:=Finset.mem_filter.mp h₁.1
  exact ⟨h₂.2,h₂.1⟩

/-- Total packet mass controls all finite approximations; each leaf's
actual w-weighted series and physical packet series converge absolutely.
No countable summability of packets is assumed. -/
theorem actual_tree_leaf_series {ι:Type*}(D:CFJLZTreeData ι)(S:Set ι)(ν:ι→ℝ)(m l:ι→ℤ)
    {W H K M C:ℝ}{N:ℕ}(hW:0<W)(hH:0<H)(hC:0≤C)(hM:0≤M)(hN:1<N)
    (hHeq:H=D.T.H)
    (hp:∀i∈S,0≤D.p i)
    (hmass:∀s:Finset ι,∑i∈s.filter (fun i=>i∈S),D.p i≤M)
    (hg:∀i∈S,ν i=(m i:ℝ)/D.T.H)
    (hν:∀i∈S,ν i∈D.T.interval 0 (D.leaf i))
    (hwi:∀i∈S,D.w i=tubeWeight W (D.slope (ν i)) ((l i:ℝ)*W) N)
    (hinj:∀i∈S,∀j∈S,ν i=ν j→l i=l j→i=j)
    (hF:∀i∈S,∀x,‖D.F i x‖≤C*Real.sqrt (W*D.p i)/H*leafTimeDecay K x*D.w i x):
    ∀k z,Summable (fun i:ι=>if i∈S ∧ D.leaf i∈D.T.block 0 k then D.p i*D.w i z else 0) ∧
      Summable (fun i:ι=>if i∈S ∧ D.leaf i∈D.T.block 0 k then D.F i z else 0):=by
  intro k z
  have hp0(i:ι)(hi:i∈S):0≤D.w i z:=by rw [hwi i hi]; exact (tubeWeight_pos hW _ _ _ _).le
  have hw1(i:ι)(hi:i∈S):D.w i z≤1:=by rw [hwi i hi]; exact tubeWeight_le_one hW _ _ _ _
  have hMass (s:Finset ι):
      ∑i∈(partialTree D S s).active 0 k,D.p i*D.w i z≤M:=by
    let T:=(partialTree D S s).active 0 k
    have hsub:T⊆s.filter (fun i=>i∈S):=fun i hi=>(Finset.mem_filter.mp hi).1
    have hh:∑i∈T,D.p i≤M:=(Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _=>hp i (Finset.mem_filter.mp hi).2)).trans (hmass s)
    exact (Finset.sum_le_sum (fun i hi=>mul_le_of_le_one_right (hp i (partial_active_mem D S s 0 k hi).1) (hw1 i (partial_active_mem D S s 0 k hi).1))).trans hh
  refine ⟨summable_of_sum_le (fun i=>by split_ifs with h; exact mul_nonneg (hp i h.1) (hp0 i h.1); exact le_rfl) (fun s=>by rw [←partialTree_leaf_sum]; exact hMass s),?_⟩
  let Cp:=C*Real.sqrt W/H*leafTimeDecay K z
  have hCp:0≤Cp:=mul_nonneg (div_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) hH.le) (leafTimeDecay_nonneg _ _)
  apply summable_norm_iff.mp
  apply summable_of_sum_le (c:=Cp*Real.sqrt (M*(4*tubeRowBound N))) (fun i=>norm_nonneg _)
  intro s
  let T:=(partialTree D S s).active 0 k
  have hsum:∑i∈s,‖(if i∈S ∧ D.leaf i∈D.T.block 0 k then D.F i z else 0)‖=∑i∈T,‖D.F i z‖:=by
    rw [partialTree_leaf_sum]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> simp
  rw [hsum]
  have hFs:∑i∈T,‖D.F i z‖≤Cp*∑i∈T,Real.sqrt (D.p i)*D.w i z:=by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hh:=hF i (partial_active_mem D S s 0 k hi).1 z
    rw [Real.sqrt_mul hW.le] at hh
    convert hh using 1; dsimp [Cp]; ring
  have hrow:∑i∈T,D.w i z≤4*tubeRowBound N:=by
    have hcard: (T.image ν).card≤4:=grid_freq_leaf_card (partialTree D S s) ν m
      (fun i hi=>hg i (Finset.mem_filter.mp hi).2) (fun i hi=>hν i (Finset.mem_filter.mp hi).2) k
    have h:=tubeWeight_leaf_row T ν l D.slope hW hN hcard
      (fun i hi j hj=>hinj i (partial_active_mem D S s 0 k hi).1 j (partial_active_mem D S s 0 k hj).1) z
    convert h using 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hwi i (partial_active_mem D S s 0 k hi).1]
  have hcs:=weighted_sqrt_cauchy T D.p (fun i=>D.w i z)
    (fun i hi=>hp i (partial_active_mem D S s 0 k hi).1)
    (fun i hi=>hp0 i (partial_active_mem D S s 0 k hi).1)
  have hsum0:0≤∑i∈T,Real.sqrt (D.p i)*D.w i z:=Finset.sum_nonneg
    (fun i hi=>mul_nonneg (Real.sqrt_nonneg _) (hp0 i (partial_active_mem D S s 0 k hi).1))
  have hsumW:0≤∑i∈T,D.w i z:=Finset.sum_nonneg (fun i hi=>hp0 i (partial_active_mem D S s 0 k hi).1)
  have hh:= hcs.trans (mul_le_mul (hMass s) hrow hsumW hM)
  exact hFs.trans (mul_le_mul_of_nonneg_left ((Real.le_sqrt hsum0 (by positivity [tubeRowBound_nonneg N])).2 hh) hCp)

end
end R532.Decoupling
