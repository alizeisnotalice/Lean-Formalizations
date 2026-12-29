module
public import R532.ActualSPFourSlope
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spBin (C:Finset ℝ)(r:ℝ)(q:ℤ):Finset ℝ:=C.filter (fun x=>spFloor r x=q)
def spBinDiff (C:Finset ℝ)(r:ℝ)(k:ℤ):Finset (ℝ × ℝ):=
  (C ×ˢ C).filter (fun z=>spFloor r z.1-spFloor r z.2=k)

def spDiffPairs (C:Finset ℝ)(a r:ℝ):Finset (ℝ × ℝ):=
  (C ×ˢ C).filter (fun z=>|(z.1-z.2)-a|≤r)

def spDiffMass (C:Finset ℝ)(a r:ℝ):ℝ:=(spDiffPairs C a r).card/(C.card:ℝ)^2

theorem spBin_empty {C:Finset ℝ}{r:ℝ}{q:ℤ}(hq:q∉spGrid r C):spBin C r q=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact hq (Finset.mem_image.mpr ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩)

theorem spBinDiff_count (C:Finset ℝ)(r:ℝ)(k:ℤ):
    ((spBinDiff C r k).card:ℝ)=∑ q∈spGrid r C,((spBin C r q).card:ℝ)*((spBin C r (q-k)).card:ℝ):=by
  let I(q:ℤ):Finset (ℝ × ℝ):=spBin C r q ×ˢ spBin C r (q-k)
  have hEq:spBinDiff C r k=(spGrid r C).biUnion I:=by
    ext z
    simp only [spBinDiff,spBin,Finset.mem_filter,Finset.mem_product,Finset.mem_biUnion,I]
    constructor
    · rintro ⟨⟨h1,h2⟩,he⟩
      exact ⟨spFloor r z.1,Finset.mem_image_of_mem _ h1,⟨h1,rfl⟩,⟨h2,by omega⟩⟩
    · rintro ⟨q,hq,⟨h1,e1⟩,⟨h2,e2⟩⟩
      exact ⟨⟨h1,h2⟩,by omega⟩
  have hDisj:(spGrid r C : Set ℤ).PairwiseDisjoint I:=by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have hza:spFloor r z.1=a:=(Finset.mem_filter.mp (Finset.mem_product.mp hz).1).2
    have hzb:spFloor r z.1=b:=(Finset.mem_filter.mp (Finset.mem_product.mp hz').1).2
    exact hab (hza.symm.trans hzb)
  rw [hEq, Finset.card_biUnion hDisj, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro q hq
  simp [I,Finset.card_product,Nat.cast_mul]

theorem spBinDiff_center_max (C:Finset ℝ)(r:ℝ)(k:ℤ):
    (spBinDiff C r k).card ≤ (spBinDiff C r 0).card:=by
  let G:=spGrid r C
  let f (q:ℤ):ℝ:=(spBin C r q).card
  have hZ:∀q∉G,f q=0:=fun q hq=>by simp [f,spBin_empty hq]
  let S:=G∪G.image (fun q=>q+k)
  have hG:G⊆S:=Finset.subset_union_left
  have hG2:G.image (fun q=>q+k)⊆S:=Finset.subset_union_right
  have hS1:(∑q∈S,(f q)^2)=∑q∈G,(f q)^2:=by
    symm
    apply Finset.sum_subset hG
    intro q hq hn
    rw [hZ q hn];norm_num
  have hS2:(∑q∈S,(f (q-k))^2)=∑q∈G,(f q)^2:=by
    calc
      _ = ∑q∈G.image (fun u=>u+k),(f (q-k))^2:=by
        symm
        apply Finset.sum_subset hG2
        intro q hq hn
        have hN:q-k∉G:=by
          intro h
          exact hn (Finset.mem_image.mpr ⟨q-k,h,by omega⟩)
        rw [hZ _ hN];norm_num
      _ = _:=by
        rw [Finset.sum_image (by intro x hx y hy h;change x+k=y+k at h;omega)]
        simp
  have hCross:(∑q∈G,f q*f (q-k))≤ ∑q∈S,f q*f (q-k):=
    Finset.sum_le_sum_of_subset_of_nonneg hG (fun i hi hnot=>by unfold f;positivity)
  have hAmp:(∑q∈S,f q*f (q-k))≤ ∑q∈G,(f q)^2:=by
    have H:(∑q∈S,2*(f q*f (q-k)))≤ ∑q∈S,((f q)^2+(f (q-k))^2):=
      Finset.sum_le_sum (fun i hi=>by nlinarith only [sq_nonneg (f i-f (i-k))])
    rw [←Finset.mul_sum,Finset.sum_add_distrib,hS1,hS2] at H
    linarith only [H]
  have he:((spBinDiff C r k).card:ℝ) ≤ ((spBinDiff C r 0).card:ℝ):=by
    rw [spBinDiff_count,spBinDiff_count]
    simpa only [sub_zero,pow_two] using hCross.trans hAmp
  exact_mod_cast he

theorem spBinDiff_zero_subset {C:Finset ℝ}{r:ℝ}(hr:0<r):spBinDiff C r 0 ⊆ spDiffPairs C 0 r:=by
  intro z hz
  obtain ⟨hC,he⟩:=Finset.mem_filter.mp hz
  have H1:=spFloor_error hr z.1
  have H2:=spFloor_error hr z.2
  have hE:spFloor r z.1=spFloor r z.2:=by omega
  rw [hE] at H1
  exact Finset.mem_filter.mpr ⟨hC,by simp only [sub_zero];exact abs_le.mpr ⟨by nlinarith only [H1.1,H1.2,H2.1,H2.2],by nlinarith only [H1.1,H1.2,H2.1,H2.2]⟩⟩

/-- Genuine central maximum comparison for the finite autocorrelation
of the actual slope law, by bin-count Cauchy-Schwarz. -/
theorem spDiffPairs_center {r:ℝ}(hr:0<r)(C:Finset ℝ)(a:ℝ):
    (spDiffPairs C a r).card ≤ 7*(spDiffPairs C 0 r).card:=by
  let J:=Finset.Icc (spFloor r a-3) (spFloor r a+3)
  have hJ:J.card=7:=by dsimp[J];rw [Int.card_Icc];omega
  have hSub:spDiffPairs C a r⊆J.biUnion (spBinDiff C r):=by
    intro z hz
    obtain ⟨hC,hDist⟩:=Finset.mem_filter.mp hz
    have h1:=spFloor_error hr z.1
    have h2:=spFloor_error hr z.2
    have h3:=spFloor_error hr a
    obtain ⟨h4,h5⟩:=abs_le.mp hDist
    have hL:r*((spFloor r a:ℝ)-3)≤r*((spFloor r z.1:ℝ)-(spFloor r z.2:ℝ)):=by nlinarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4,h5,hr]
    have hU:r*((spFloor r z.1:ℝ)-(spFloor r z.2:ℝ))≤r*((spFloor r a:ℝ)+3):=by nlinarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4,h5,hr]
    have hl:spFloor r a-3≤ spFloor r z.1-spFloor r z.2:=by exact_mod_cast (le_of_mul_le_mul_left hL hr)
    have hu:spFloor r z.1-spFloor r z.2≤ spFloor r a+3:=by exact_mod_cast (le_of_mul_le_mul_left hU hr)
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_Icc.mpr ⟨hl,hu⟩,Finset.mem_filter.mpr ⟨hC,rfl⟩⟩
  calc
    _ ≤ ∑q∈J,(spBinDiff C r q).card:=(Finset.card_le_card hSub).trans Finset.card_biUnion_le
    _ ≤ ∑_q∈J,(spDiffPairs C 0 r).card:=Finset.sum_le_sum (fun q hq=>(spBinDiff_center_max C r q).trans (Finset.card_le_card (spBinDiff_zero_subset hr)))
    _ = _:=by simp [hJ]

theorem spDiffMass_center {r:ℝ}(hr:0<r)(C:Finset ℝ)(a:ℝ):
    spDiffMass C a r≤ 7*spDiffMass C 0 r:=by
  unfold spDiffMass
  have H:((spDiffPairs C a r).card:ℝ) ≤ 7*((spDiffPairs C 0 r).card:ℝ):=by exact_mod_cast spDiffPairs_center hr C a
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right H (by positivity)

end
end R532
