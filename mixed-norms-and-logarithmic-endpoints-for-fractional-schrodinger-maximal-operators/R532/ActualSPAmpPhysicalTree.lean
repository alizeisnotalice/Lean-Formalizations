module
public import R532.ActualSPAmplification
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

structure SPPhysicalBlock where
  lower : ℕ
  middle : ℕ
  upper : ℕ
  m : ℕ

def SPPhysicalBlock.exp (b:ℕ→ℕ)(Q:SPPhysicalBlock):ℕ:=
  (spWeightSum b Q.middle Q.upper)-1

def SPPhysicalBlock.layer (T:ℕ)(b e:ℕ→ℕ)(Q:SPPhysicalBlock):SPAmpLayer:=
  ⟨Q.m,Q.exp b-Q.m,(2^T:ℝ)^Q.lower, (2:ℝ)^(e Q.middle)*(2^T:ℝ)^Q.middle⟩

def spPhysicalBlocksValid (N bot:ℕ)(b:ℕ→ℕ):List SPPhysicalBlock→ℕ→Prop
  | [],top =>top=bot
  | Q::rest,top=> top=Q.upper∧Q.lower≤ Q.middle∧Q.middle<Q.upper∧Q.upper≤ N∧Q.m≤ Q.exp b∧
      spPhysicalBlocksValid N bot b rest Q.lower

theorem spPhysicalBlock_degree (T:ℕ)(b e:ℕ→ℕ)(Q:SPPhysicalBlock)(hM:Q.m≤ Q.exp b):
    (Q.layer T b e).degree=2^(Q.exp b):=by
  rw [SPAmpLayer.degree_eq]
  congr 1
  change Q.exp b-Q.m+Q.m=Q.exp b
  omega

theorem spDescAt_zero {M:ℕ}{S:Finset ℕ}{k p u:ℕ}(hu:u∈spDescAt M S 0 k p):
    u∈S∧u/M^k=p:=by
  obtain ⟨h1,h2⟩:=Finset.mem_filter.mp hu
  rw [wwNodeSet_zero] at h1
  simpa only [Nat.sub_zero] using And.intro h1 h2

theorem spNode_center_bounds {M k p u:ℕ}(hM:0<M)(he:u/M^k=p):
    (p:ℝ)*(M:ℝ)^k≤ u∧(u:ℝ)<((p:ℝ)+1)*(M:ℝ)^k:=by
  have hW:0<M^k:=by positivity
  have hl:p*M^k≤ u:=(Nat.le_div_iff_mul_le hW).1 he.ge
  have hu:u<(p+1)*M^k:=(Nat.div_lt_iff_lt_mul hW).1 (by omega)
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

/-- Build the actual projection-amplification tree from the common
original selected integer tree and genuine grouped ancestor choices.
Each leaf is a true original descendant set and every child centre
has the claimed physical separation. -/
theorem spPhysicalAmpTree_actual {T N bot top p:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (hP:spProfile T N S b e)(hbot:bot≤ N)
    (blocks:List SPPhysicalBlock)(hBlocks:spPhysicalBlocksValid N bot b blocks top)
    (hp:p∈wwNodeSet (2^T) S top):
    ∃A:SPAmpTree (blocks.map (SPPhysicalBlock.layer T b e)),
      spAmpGood (2^(spWeightSum b 0 bot)) A∧
      spAmpCarrier A⊆spDescAt (2^T) S 0 top p:=by
  induction blocks generalizing top p with
  |nil=>
    have ht:top=bot:=hBlocks
    subst top
    let U:=spDescAt (2^T) S 0 bot p
    refine ⟨.leaf U,⟨spDescAt_nonempty hP (by omega) hbot hp,?_⟩,Finset.Subset.refl _⟩
    rw [spDescAt_count hP (by omega:0≤ bot) hbot hp]
    rfl
  |cons Q rest ih=>
    obtain ⟨ht,hkj,hjl,hlN,hm,hRest⟩:=hBlocks
    subst top
    let L:=Q.layer T b e
    obtain ⟨U,hU,hCard,hSep⟩:=spBlockChildren_actual hP hkj hjl hlN hp
    have hDegree:U.card=L.degree:=by
      rw [spPhysicalBlock_degree T b e Q hm]
      exact hCard
    let f:Fin L.degree→ℕ:=U.orderEmbOfFin hDegree
    have hf(i:Fin L.degree):f i∈spDescAt (2^T) S Q.lower Q.upper p:=
      hU (U.orderEmbOfFin_mem hDegree i)
    have hChild(i:Fin L.degree):∃B:SPAmpTree (rest.map (SPPhysicalBlock.layer T b e)),
        spAmpGood (2^(spWeightSum b 0 bot)) B∧
        spAmpCarrier B⊆spDescAt (2^T) S 0 Q.lower (f i):=
      ih hRest ((Finset.mem_filter.mp (hf i)).1)
    choose B hB hBSub using hChild
    let A:=SPAmpTree.node L (rest.map (SPPhysicalBlock.layer T b e)) B
    refine ⟨A,?_,?_⟩
    · refine ⟨hB,?_⟩
      let a(i:ℕ):ℝ:=if hi:i<L.degree then (f ⟨i,hi⟩:ℝ)*(2^T:ℝ)^Q.lower else 0
      refine ⟨a,?_,?_⟩
      · intro i hi j hj hij
        have hiU: f ⟨i,hi⟩∈U:=U.orderEmbOfFin_mem hDegree _
        have hjU: f ⟨j,hj⟩∈U:=U.orderEmbOfFin_mem hDegree _
        have hijF:f ⟨i,hi⟩<f ⟨j,hj⟩:=(U.orderEmbOfFin hDegree).strictMono hij
        have H:=hSep _ hiU _ hjU hijF
        have hM:0<(2^T:ℕ):=by positivity
        have hMk:0<(2^T:ℕ)^Q.lower:=by positivity
        have h1:(f ⟨i,hi⟩*(2^T)^Q.lower)/(2^T)^Q.lower=f ⟨i,hi⟩:=Nat.mul_div_cancel _ hMk
        have h2:(f ⟨j,hj⟩*(2^T)^Q.lower)/(2^T)^Q.lower=f ⟨j,hj⟩:=Nat.mul_div_cancel _ hMk
        have hGap:=spBlockLeaf_gap hM hkj h1 h2 H
        have H':(f ⟨i,hi⟩:ℝ)*(2^T:ℝ)^Q.lower+(2:ℝ)^(e Q.middle)*(2^T:ℝ)^Q.middle
            ≤ (f ⟨j,hj⟩:ℝ)*(2^T:ℝ)^Q.lower:=by exact_mod_cast hGap
        have hei:a i=(f ⟨i,hi⟩:ℝ)*(2^T:ℝ)^Q.lower:=by simp only [a,dif_pos hi]
        have hej:a j=(f ⟨j,hj⟩:ℝ)*(2^T:ℝ)^Q.lower:=by simp only [a,dif_pos hj]
        rw [hei,hej]
        exact H' 
      · intro i hi x hx
        have hx':x∈spAmpCarrier (B ⟨i,hi⟩):=by simpa [spAmpChildCarrier,hi] using hx
        have hD:=spDescAt_zero (hBSub ⟨i,hi⟩ hx')
        have H:=spNode_center_bounds (M:=2^T) (by positivity) hD.2
        push_cast at H
        have H':|(x:ℝ)-(f ⟨i,hi⟩:ℝ)*(2^T:ℝ)^Q.lower|≤ (2^T:ℝ)^Q.lower:=abs_le.mpr
          ⟨by linarith only [H.1,show 0≤ (2^T:ℝ)^Q.lower by positivity],by nlinarith only [H.2]⟩
        have hei:a i=(f ⟨i,hi⟩:ℝ)*(2^T:ℝ)^Q.lower:=by simp only [a,dif_pos hi]
        rw [hei]
        exact H' 
    · intro x hx
      obtain ⟨i,hi,hxi⟩:=Finset.mem_biUnion.mp hx
      exact spDescAt_trans (by omega:0≤Q.lower) (hkj.trans hjl.le) (hBSub i hxi) (hf i)

end
end R532
