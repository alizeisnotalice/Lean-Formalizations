module
public import R532.ActualCFJLZAncestorWindows

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

/-- Actual tree relative count from arbitrary continuous frequency window,
valid for both independent count constraints (2.14) and (2.17). -/
theorem betaNode_window_count (T:BetaFrequencyTree)(G:Finset FrequencyNode)
    {r:ℕ}(hr:r ≤ T.depth)(hG:∀I ∈ G,T.validNode I∧I.1=r)
    {β Λ:ℝ}(hβ:0 ≤ β)(hΛ:0 ≤ Λ)
    (hCap:∀J,T.validNode J  →  r  ≤  J.1  → 
      ((G.filter (fun I=>T.ancestor I J)).card:ℝ) ≤ Λ*(1/T.scale J.1)^β)
    (a s:ℝ)(hs:1/T.scale r ≤ s):
    ((G.filter (fun I=>T.center I.1 I.2 ∈ Icc a (a+s))).card:ℝ) ≤ 
      2*Λ*((T.branching:ℝ)*s)^β:=by
  let F:=G.filter (fun I=>T.center I.1 I.2 ∈ Icc a (a+s))
  have hs0:0<s:=(div_pos (by norm_num) (T.scale_pos r)).trans_le hs
  by_cases hLarge:s ≤ 4
  · obtain ⟨q,hq,hWidth,hRad⟩:=T.exists_ancestor_window hr hs hLarge
    have hq':r ≤ q∧q ≤ T.depth:=Finset.mem_Icc.mp hq
    obtain ⟨C,hC,hCvalid,hCov⟩:=T.ancestor_window_cover G hq'.1 hq'.2 hG a s hWidth
    let D:=fun J=>G.filter (fun I=>T.ancestor I J)
    have hsub:F⊆C.biUnion D:=by
      intro I hI
      obtain ⟨J,hJ,hA⟩:=hCov _ (Finset.mem_filter.mp hI).1 (Finset.mem_filter.mp hI).2
      exact Finset.mem_biUnion.mpr ⟨J,hJ,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hI).1,hA⟩⟩
    have hCC:((C.biUnion D).card:ℝ) ≤ ∑J ∈ C,((D J).card:ℝ):=by
      exact_mod_cast Finset.card_biUnion_le
    have hP:0 ≤ Λ*((T.branching:ℝ)*s)^β:=by positivity
    calc
      _ ≤ ((C.biUnion D).card:ℝ):=by exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑J ∈ C,((D J).card:ℝ):=hCC
      _ ≤ ∑J ∈ C,Λ*((T.branching:ℝ)*s)^β:=by
        apply Finset.sum_le_sum
        intro J hJ
        have H:=hCvalid J hJ
        have hcap:=hCap J H.1 (by rw [H.2];exact hq'.1)
        apply hcap.trans
        apply mul_le_mul_of_nonneg_left _ hΛ
        rw [H.2]
        exact Real.rpow_le_rpow (div_nonneg (by norm_num) (T.scale_pos q).le) hRad hβ
      _=(C.card:ℝ)*(Λ*((T.branching:ℝ)*s)^β):=by simp
      _ ≤ 2*(Λ*((T.branching:ℝ)*s)^β):=mul_le_mul_of_nonneg_right (by exact_mod_cast hC) hP
      _=_:=by ring
  · let J:FrequencyNode:=(T.depth,0)
    have hJ:T.validNode J:=by simp [J,BetaFrequencyTree.validNode,BetaFrequencyTree.nodeCount]
    have hAll:∀I ∈ G,T.ancestor I J:=by
      intro I hI
      let Q:FrequencyNode:=(T.depth,I.2/T.branching^(T.depth-I.1))
      have hI':=hG I hI
      have hA:T.ancestor I Q:=⟨hI'.1.1,rfl⟩
      have hQ:=T.ancestor_valid hI'.1 le_rfl hA
      have hzero:Q.2=0:=by
        have H:=hQ.2
        change Q.2<T.nodeCount T.depth at H
        simp [BetaFrequencyTree.nodeCount] at H
        omega
      have he:Q=J:=Prod.ext rfl hzero
      rwa [←he]
    have hR:=hCap J hJ hr
    rw [Finset.filter_true_of_mem hAll] at hR
    have hGR:(G.card:ℝ) ≤ Λ:=by simpa [J,BetaFrequencyTree.scale] using hR
    have hB:1 ≤ (T.branching:ℝ)*s:=by
      have H:=mul_le_mul_of_nonneg_right T.branching_one_le hs0.le
      linarith
    calc
      _ ≤ (G.card:ℝ):=by exact_mod_cast Finset.card_filter_le _ _
      _ ≤ Λ:=hGR
      _ ≤ 2*Λ*((T.branching:ℝ)*s)^β:=by
        nlinarith only [mul_le_mul_of_nonneg_left (Real.one_le_rpow hB hβ) hΛ,hΛ]

/-- Literal separation of selected dyadic midpoints in a common mod-25
frequency group after enlargement to I⁺. -/
theorem betaNode_mod25_midpoint_sep (T:BetaFrequencyTree){I J:FrequencyNode}
    (hLevel:I.1=J.1)(hmod:I.2%25=J.2%25)(hne:I≠J)
    {u v:ℝ}(hu:|u-T.center I.1 I.2| ≤ 6/T.scale I.1)
    (hv:|v-T.center J.1 J.2| ≤ 6/T.scale J.1):
    88/T.scale I.1 ≤ |u-v|:=by
  have hne':I.2≠J.2:=fun H=>hne (Prod.ext hLevel H)
  have hD:(25 ≤ I.2-J.2∨25 ≤ J.2-I.2):=by omega
  have hS:=T.scale_pos I.1
  have H:100/T.scale I.1 ≤ |T.center I.1 I.2-T.center J.1 J.2|:=by
    rw [←hLevel]
    unfold BetaFrequencyTree.center
    rw [show -2+(4*(I.2:ℝ)+2)/T.scale I.1-(-2+(4*(J.2:ℝ)+2)/T.scale I.1)=
      (4*((I.2:ℝ)-J.2))/T.scale I.1 by ring,abs_div,abs_of_pos hS,abs_mul,abs_of_pos (by norm_num:0<(4:ℝ))]
    apply div_le_div_of_nonneg_right _ hS.le
    rcases hD with h|h
    · have hh: (J.2:ℝ)+25 ≤ I.2:=by exact_mod_cast (show J.2+25 ≤ I.2 by omega)
      rw [abs_of_nonneg (sub_nonneg.mpr (by linarith))]
      linarith
    · have hh: (I.2:ℝ)+25 ≤ J.2:=by exact_mod_cast (show I.2+25 ≤ J.2 by omega)
      rw [abs_of_nonpos (sub_nonpos.mpr (by linarith))]
      linarith
  have H' : |T.center I.1 I.2-T.center J.1 J.2| ≤ 
      |u-T.center I.1 I.2|+|u-v|+|v-T.center J.1 J.2|:=by
    calc
      _=|- (u-T.center I.1 I.2)+(u-v)+(v-T.center J.1 J.2)|:=by congr 1;ring
      _ ≤ |- (u-T.center I.1 I.2)+(u-v)|+|v-T.center J.1 J.2|:=abs_add_le _ _
      _ ≤ _:=by rw [←abs_neg (u-T.center I.1 I.2)];exact add_le_add (abs_add_le _ _) le_rfl
  rw [←hLevel] at hv H H'
  linarith only [H,H',hu,hv,show (100:ℝ)/T.scale I.1-6/T.scale I.1-6/T.scale I.1=88/T.scale I.1 by ring]

end R532.CFJLZSelection
