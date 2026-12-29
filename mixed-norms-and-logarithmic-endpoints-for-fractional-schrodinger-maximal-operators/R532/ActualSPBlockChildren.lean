module
public import R532.ActualSPMidSeparation
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

/-- Genuine grouped children: first choose separated intermediate
nodes, then one actual descendant at the finer level under each.
All retained children use the same exact branching count. -/
theorem spBlockChildren_actual {T N k j l p:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (hP:spProfile T N S b e)(hkj:k≤ j)(hjl:j<l)(hl:l≤ N)
    (hp:p∈wwNodeSet (2^T) S l):
    ∃U⊆spDescAt (2^T) S k l p,
      U.card=2^((∑r∈Finset.Ico j l,b r)-1)∧
      ∀x∈U,∀y∈U,x<y→ x/(2^T)^(j-k)+2^(e j)+1≤ y/(2^T)^(j-k):=by
  let M:=2^T
  let D:=spDescAt M S j l p
  let a:=∑r∈Finset.Ico j l,b r
  have hD:D.card=2^a:=spDescAt_count hP hjl.le hl hp
  obtain ⟨V,hVD,hVC,hSep⟩:=spMid_choose hP (hjl.trans_le hl) (show D⊆wwNodeSet M S j from Finset.filter_subset _ _) hD
  let f(v:ℕ):ℕ:=if hv:v∈V then (spDescAt_nonempty hP hkj (hjl.le.trans hl) (Finset.mem_filter.mp (hVD hv)).1).choose else 0
  have hf(v:ℕ)(hv:v∈V):f v∈spDescAt M S k j v:=by
    dsimp[f]
    rw [dif_pos hv]
    exact (spDescAt_nonempty hP hkj (hjl.le.trans hl) (Finset.mem_filter.mp (hVD hv)).1).choose_spec
  let U:=V.image f
  have hSub:U⊆spDescAt M S k l p:=by
    intro x hx
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hx
    exact spDescAt_trans hkj hjl.le (hf v hv) (hVD hv)
  have hInj:(V:Set ℕ).InjOn f:=by
    intro u hu v hv he
    have hF1: f u/M^(j-k)=u:=(Finset.mem_filter.mp (hf u hu)).2
    have hF2: f v/M^(j-k)=v:=(Finset.mem_filter.mp (hf v hv)).2
    rw [he,hF2] at hF1
    exact hF1.symm
  have hCard:U.card=2^(a-1):=(Finset.card_image_of_injOn hInj).trans hVC
  refine ⟨U,hSub,hCard,?_⟩
  intro x hx y hy hxy
  obtain ⟨u,hu,hex⟩:=Finset.mem_image.mp hx
  obtain ⟨v,hv,hey⟩:=Finset.mem_image.mp hy
  have hF1:x/M^(j-k)=u:=by rw [←hex];exact (Finset.mem_filter.mp (hf u hu)).2
  have hF2:y/M^(j-k)=v:=by rw [←hey];exact (Finset.mem_filter.mp (hf v hv)).2
  have hUV:u≤v:=by rw [←hF1,←hF2];exact Nat.div_le_div_right hxy.le
  have hNe:u≠v:=by intro he;rw [he,hey] at hex;exact hxy.ne hex.symm
  change x/M^(j-k)+2^(e j)+1≤ y/M^(j-k)
  rw [hF1,hF2]
  exact hSep u hu v hv (lt_of_le_of_ne hUV hNe)

/-- Translate the exact intermediate-node gaps to physical leaves at
the original fine grid, not just a combinatorial child count. -/
theorem spBlockLeaf_gap {M k j q x y a z:ℕ}(hM:0<M)(hkj:k≤ j)
    (hx:a/M^k=x)(hy:z/M^k=y)
    (hSep:x/M^(j-k)+q+1≤ y/M^(j-k)):
    a+q*M^j≤ z:=by
  have ha:a/M^j=x/M^(j-k):=by rw [←hx,Nat.div_div_eq_div_mul,←pow_add,Nat.add_sub_of_le hkj]
  have hz:z/M^j=y/M^(j-k):=by rw [←hy,Nat.div_div_eq_div_mul,←pow_add,Nat.add_sub_of_le hkj]
  exact spPhysical_gap hM ha hz hSep

end
end R532
