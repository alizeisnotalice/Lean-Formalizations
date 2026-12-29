module
public import R532.ActualSPBranchPair
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spBranchShape (T b e:ℕ)(B:Finset ℕ):Prop:=
  b≤T∧e≤T∧B.card=2^b∧B.card≤2^(T-e)∧
  (b=0→ e=T)∧
  (0<b→4≤e∧
    (∀x∈B,∀y∈B,x<y → 4*2^e≤ y-x)∧∃x∈B,∃y∈B,x<y∧y-x<8*2^e)

theorem spParent_gap_bound {M p x y:ℕ}(hM:0<M)(hx:x/M=p)(hy:y/M=p):
    y-x<M:=by
  have H1:=Nat.mod_add_div x M
  have H2:=Nat.mod_add_div y M
  have H3:=Nat.mod_lt x hM
  have H4:=Nat.mod_lt y hM
  rw [hx] at H1
  rw [hy] at H2
  omega

theorem spParent_cap {T e p:ℕ}(he:e≤T)(B:Finset ℕ)
    (hParent:∀x∈B,x/2^T=p)
    (hSep:∀x∈B,∀y∈B,x<y → 4*2^e≤ y-x):
    B.card≤2^(T-e):=by
  let q:=2^e
  let K:=2^(T-e)
  have hq:0<q:=by dsimp[q];positivity
  have hK:0<K:=by dsimp[K];positivity
  have hM:q*K=2^T:=by dsimp[q,K];rw [←pow_add,Nat.add_sub_of_le he]
  let U:=B.image (fun i=>i/q)
  have hInj:((B:Set ℕ).InjOn (fun i=>i/q)):=by
    intro x hx y hy h
    by_contra! hn
    rcases lt_or_gt_of_ne hn with hxy|hyx
    · have H:=spParent_gap_bound hq (p:=x/q) rfl h.symm
      have HS:=hSep x hx y hy hxy
      change 4*q≤ y-x at HS
      omega
    · have H:=spParent_gap_bound hq (p:=y/q) rfl h
      have HS:=hSep y hy x hx hyx
      change 4*q≤ x-y at HS
      omega
  have hEq:U.card=B.card:=Finset.card_image_of_injOn hInj
  have hSub:U⊆U.filter (fun u=>u/K=p):=by
    intro u hu
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hu
    exact Finset.mem_filter.mpr ⟨hu,by rw [Nat.div_div_eq_div_mul,hM];exact hParent x hx⟩
  rw [←hEq]
  exact (Finset.card_le_card hSub).trans (wwTree_parent_degree K hK U p)

/-- Child spacing and branch count are compatible with the actual
parent size; the geometric scale is not an independent choice. -/
theorem spParent_shape_actual {T p:ℕ}{S:Finset ℕ}(hS:S.Nonempty)
    (hParent:∀i∈S,i/2^T=p):
    ∃b e:ℕ,∃B⊆S,spBranchShape T b e B∧S.card≤ 128*B.card:=by
  obtain ⟨b,e,B,hBS,hB,hLoss,hSh⟩:=spBranch_pair_actual hS
  have hCard:B.card≤2^T:=by
    apply (Finset.card_le_card (t:=S.filter (fun i=>i/2^T=p)) (fun i hi=>Finset.mem_filter.mpr ⟨hBS hi,hParent i (hBS hi)⟩)).trans
    exact wwTree_parent_degree _ (by positivity) S p
  have hb:b≤T:=(Nat.pow_le_pow_iff_right (by norm_num)).1 (hB ▸ hCard)
  rcases hSh with hb0|⟨hbPos,he4,hSep,x,hx,y,hy,hxy,hHi⟩
  · refine ⟨b,T,B,hBS,⟨hb,le_rfl,hB,by rw [hB,hb0,Nat.sub_self,pow_zero],fun _=>rfl,?_⟩,hLoss⟩
    omega
  · have hLow:=hSep x hx y hy hxy
    have hG:=spParent_gap_bound (M:=2^T) (by positivity) (hParent x (hBS hx)) (hParent y (hBS hy))
    have hE:2^e≤2^T:=by omega
    have he:e≤T:=(Nat.pow_le_pow_iff_right (by norm_num)).1 hE
    have hCap:=spParent_cap he B (fun i hi=>hParent i (hBS hi)) hSep
    exact ⟨b,e,B,hBS,⟨hb,he,hB,hCap,fun h=>False.elim ((Nat.ne_of_gt hbPos) h),
      fun _=>⟨he4,hSep,x,hx,y,hy,hxy,hHi⟩⟩,hLoss⟩

end
end R532
