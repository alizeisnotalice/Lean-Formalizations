module
public import R532.ActualSPAncestorCount
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

/-- The fine children at one actual level occupy distinct q-bins,
even across distinct parents: q divides the physical parent width. -/
theorem spNode_qbin_inj {T N k:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (hP:spProfile T N S b e)(hk:k<N):
    ((wwNodeSet (2^T) S k:Set ℕ).InjOn (fun i=>i/2^(e k))):=by
  let M:=2^T
  let q:=2^(e k)
  let R:=2^(T-e k)
  have hq:0<q:=by dsimp[q];positivity
  have hM:q*R=M:=by dsimp[q,R,M];rw [←pow_add,Nat.add_sub_of_le (hP k hk).2.1]
  intro x hx y hy hxy
  change x/q=y/q at hxy
  have he:x/M=y/M:=by
    rw [←hM,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,hxy]
  let p:=x/M
  have hp:p∈wwNodeSet M S (k+1):=by rw [←spNode_parent_image];exact Finset.mem_image_of_mem _ hx
  have hShape:=(hP k hk).2.2 p hp
  let B:Finset ℕ:=(wwNodeSet M S k).filter (fun i=>i/M=p)
  have hxB:x∈B:=Finset.mem_filter.mpr ⟨hx,rfl⟩
  have hyB:y∈B:=Finset.mem_filter.mpr ⟨hy,he.symm⟩
  by_cases hb:b k=0
  · have hC:B.card=1:=by change B.card=2^(0:ℕ);rw [←hb];exact hShape.2.2.1
    exact Finset.card_le_one.mp hC.le x hxB y hyB
  · by_contra! hn
    have hSep:=(hShape.2.2.2.2.2 (by omega)).2.1
    rcases lt_or_gt_of_ne hn with h|h
    · have hL:=hSep x hxB y hyB h
      have hU:=spParent_gap_bound hq (p:=x/q) rfl hxy.symm
      change 4*q≤ y-x at hL
      omega
    · have hL:=hSep y hyB x hxB h
      have hU:=spParent_gap_bound hq (p:=y/q) rfl hxy
      change 4*q≤ x-y at hL
      omega

theorem spParity_q_gap {q x y:ℕ}(hq:0<q)(hxy:x<y)
    (hBin:x/q≠y/q)(hParity:(x/q)%2=(y/q)%2):
    x+q+1≤ y:=by
  have hmono:x/q≤ y/q:=Nat.div_le_div_right hxy.le
  have h1:=Nat.mod_add_div (x/q) 2
  have h2:=Nat.mod_add_div (y/q) 2
  have hGap:x/q+2≤ y/q:=by omega
  have HX:=Nat.mod_add_div x q
  have HY:=Nat.mod_add_div y q
  have hR:=Nat.mod_lt x hq
  have hMul:=Nat.mul_le_mul_left q hGap
  rw [Nat.mul_add] at hMul
  omega

/-- True parity thinning at the intermediate q-scale, retaining
an exact half power-of-two count, or the unique node. -/
theorem spMid_choose {T N k a:ℕ}{S B:Finset ℕ}{b e:ℕ→ℕ}
    (hP:spProfile T N S b e)(hk:k<N)(hBS:B⊆wwNodeSet (2^T) S k)
    (hCard:B.card=2^a):
    ∃V⊆B,V.card=2^(a-1)∧
      ∀x∈V,∀y∈V,x<y→ x+2^(e k)+1≤ y:=by
  let q:=2^(e k)
  have hq:0<q:=by dsimp[q];positivity
  have hInj:=spNode_qbin_inj hP hk
  let B₀:=B.filter (fun i=>(i/q)%2=0)
  let B₁:=B.filter (fun i=>(i/q)%2≠0)
  have hC:B₀.card+B₁.card=B.card:=Finset.card_filter_add_card_filter_not (s:=B) (fun i=>(i/q)%2=0)
  have hTarget:0<2^(a-1):=by positivity
  have hChoose : ∃V₀:Finset ℕ,V₀⊆B∧2^(a-1)≤ V₀.card∧∀x∈V₀,∀y∈V₀,(x/q)%2=(y/q)%2:=by
    by_cases h:a=0
    · have hB:B.card=1:=by rw [hCard,h,pow_zero]
      obtain ⟨x,hx⟩:=Finset.card_pos.mp (by omega:0<B.card)
      refine ⟨{x},Finset.singleton_subset_iff.mpr hx,by simp [h],?_⟩
      simp
    · have hpow:2^a=2*2^(a-1):=by
        rw [←pow_succ']
        congr 1;omega
      have hBig:2^(a-1)≤ B₀.card∨2^(a-1)≤ B₁.card:=by rw [hCard,hpow] at hC;omega
      rcases hBig with h0|h1
      · exact ⟨B₀,Finset.filter_subset _ _,h0,fun x hx y hy=>(Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm⟩
      · refine ⟨B₁,Finset.filter_subset _ _,h1,?_⟩
        intro x hx y hy
        have H1: (x/q)%2≠0:=(Finset.mem_filter.mp hx).2
        have H2: (y/q)%2≠0:=(Finset.mem_filter.mp hy).2
        omega
  obtain ⟨V₀,hV₀,hVCard,hParity⟩:=hChoose
  obtain ⟨V,hV,hVC⟩:=Finset.exists_subset_card_eq hVCard
  refine ⟨V,hV.trans hV₀,hVC,?_⟩
  intro x hx y hy hxy
  have hxB:=hV₀ (hV hx)
  have hyB:=hV₀ (hV hy)
  have hBin:x/q≠y/q:=fun H=>hxy.ne (hInj (hBS hxB) (hBS hyB) H)
  exact spParity_q_gap hq hxy hBin (hParity x (hV hx) y (hV hy))

/-- Separation of actual physical leaf intervals under separated
intermediate ancestor indices, at the same physical scale. -/
theorem spPhysical_gap {M k q u v x y:ℕ}(hM:0<M)(hu:u/M^k=x)(hv:v/M^k=y)
    (hGap:x+q+1≤ y):u+q*M^k≤ v:=by
  have hPow:0<M^k:=by positivity
  have huU:u<(x+1)*M^k:=(Nat.div_lt_iff_lt_mul hPow).1 (by omega)
  have hvL:y*M^k≤ v:=(Nat.le_div_iff_mul_le hPow).1 hv.ge
  have H:=Nat.mul_le_mul_right (M^k) hGap
  rw [Nat.add_mul,Nat.add_mul,one_mul] at H
  rw [Nat.add_mul,one_mul] at huU
  omega

end
end R532
