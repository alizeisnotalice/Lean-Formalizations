module
public import R532.ActualCFJLZAncestorCounts

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

/-- Actual slope count transfer through the dyadic maximizing midpoints,
where at each point there is at most one selected J for each I. The two
exponents in (2.14),(2.17) are handled by separate applications. -/
theorem projection_slope_window_count {α:Type*}(T:BetaFrequencyTree)
    (G:Finset FrequencyNode){r:ℕ}(hr:r ≤ T.depth)(hG:∀I ∈ G,T.validNode I ∧ I.1=r)
    {β Λ c:ℝ}(hβ:0 ≤ β)(hΛ:0 ≤ Λ)(hc:0<c)
    (hCap:∀J,T.validNode J  →  r ≤ J.1  → 
      ((G.filter (fun I=>T.ancestor I J)).card:ℝ) ≤ Λ*(1/T.scale J.1)^β)
    (L:Finset α)(node:α → FrequencyNode)(ν v:α → ℝ)
    (hnode:∀i ∈ L,node i ∈ G)(hInj:Set.InjOn node ↑L)
    (hNear:∀i ∈ L,|ν i-T.center r (node i).2| ≤ 6/T.scale r)
    (hCurv:∀i ∈ L,∀j ∈ L,c*|ν i-ν j| ≤ |v i-v j|)
    (x ρ:ℝ)(hρ:0<ρ):
    ((L.filter (fun i=>v i ∈ Icc x (x+ρ))).card:ℝ) ≤ 
      2*Λ*((T.branching:ℝ)*(12+1/c)*max ρ (1/T.scale r))^β:=by
  let F:=L.filter (fun i=>v i ∈ Icc x (x+ρ))
  let M:=max ρ (1/T.scale r)
  let s:=(12+1/c)*M
  have hM:0<M:=hρ.trans_le (le_max_left _ _)
  have hInv:0<1/c:=by positivity
  have hs:1/T.scale r ≤ s:=by
    calc
      _ ≤ M:=le_max_right _ _
      _ ≤ s:=by unfold s; nlinarith only [mul_nonneg hM.le hInv.le,hM]
  have hNearPair:∀i ∈ F,∀j ∈ F,|T.center r (node i).2-T.center r (node j).2| ≤ s:=by
    intro i hi j hj
    have hIL: i ∈ L:=(Finset.mem_filter.mp hi).1
    have hJL: j ∈ L:=(Finset.mem_filter.mp hj).1
    have hVi: v i ∈ Icc x (x+ρ):=(Finset.mem_filter.mp hi).2
    have hVj: v j ∈ Icc x (x+ρ):=(Finset.mem_filter.mp hj).2
    have hv:|v i-v j| ≤ ρ:=abs_le.mpr ⟨by linarith [hVi.1,hVj.2],by linarith [hVj.1,hVi.2]⟩
    have hcν:|ν i-ν j| ≤ ρ/c:=(le_div_iff₀ hc).mpr (by linarith only [hCurv i hIL j hJL,hv,show |ν i-ν j| *c=c*|ν i-ν j| by ring])
    have H:|T.center r (node i).2-T.center r (node j).2| ≤ 
      |ν i-T.center r (node i).2|+|ν i-ν j|+|ν j-T.center r (node j).2|:=by
      calc
        _=|- (ν i-T.center r (node i).2)+(ν i-ν j)+(ν j-T.center r (node j).2)|:=by congr 1;ring
        _ ≤ |- (ν i-T.center r (node i).2)+(ν i-ν j)|+|ν j-T.center r (node j).2|:=abs_add_le _ _
        _ ≤ _:=by rw [←abs_neg (ν i-T.center r (node i).2)];exact add_le_add (abs_add_le _ _) le_rfl
    have Hs:6/T.scale r+ρ/c+6/T.scale r ≤ s:=by
      unfold s
      have hA:=mul_le_mul_of_nonneg_left (le_max_right ρ (1/T.scale r)) (by norm_num:0 ≤ (12:ℝ))
      have hB:=div_le_div_of_nonneg_right (le_max_left ρ (1/T.scale r)) hc.le
      change 12*(1/T.scale r) ≤ 12*M at hA
      change ρ/c ≤ M/c at hB
      linarith only [hA,hB,show 12*(1/T.scale r)=6/T.scale r+6/T.scale r by ring,
        show (12+1/c)*M=12*M+M/c by ring]
    linarith only [H, hNear i hIL,hNear j hJL,hcν,Hs]
  by_cases hF:F.Nonempty
  · obtain ⟨i0,hi0,hMin⟩:=Finset.exists_min_image F (fun i=>T.center r (node i).2) hF
    let a:=T.center r (node i0).2
    have hsub:F.image node⊆G.filter (fun I=>T.center I.1 I.2 ∈ Icc a (a+s)):=by
      intro I hI
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hI
      have hN:=hnode i (Finset.mem_filter.mp hi).1
      apply Finset.mem_filter.mpr
      refine ⟨hN,?_⟩
      rw [(hG _ hN).2]
      have h1:=hMin i hi
      have h2:=abs_le.mp (hNearPair i hi i0 hi0)
      exact ⟨h1,by unfold a; linarith only [h2.2]⟩
    have hcard:(F.image node).card=F.card:=Finset.card_image_of_injOn (fun _ hi _ hj he=>hInj ((Finset.mem_filter.mp hi).1) ((Finset.mem_filter.mp hj).1) he)
    have hh: (F.card:ℝ) ≤ ((G.filter (fun I=>T.center I.1 I.2 ∈ Icc a (a+s))).card:ℝ):=by
      rw [←hcard]
      exact_mod_cast Finset.card_le_card hsub
    apply hh.trans
    have H:=betaNode_window_count T G hr hG hβ hΛ hCap a s hs
    convert H using 2 <;> unfold s M <;> ring
  · have h0:F=∅:=Finset.not_nonempty_iff_eq_empty.mp hF
    change (F.card:ℝ) ≤ _
    rw [h0,Finset.card_empty,Nat.cast_zero]
    positivity

theorem projection_slope_separated {α:Type*}(T:BetaFrequencyTree)
    (L:Finset α)(node:α → FrequencyNode)(ν v:α → ℝ){r:ℕ}{c S δ:ℝ}
    (hc:0<c)(hS:0<S)(hA:T.scale r ≤ 12*S)(hδ:10*δ ≤ 88*c/(12*S))
    (hLevel:∀i ∈ L,(node i).1=r)(hmod:∀i ∈ L,∀j ∈ L,(node i).2%25=(node j).2%25)
    (hInj:Set.InjOn node ↑L)
    (hNear:∀i ∈ L,|ν i-T.center r (node i).2| ≤ 6/T.scale r)
    (hCurv:∀i ∈ L,∀j ∈ L,c*|ν i-ν j| ≤ |v i-v j|):
    ∀i ∈ L,∀j ∈ L,i≠j → 10*δ ≤ |v i-v j|:=by
  intro i hi j hj hne
  have hI:=hLevel i hi
  have hJ:=hLevel j hj
  have hN:node i≠node j:=fun he=>hne (hInj hi hj he)
  have hn1:=hNear i hi
  have hn2:=hNear j hj
  rw [←hI] at hn1
  rw [←hJ] at hn2
  have H:=betaNode_mod25_midpoint_sep T (hI.trans hJ.symm) (hmod i hi j hj) hN hn1 hn2
  rw [hI] at H
  have HH:=mul_le_mul_of_nonneg_left H hc.le
  have H1:88*c/(12*S) ≤ c*(88/T.scale r):=by
    rw [show 88*c/(12*S)=c*(88/(12*S)) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (T.scale_pos r) hA) hc.le
  exact hδ.trans (H1.trans (HH.trans (hCurv i hi j hj)))

end R532.CFJLZSelection
