module
public import R604.ActualNearMarkerFormula

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- Exact graph of the true near-marker basis and its UNIQUE
linear coefficients on every prepared interval. Its one Boolean
formula has polynomial complexity and uses only actual column graphs. -/
theorem actual_near_marker_joint_uniform (m n b:ℕ):
    ∃C:ℝ,0<C∧∀{E:ℕ}
    (V:Set (Ambient m))(S:Ambient m→Set ℝ)(X:ℕ→Ambient m→ℝ→Ambient n)
    (A:ℕ→SAExpr ((m+1)+n))
    (hAS:∀j,(A j).size≤E)(hAD:∀j,(A j).degree≤E)
    (hA:∀j,∀y:Ambient m,∀t:ℝ,∀v:Ambient n,
      (A j).holds (concatAmbient (cadTuplePoint y ![t]) v)↔y∈V∧t∈S y∧v=X j y t),
    ∃G:SAExpr (MarkerLinearDim m n (b+1)),
      G.size≤(cadNearMarkerBudgetPoly n (b+1)).eval E∧G.degree≤(cadNearMarkerBudgetPoly n (b+1)).eval E∧
      ∀y∈V,∀{a c:ℝ}(D:FiberChainData n a c)(hac:a<c)(hb:D.b=b)
        (hDom:Ioo a c⊆S y)(hX:∀j≤D.b,∀t∈Ioo a c,X j y t=D.X j t)
        {K:ℝ}(hK:1≤K)(dw:ℕ→ℝ→ℝ)
        (hwDer:∀j<D.b,∀x∈Ioo a c,HasDerivAt (D.w j) (dw j x) x)
        (hRel:∀j<D.b,∀x∈Ioo a c,|dw j x/D.w j x|≤K/markerDistance a c x),
        ∀t∈Ioo a c,∀e:ℝ,0< |e-t| →|e-t|≤markerDistance a c t/(20*K)→
          ∃w:MarkerLinearSlots n (b+1)→ℝ,
            G.holds (concatAmbient (cadTuplePoint y ![t,e]) (namedPoint w))∧
            (∀u:MarkerLinearSlots n (b+1)→ℝ,G.holds (concatAmbient (cadTuplePoint y ![t,e]) (namedPoint u))→u=w)∧
            markerReadX w=D.X 0 t∧(∀j:Fin (b+1),markerReadU w j=D.X j.val e)∧
            D.X 0 t=∑j:Fin (b+1),markerReadA w j • markerReadU w j∧
            ∀ξ:Ambient n,
              (MonotoneOn (fun s=>|⟪ξ,chainExtended D 0 s⟫_ℝ|) (Ioo (t-|e-t|) (t+|e-t|))∨
               AntitoneOn (fun s=>|⟪ξ,chainExtended D 0 s⟫_ℝ|) (Ioo (t-|e-t|) (t+|e-t|)))→
              ∀j:Fin (b+1),|markerReadA w j*⟪ξ,markerReadU w j⟫_ℝ|≤C*|⟪ξ,D.X 0 t⟫_ℝ|:=by
  obtain ⟨C,hC,hNear⟩:=actual_marker_near n b
  refine ⟨C,hC,?_⟩
  intro E V S X A hAS hAD hA
  have hG:=cadNearMarkerFormula_bound (p:=b+1) A hAS hAD
  refine ⟨cadNearMarkerFormula A,hG.1,hG.2,?_⟩
  intro y hy a c D hac hb hDom hX K hK dw hwDer hRel t ht e he hSmall
  have he' : e∈Ioo a c:=(marker_near_interval ht hK he hSmall e ⟨by linarith [neg_abs_le (e-t)],by linarith [le_abs_self (e-t)]⟩).1
  obtain ⟨hExp,hBd⟩:=hNear D hac hb ht hK he hSmall dw hwDer hRel
  let U:Fin (b+1)→Ambient n:=fun j=>D.X j.val e
  let q:Fin (b+1)→ℝ:=fun j=>chainCoefficient D (fun _=>e) j.val 0 t
  let w:=markerLinearPack (D.X 0 t) U q
  have hXw:markerReadX w=D.X 0 t:=markerLinearPack_X _ _ _
  have hUw:markerReadU w=U:=markerLinearPack_U _ _ _
  have hAw:markerReadA w=q:=markerLinearPack_A _ _ _
  have hSum:D.X 0 t=∑j:Fin (b+1),q j • U j:=by
    rw [chainExtended_agrees D hac 0 (Nat.zero_le _) ht] at hExp
    have hE:∀j∈Finset.range (D.b+1),chainExtended D j e=D.X j e:=by
      intro j hj
      exact chainExtended_agrees D hac j (by have H:=Finset.mem_range.mp hj;omega) he'
    rw [Finset.sum_congr rfl (fun j hj=>by rw [hE j hj]),hb] at hExp
    have hFin:=Fin.sum_univ_eq_sum_range (fun j:ℕ=>chainCoefficient D (fun _=>e) j 0 t • D.X j e) (n:=b+1)
    exact hExp.trans hFin.symm
  have hw:(cadNearMarkerFormula A).holds (concatAmbient (cadTuplePoint y ![t,e]) (namedPoint w)):=by
    apply (cadNearMarkerFormula_exact A y t e w).mpr
    rw [hXw,hUw,hAw]
    refine ⟨(hA 0 y t _).mpr ⟨hy,hDom ht,(hX 0 (Nat.zero_le _) t ht).symm⟩,?_,hSum⟩
    intro j
    exact (hA j.val y e _).mpr ⟨hy,hDom he',(hX j.val (by rw [hb];omega) e he').symm⟩
  refine ⟨w,hw,?_,hXw,?_,?_,?_⟩
  · intro u hu
    have H:=(cadNearMarkerFormula_exact A y t e u).mp hu
    have hXu:markerReadX u=D.X 0 t:=((hA 0 y t _).mp H.1).2.2.trans (hX 0 (Nat.zero_le _) t ht)
    have hUu:markerReadU u=U:=by
      funext j
      exact ((hA j.val y e _).mp (H.2.1 j)).2.2.trans (hX j.val (by rw [hb];omega) e he')
    have hInd:FarBasisIndependent U:=by
      subst b
      exact fun a ha=>D.independent_columns e he' a ha
    have hAu:markerReadA u=q:=farBasisLinearMap_injective hInd (by
      change (∑j,markerReadA u j • U j)=∑j,q j • U j
      rw [hUu] at H
      exact H.2.2.symm.trans (hXu.trans hSum))
    rw [←markerLinearPack_eta u,hXu,hUu,hAu]
  · intro j
    rw [hUw]
  · rw [hUw,hAw];exact hSum
  · intro ξ hMono j
    rw [hAw,hUw]
    have H:=hBd ξ hMono j.val (by rw [hb];omega)
    rw [chainExtended_agrees D hac j.val (by rw [hb];omega) he',
      chainExtended_agrees D hac 0 (Nat.zero_le _) ht] at H
    exact H

end
end R604
