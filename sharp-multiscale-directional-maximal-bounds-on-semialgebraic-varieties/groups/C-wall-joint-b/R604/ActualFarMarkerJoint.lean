module
public import R604.ActualFarWitnessSelection
public import R604.ActualMarkerFarScale
public import R604.ActualQuantitativeFiniteVectorGraphs

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 3000000

def cadFarMarkerJointBudgetPoly (m n b:ℕ):ℕ[X]:=
  (cadVectorGraphBudgetPoly (m+2) (Fintype.card (FarWitnessSlots n b))).comp
    ((cadFarWitnessBudgetPoly n b).comp (X+cadFarUniformWitnessPoly m n))

/-- Genuine joint semialgebraic far-marker choices across every
parameter y and all original prepared intervals. The chosen
graph and point in its singleton fiber are fixed before ξ.
There are polynomially many formulas, with polynomial description
complexity, via exact finite vector fiber CAD. -/
theorem actual_far_marker_joint {m n b E:ℕ}
    (V:Set (Ambient m))(S:Ambient m→Set ℝ)(X:ℕ→Ambient m→ℝ→Ambient n)
    (A:ℕ→SAExpr ((m+1)+n))
    (hAS:∀j,(A j).size≤E)(hAD:∀j,(A j).degree≤E)
    (hA:∀j,∀y:Ambient m,∀t:ℝ,∀v:Ambient n,
      (A j).holds (concatAmbient (cadTuplePoint y ![t]) v)↔y∈V∧t∈S y∧v=X j y t):
    ∃C:ℝ,0<C∧∃L:Finset (SAExpr (FarWitnessDim m n b)),
      L.card≤(cadFarMarkerJointBudgetPoly m n b).eval E∧
      (∀B∈L,cadVectorFiberGraph (n:=m+2) (m:=Fintype.card (FarWitnessSlots n b)) B∧
        B.size≤(cadFarMarkerJointBudgetPoly m n b).eval E∧B.degree≤(cadFarMarkerJointBudgetPoly m n b).eval E)∧
      ∀y∈V,∀{a c:ℝ}(D:FiberChainData n a c)(hac:a<c)(hb:D.b=b)
        (hDom:Ioo a c⊆S y)(hX:∀j≤D.b,∀t∈Ioo a c,X j y t=D.X j t)
        {K:ℝ}(hK:1≤K)(dw:ℕ→ℝ→ℝ)
        (hwDer:∀j<D.b,∀x∈Ioo a c,HasDerivAt (D.w j) (dw j x) x)
        (hRel:∀j<D.b,∀x∈Ioo a c,|dw j x/D.w j x|≤K/markerDistance a c x),
        ∀t∈Ioo a c,∃B∈L,∃w:FarWitnessSlots n b→ℝ,
          B.holds (concatAmbient (cadTuplePoint y ![a,c]) (namedPoint w))∧
          ∃P:FarBasisPacket D 0 (b+1),P.U=farBasisRead w (Fin.last b)∧
          ∀{e:ℝ},markerDistance a c t/(20*K)< |e-t| →∀ξ:Ambient n,
          (MonotoneOn (fun s=>|⟪ξ,chainExtended D 0 s⟫_ℝ|) (Ioo (t-|e-t|) (t+|e-t|))∨
           AntitoneOn (fun s=>|⟪ξ,chainExtended D 0 s⟫_ℝ|) (Ioo (t-|e-t|) (t+|e-t|)))→
          ∀i:Fin (b+1),|P.A i t*⟪ξ,P.U i⟫_ℝ|≤
            (1+((b:ℝ)+1)*(((cadFarUniformConstantPoly m n).eval E:ℕ):ℝ))^b*(20*K)^b*C*
              |⟪ξ,chainExtended D 0 t⟫_ℝ|:=by
  have H:∀j:ℕ,∃B:SAExpr (AffineColumnParameters m n+5),
      B.size≤(cadFarUniformWitnessPoly m n).eval E∧B.degree≤(cadFarUniformWitnessPoly m n).eval E∧
      ∃C:Ambient m→Ambient n→ℝ→ℝ→ℝ→ℝ→ℝ→Finset ℝ,
        (∀y∈V,∀v q a c l r,(C y v q a c l r).card≤(cadFarUniformCardPoly m n).eval E∧
          ∀z:ℝ,B.holds (cadTuplePoint (cadAffineParameterPoint y v q) ![a,c,l,r,z])↔z∈C y v q a c l r)∧
        ∀y∈V,∀v:Ambient n,∀q a c l r:ℝ,a<c→Ioo a c⊆S y→Ioo a c⊆Ioo l r→
          (∀t∈Ioo a c,DifferentiableAt ℝ (fun s=>q+⟪v,X j y s⟫_ℝ) t)→
          ∀t∈Ioo a c,∃z∈C y v q a c l r,
            |q+⟪v,X j y t⟫_ℝ-z|≤(((cadFarUniformConstantPoly m n).eval E:ℕ):ℝ)*
              markerDistance l r t*|deriv (fun s=>q+⟪v,X j y s⟫_ℝ) t|:=
    fun j=>actual_far_uniform_translation_candidates V S (X j) (A j) (hAS j) (hAD j) (hA j)
  choose B hBS hBD Cset hC hT using H
  let Z:=cadFarWitnessFormula (b:=b) A B
  let E':=E+(cadFarUniformWitnessPoly m n).eval E
  have hZ:=cadFarWitnessFormula_bound (b:=b) (E:=E') A B
    (fun j hj=>⟨(hAS j).trans (by unfold E';omega),(hAD j).trans (by unfold E';omega)⟩)
    (fun j hj=>⟨(hBS j).trans (by unfold E';omega),(hBD j).trans (by unfold E';omega)⟩)
  obtain ⟨L,hLC,hLP,hCov⟩:=actual_quantitative_finite_vector_graphs (m+2) (Fintype.card (FarWitnessSlots n b))
    ((cadFarWitnessBudgetPoly n b).eval E') Z hZ.1 hZ.2
  have hBudget:(cadFarMarkerJointBudgetPoly m n b).eval E=
    (cadVectorGraphBudgetPoly (m+2) (Fintype.card (FarWitnessSlots n b))).eval ((cadFarWitnessBudgetPoly n b).eval E'):=by
    simp [cadFarMarkerJointBudgetPoly,E',Polynomial.eval_comp]
  obtain ⟨C,hCp,hScalar⟩:=actual_marker_far_scalar n b
  refine ⟨C,hCp,L,by rw [hBudget];exact hLC,?_,?_⟩
  · intro G hG
    rw [hBudget]
    have H:=hLP G hG
    exact ⟨H.1,H.2.2.1,H.2.2.2⟩
  intro y hy a c D hac hb hDom hX K hK dw hwDer hRel t ht
  let T:Set (FarWitnessSlots n b→ℝ):={w|FarWitnessRelation A B y a c w}
  have ht₀:(a+c)/2∈Ioo a c:=⟨by linarith,by linarith⟩
  have hMid:∀w∈T,∀k:Fin (b+1),farMidRead w k=D.X (b-k.val) ((a+c)/2):=by
    intro w hw k
    -- Extract the actual midpoint graph value, not any free selected vector.
    have H':=(hA (b-k.val) y _ _).mp (((farWitnessRelation_steps A B y a c w).mp hw).1 k)
    rw [H'.2.2,hX _ (by rw [hb];exact Nat.sub_le ..) _ ht₀]
  have hC':∀j≤b,∀v:Ambient n,∀q z:ℝ,
    (B j).holds (cadTuplePoint (cadAffineParameterPoint y v q) ![a,c,a,c,z])↔z∈Cset j y v q a c a c:=
      fun j hj v q z=>(hC j y hy v q a c a c).2 z
  have hFin:T.Finite:=far_witness_finite D hac hb A B y T (fun w hw=>hw) hMid _ hC'
  have hFin':Set.Finite {w:Ambient (Fintype.card (FarWitnessSlots n b))|Z.holds (concatAmbient (cadTuplePoint y ![a,c]) w)}:=by
    apply (hFin.image namedPoint).subset
    intro w hw
    refine ⟨namedRead w,?_,namedPoint_read w⟩
    apply (cadFarWitnessFormula_exact A B y a c (namedRead w)).mp
    rw [namedPoint_read]
    exact hw
  let H:ℝ:=((cadFarUniformConstantPoly m n).eval E:ℕ)
  have hTr:∀j≤b,∀v:Ambient n,∀q:ℝ,∀df:ℝ→ℝ,
      (∀t∈Ioo a c,HasDerivAt (fun t=>q+⟪v,D.X j t⟫_ℝ) (df t) t)→
      ∀t∈Ioo a c,∃z∈Cset j y v q a c a c,|q+⟪v,D.X j t⟫_ℝ-z|≤H*markerDistance a c t*|df t|:=by
    intro j hj v q df hd s hs
    have hd':∀u∈Ioo a c,HasDerivAt (fun t=>q+⟪v,X j y t⟫_ℝ) (df u) u:=by
      intro u hu
      apply (hd u hu).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
      rw [hX j (by rwa [hb]) x hx]
    obtain ⟨z,hz,hzB⟩:=hT j y hy v q a c a c hac hDom (subset_rfl) (fun u hu=>(hd' u hu).differentiableAt) s hs
    refine ⟨z,hz,?_⟩
    simpa [H,hX j (by rwa [hb]) s hs,(hd' s hs).deriv] using hzB
  obtain ⟨w,hw,P,hPU,hPG⟩:=far_witness_select_good D hac hb A B y
    (fun j hj=>(hA j y _ _).mpr ⟨hy,hDom ht₀,(hX j (by rwa [hb]) _ ht₀).symm⟩)
    _ hC' (show 0≤(H:ℝ) by dsimp [H]; exact_mod_cast (Nat.zero_le _)) hTr t ht
  have hZ':Z.holds (concatAmbient (cadTuplePoint y ![a,c]) (namedPoint w)):=(cadFarWitnessFormula_exact A B y a c w).mpr hw
  obtain ⟨G,hG,hGw⟩:=hCov (cadTuplePoint y ![a,c]) hFin' (namedPoint w) hZ'
  refine ⟨G,hG,w,hGw,P,hPU,?_⟩
  intro e hFar ξ hMono i
  have hS:=hScalar D hac hb ht hK hFar dw hwDer hRel ξ hMono
  have hS':∀j≤D.b,markerScale D t (markerDistance a c t) j*|⟪ξ,D.X j t⟫_ℝ|≤
      ((20*K)^b*C)*|⟪ξ,D.X 0 t⟫_ℝ|:=by
    intro j hj
    simpa [chainExtended_agrees D hac j hj ht,chainExtended_agrees D hac 0 (Nat.zero_le _) ht] using hS j hj
  have hM:0≤(20*K)^b*C:=by positivity [show 0≤K by linarith]
  have Hgood:=hPG _ hM ξ hS' i
  simpa [FarBasisPacket.good,markerScale_zero,chainExtended_agrees D hac 0 (Nat.zero_le _) ht,H,mul_assoc] using Hgood

end
end R604
