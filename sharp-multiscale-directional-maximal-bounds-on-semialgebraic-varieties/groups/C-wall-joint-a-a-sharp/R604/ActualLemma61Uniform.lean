module
public import R604.ActualFarCoefficientJoint

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

def cadMarkerFullBudgetPoly (m n b:ℕ):ℕ[X]:=
  1+cadNearMarkerBudgetPoly n (b+1)+cadFarMarkerJointBudgetPoly m n b+cadFarCoefficientBudgetPoly m n b

def markerMonotone {n:ℕ}{a c:ℝ}(D:FiberChainData n a c)(t e:ℝ)(ξ:Ambient n):Prop:=
  MonotoneOn (fun s=>|⟪ξ,chainExtended D 0 s⟫_ℝ|) (Ioo (t-|e-t|) (t+|e-t|))∨
  AntitoneOn (fun s=>|⟪ξ,chainExtended D 0 s⟫_ℝ|) (Ioo (t-|e-t|) (t+|e-t|))

def markerFullConstant {m n b E:ℕ}(C K:ℝ):ℝ:=
  (1+((b:ℝ)+1)*(((cadFarUniformConstantPoly m n).eval E:ℕ):ℝ))^b*(20*K)^b*C

/-- Original one-marker Lemma 6.1, including both genuine near and
far expansions, their actual joint semialgebraic graphs, polynomial
choice count and complexity, complete frequency quantifiers, and
the same original prepared interval endpoints in every translation.
The far basis graph is independent of both t and e. The near basis
is the actual original normalized columns at e. The choice of all
formula labels precedes the universally quantified tested frequency. -/
theorem actual_lemma_6_1_uniform_full {m n b E:ℕ}
    (V:Set (Ambient m))(S:Ambient m→Set ℝ)(X:ℕ→Ambient m→ℝ→Ambient n)
    (A:ℕ→SAExpr ((m+1)+n))
    (hAS:∀j,(A j).size≤E)(hAD:∀j,(A j).degree≤E)
    (hA:∀j,∀y:Ambient m,∀t:ℝ,∀v:Ambient n,
      (A j).holds (concatAmbient (cadTuplePoint y ![t]) v)↔y∈V∧t∈S y∧v=X j y t):
    ∃C:ℝ,0<C∧∃G:SAExpr (MarkerLinearDim m n (b+1)),
      ∃L:Finset (SAExpr (FarWitnessDim m n b)),
      L.card+1≤(cadMarkerFullBudgetPoly m n b).eval E∧
      G.size≤(cadMarkerFullBudgetPoly m n b).eval E∧G.degree≤(cadMarkerFullBudgetPoly m n b).eval E∧
      (∀B∈L,cadVectorFiberGraph (n:=m+2) (m:=Fintype.card (FarWitnessSlots n b)) B∧
        B.size≤(cadMarkerFullBudgetPoly m n b).eval E∧B.degree≤(cadMarkerFullBudgetPoly m n b).eval E∧
        (cadFarCoefficientFormula B (A 0)).size≤(cadMarkerFullBudgetPoly m n b).eval E∧
        (cadFarCoefficientFormula B (A 0)).degree≤(cadMarkerFullBudgetPoly m n b).eval E)∧
      ∀y∈V,∀{a c:ℝ}(D:FiberChainData n a c)(hac:a<c)(hb:D.b=b)
        (hDom:Ioo a c⊆S y)(hX:∀j≤D.b,∀t∈Ioo a c,X j y t=D.X j t)
        {K:ℝ}(hK:1≤K)(dw:ℕ→ℝ→ℝ)
        (hwDer:∀j<D.b,∀x∈Ioo a c,HasDerivAt (D.w j) (dw j x) x)
        (hRel:∀j<D.b,∀x∈Ioo a c,|dw j x/D.w j x|≤K/markerDistance a c x),
        ∀t∈Ioo a c,∀e∈Icc a c,0< |e-t| → |e-t|≤markerDistance a c t→
          (∃w:MarkerLinearSlots n (b+1)→ℝ,
            G.holds (concatAmbient (cadTuplePoint y ![t,e]) (namedPoint w))∧
            (∀u:MarkerLinearSlots n (b+1)→ℝ,G.holds (concatAmbient (cadTuplePoint y ![t,e]) (namedPoint u))→u=w)∧
            (∀j:Fin (b+1),markerReadU w j=X j.val y e)∧
            D.X 0 t=∑j:Fin (b+1),markerReadA w j • markerReadU w j∧
            ∀ξ:Ambient n,markerMonotone D t e ξ→∀j:Fin (b+1),
              |markerReadA w j*⟪ξ,markerReadU w j⟫_ℝ|≤markerFullConstant (m:=m) (n:=n) (b:=b) (E:=E) C K*|⟪ξ,D.X 0 t⟫_ℝ|)∨
          (∃B∈L,∃w:FarWitnessSlots n b→ℝ,
            B.holds (concatAmbient (cadTuplePoint y ![a,c]) (namedPoint w))∧
            ∃v:FarCoefficientSlots n b→ℝ,
              (cadFarCoefficientFormula B (A 0)).holds (concatAmbient (cadTuplePoint y ![a,c,t]) (namedPoint v))∧
              (∀u:FarCoefficientSlots n b→ℝ,(cadFarCoefficientFormula B (A 0)).holds
                (concatAmbient (cadTuplePoint y ![a,c,t]) (namedPoint u))→u=v)∧
              farCoeffOld v=w∧markerReadU (farCoeffLinear v)=farBasisRead w (Fin.last b)∧
              D.X 0 t=∑j:Fin (b+1),markerReadA (farCoeffLinear v) j • markerReadU (farCoeffLinear v) j∧
              ∀ξ:Ambient n,markerMonotone D t e ξ→∀j:Fin (b+1),
                |markerReadA (farCoeffLinear v) j*⟪ξ,markerReadU (farCoeffLinear v) j⟫_ℝ|≤
                  markerFullConstant (m:=m) (n:=n) (b:=b) (E:=E) C K*|⟪ξ,D.X 0 t⟫_ℝ|):=by
  obtain ⟨C₁,hC₁,G,hGS,hGD,hNear⟩:=actual_near_marker_joint (b:=b) V S X A hAS hAD hA
  obtain ⟨C₂,hC₂,L,hL,hLP,hFar⟩:=actual_far_marker_joint (b:=b) V S X A hAS hAD hA
  let C:=max C₁ C₂
  have hC:0<C:=hC₁.trans_le (le_max_left _ _)
  have hbgt:(cadMarkerFullBudgetPoly m n b).eval E=
    1+(cadNearMarkerBudgetPoly n (b+1)).eval E+(cadFarMarkerJointBudgetPoly m n b).eval E+
      (cadFarCoefficientBudgetPoly m n b).eval E:=by simp [cadMarkerFullBudgetPoly,add_assoc]
  refine ⟨C,hC,G,L,?_,?_,?_,?_,?_⟩
  · rw [hbgt];omega
  · rw [hbgt];omega
  · rw [hbgt];omega
  · intro B hB
    obtain ⟨hBG,hBS,hBD⟩:=hLP B hB
    have H:=cadFarCoefficientFormula_bound B (A 0) hBS hBD (hAS 0) (hAD 0)
    rw [hbgt]
    exact ⟨hBG,by omega,by omega,by have Hs:=H.1;omega,by have Hd:=H.2;omega⟩
  intro y hy a c D hac hb hDom hX K hK dw hwDer hRel t ht e he hρ hDist
  let T:ℝ:=(((cadFarUniformConstantPoly m n).eval E:ℕ):ℝ)
  have hT:0≤T:=Nat.cast_nonneg _
  have hR:1≤1+((b:ℝ)+1)*T:=by nlinarith [Nat.cast_nonneg (α:=ℝ) b]
  have hK':1≤20*K:=by linarith
  have hProd:1≤(1+((b:ℝ)+1)*T)^b*(20*K)^b:=by
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) (one_le_pow₀ hK')
  by_cases hSmall:|e-t|≤markerDistance a c t/(20*K)
  · left
    obtain ⟨w,hw,hUnique,hXw,hUW,hExp,hBound⟩:=hNear y hy D hac hb hDom hX hK dw hwDer hRel t ht e hρ hSmall
    refine ⟨w,hw,hUnique,?_,hExp,?_⟩
    · intro j
      have he':e∈Ioo a c:=(marker_near_interval ht hK hρ hSmall e ⟨by linarith [neg_abs_le (e-t)],by linarith [le_abs_self (e-t)]⟩).1
      rw [hUW j,hX j.val (by rw [hb];omega) e he']
    · intro ξ hMono j
      apply (hBound ξ hMono j).trans
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      calc
        C₁≤C:=le_max_left _ _
        _≤(1+((b:ℝ)+1)*T)^b*(20*K)^b*C:=by nth_rw 1 [←one_mul C];exact mul_le_mul_of_nonneg_right hProd hC.le
        _=_:=rfl
  · right
    obtain ⟨B,hB,w,hw,P,hPU,hBound⟩:=hFar y hy D hac hb hDom hX hK dw hwDer hRel t ht
    obtain ⟨v,hv,hUnique,hOld,hXv,hUv,hAv⟩:=far_coefficient_joint_unique D V S (X 0) (A 0) (hA 0)
      y hy hDom (fun s hs=>hX 0 (Nat.zero_le _) s hs) B (hLP B hB).1 w hw P hPU t ht
    refine ⟨B,hB,w,hw,v,hv,hUnique,hOld,hUv.trans hPU,?_,?_⟩
    · rw [hAv,hUv];exact P.expansion t ht
    · intro ξ hMono j
      rw [hAv,hUv]
      have H:=hBound (e:=e) (lt_of_not_ge hSmall) ξ hMono j
      rw [chainExtended_agrees D hac 0 (Nat.zero_le _) ht] at H
      apply H.trans
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      unfold markerFullConstant
      exact mul_le_mul_of_nonneg_left (le_max_right C₁ C₂) (by positivity [show 0≤K by linarith])

end
end R604
