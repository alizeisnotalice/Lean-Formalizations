module
public import R604.ActualMarkerExpansionReceiver

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

def physicalMarkerBudget (C:ℝ)(M E:ℕ):ℝ:=max 1 (C*((M*(E+1)^M:ℕ):ℝ))

theorem physicalMarkerBudget_ge_one (C:ℝ)(M E:ℕ):1≤physicalMarkerBudget C M E:=le_max_left _ _

/-- The actual bad set is the spectrum's true nearest-marker event.
For every original chain, the same chosen marker serves all
frequencies outside the event. Padding only adds zero coordinates,
so all real originals and arbitrary independent radii survive. -/
theorem actual_physical_marker_comparison (m n s:ℕ)(Q:ℕ[X]):
    ∃C:ℝ,0<C∧∃M:ℕ,∀{E:ℕ}
      (V:Fin s→Set (Ambient m))(S:Fin s→Ambient m→Set ℝ)
      (X:Fin s→ℕ→Ambient m→ℝ→Ambient n)(A:Fin s→ℕ→SAExpr ((m+1)+n))
      (hAS:∀i j,(A i j).size≤E)(hAD:∀i j,(A i j).degree≤E)
      (hA:∀i j,∀y:Ambient m,∀t:ℝ,∀v:Ambient n,
        (A i j).holds (concatAmbient (cadTuplePoint y ![t]) v)↔y∈V i∧t∈S i y∧v=X i j y t)
      (y:Ambient m)(hy:∀i,y∈V i)
      {a c:ℝ}(D:Fin s→FiberChainData n a c)(hac:a<c)
      (hDom:∀i,Ioo a c⊆S i y)(hX:∀i j,j≤(D i).b→∀t∈Ioo a c,X i j y t=(D i).X j t)
      {K:ℝ}(hK:1≤K)(hQ:K≤((Q.eval E:ℕ):ℝ))(dw:Fin s→ℕ→ℝ→ℝ)
      (hwDer:∀i j,j<(D i).b→∀x∈Ioo a c,HasDerivAt ((D i).w j) (dw i j x) x)
      (hRel:∀i j,j<(D i).b→∀x∈Ioo a c,|dw i j x/(D i).w j x|≤K/markerDistance a c x),
      ∀t∈Ioo a c,∀e∈Icc a c,0< |e-t| → |e-t|≤markerDistance a c t→
        Nonempty (MarkerComparisonExpansion n s n (fun i=>chainExtended (D i) 0 t)
          (physicalMarkerBudget C M E) (actualFiberMarkBad D t |e-t|)):=by
  have H:∀b:ℕ,∃C:ℝ,0<C∧∃M:ℕ,∀{E:ℕ}
      (V:Set (Ambient m))(S:Ambient m→Set ℝ)(X:ℕ→Ambient m→ℝ→Ambient n)
      (A:ℕ→SAExpr ((m+1)+n))
      (hAS:∀j,(A j).size≤E)(hAD:∀j,(A j).degree≤E)
      (hA:∀j,∀y:Ambient m,∀t:ℝ,∀v:Ambient n,
        (A j).holds (concatAmbient (cadTuplePoint y ![t]) v)↔y∈V∧t∈S y∧v=X j y t),
      ∀y∈V,∀{a c:ℝ}(D:FiberChainData n a c)(hac:a<c)(hb:D.b=b)
        (hDom:Ioo a c⊆S y)(hX:∀j≤D.b,∀t∈Ioo a c,X j y t=D.X j t)
        {K:ℝ}(hK:1≤K)(hQ:K≤((Q.eval E:ℕ):ℝ))(dw:ℕ→ℝ→ℝ)
        (hwDer:∀j<D.b,∀x∈Ioo a c,HasDerivAt (D.w j) (dw j x) x)
        (hRel:∀j<D.b,∀x∈Ioo a c,|dw j x/D.w j x|≤K/markerDistance a c x),
        ∀t∈Ioo a c,∀e∈Icc a c,0< |e-t| → |e-t|≤markerDistance a c t→
          ∃U:Fin n→Ambient n,∃q:Fin n→ℝ,D.X 0 t=∑j:Fin n,q j • U j∧
          ∀ξ:Ambient n,markerMonotone D t e ξ→∀j:Fin n,
            |q j*⟪ξ,U j⟫_ℝ|≤C*((M*(E+1)^M:ℕ):ℝ)*|⟪ξ,D.X 0 t⟫_ℝ|:=
    fun b=>actual_marker_single_expansion_uniform m n b Q
  choose C hC M hL using H
  let Ctot:=1+∑b∈Finset.range (n+1),C b
  let Mtot:=1+∑b∈Finset.range (n+1),M b
  have hCt:0<Ctot:=by unfold Ctot;positivity [show 0≤∑b∈Finset.range (n+1),C b from Finset.sum_nonneg (fun b hb=>(hC b).le)]
  refine ⟨Ctot,hCt,Mtot,?_⟩
  intro E V S X A hAS hAD hA y hy a c D hac hDom hX K hK hQ dw hwDer hRel t ht e he hρ hDist
  have hChoices:∀i:Fin s,∃U:Fin n→Ambient n,∃q:Fin n→ℝ,
      chainExtended (D i) 0 t=∑j:Fin n,q j • U j∧
      ∀ξ:Ambient n,ξ∉actualFiberMarkBad D t |e-t|→∀j:Fin n,
        |q j*⟪ξ,U j⟫_ℝ|≤physicalMarkerBudget Ctot Mtot E*|⟪ξ,chainExtended (D i) 0 t⟫_ℝ|:=by
    intro i
    let b:=(D i).b
    obtain ⟨U,q,hU,hGood⟩:=hL b (V i) (S i) (X i) (A i) (hAS i) (hAD i) (hA i)
      y (hy i) (D i) hac rfl (hDom i) (hX i) hK hQ (dw i) (hwDer i) (hRel i) t ht e he hρ hDist
    have hbi:b∈Finset.range (n+1):=Finset.mem_range.mpr ((D i).length_lt_dim hac |>.trans (Nat.lt_succ_self n))
    have hCM:C b≤Ctot:=by unfold Ctot;have H:=Finset.single_le_sum (f:=C) (fun b hb=>(hC b).le) hbi;linarith
    have hMM:M b≤Mtot:=by unfold Mtot;have H:=Finset.single_le_sum (f:=M) (fun _ _=>Nat.zero_le _) hbi;omega
    have hMul:(M b*(E+1)^M b:ℕ)≤Mtot*(E+1)^Mtot:=Nat.mul_le_mul hMM (Nat.pow_le_pow_right (Nat.succ_pos _) hMM)
    have hBound:C b*((M b*(E+1)^M b:ℕ):ℝ)≤physicalMarkerBudget Ctot Mtot E:=
      (mul_le_mul hCM (by exact_mod_cast hMul) (Nat.cast_nonneg _) hCt.le).trans (le_max_right _ _)
    refine ⟨U,q,?_,?_⟩
    · rwa [chainExtended_agrees (D i) hac 0 (Nat.zero_le _) ht]
    · intro ξ hξ j
      have hMono:markerMonotone (D i) t e ξ:=actual_sampling_good_monotone D hac ht hρ hDist ξ hξ i
      rw [chainExtended_agrees (D i) hac 0 (Nat.zero_le _) ht]
      exact (hGood ξ hMono j).trans (mul_le_mul_of_nonneg_right hBound (abs_nonneg _))
  choose U q hSum hGood using hChoices
  exact ⟨⟨U,q,hSum,fun ξ hξ i j=>hGood i ξ hξ j⟩⟩

end
end R604
