module
public import R604.ActualFarBasisBackward

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section

/-- Complete far-marker basis induction on a genuine normalized
chain with the scalar logarithmic-derivative/translation
preparations. All coefficients are independent of the tested
frequency and all basis vectors independent of t and e. -/
theorem actual_far_marker_prepared (n b:ℕ):
    ∃C:ℝ,0<C∧∀{a c:ℝ}(D:FiberChainData n a c)(hac:a<c)(hb:D.b=b)
      (L:ℕ)(hL:1≤L){K H:ℝ}(hK:1≤K)(hH:0≤H)
      (hTranslate:FarScalarTranslation D L H)
      (dw:ℕ→ℝ→ℝ)
      (hwDer:∀j<D.b,∀x∈Ioo a c,HasDerivAt (D.w j) (dw j x) x)
      (hRel:∀j<D.b,∀x∈Ioo a c,|dw j x/D.w j x|≤K/markerDistance a c x),
      ∃Q:Finset (FarBasisPacket D 0 (b+1)),Q.card≤L^(b*(b+1))∧
      ∀t∈Ioo a c,∃P∈Q,∀{e:ℝ},markerDistance a c t/(20*K) < |e-t| →
       ∀ξ:Ambient n,
        (MonotoneOn (fun s=>|⟪ξ,chainExtended D 0 s⟫_ℝ|) (Ioo (t-|e-t|) (t+|e-t|))∨
         AntitoneOn (fun s=>|⟪ξ,chainExtended D 0 s⟫_ℝ|) (Ioo (t-|e-t|) (t+|e-t|)))→
         ∀i:Fin (b+1),|P.A i t*⟪ξ,P.U i⟫_ℝ|≤
           (1+((b:ℝ)+1)*H)^b*(20*K)^b*C*|⟪ξ,chainExtended D 0 t⟫_ℝ|:=by
  obtain ⟨C,hC,HC⟩:=actual_marker_far_scalar n b
  refine ⟨C,hC,?_⟩
  intro a c D hac hb L hL K H hK hH hTranslate dw hwDer hRel
  obtain ⟨Q,hQ,HQ⟩:=actual_far_basis_backward D hac L hL hH hTranslate b 0 (by simpa using hb.symm)
  refine ⟨Q,hQ,?_⟩
  intro t ht
  obtain ⟨P,hP,hGood⟩:=HQ t ht
  refine ⟨P,hP,?_⟩
  intro e hFar ξ hMono i
  have HH:=HC D hac hb ht hK hFar dw hwDer hRel ξ hMono
  have hScalar:∀k≤D.b,markerScale D t (markerDistance a c t) k*|⟪ξ,D.X k t⟫_ℝ|≤
      ((20*K)^b*C)*|⟪ξ,D.X 0 t⟫_ℝ|:=by
    intro k hk
    simpa only [chainExtended_agrees D hac k hk ht,chainExtended_agrees D hac 0 (Nat.zero_le _) ht] using HH k hk
  have H0:=hGood ((20*K)^b*C) (by positivity) ξ hScalar i
  rw [markerScale_zero,one_mul,hb,←chainExtended_agrees D hac 0 (Nat.zero_le _) ht] at H0
  exact H0.trans_eq (by ring)

end
end R604
