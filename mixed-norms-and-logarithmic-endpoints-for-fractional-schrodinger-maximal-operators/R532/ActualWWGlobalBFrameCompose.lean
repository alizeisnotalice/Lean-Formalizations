module
public import R532.ActualWWGlobalBCompose
public import R532.ActualWWGlobalRetainRows

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- The B branch on the very same actual globally tagged frame.
No independent choice of fine rows or physical shade union. -/
theorem wwGlobal_caseB_frame_compose {l n w N k M k₀:ℕ}
    {P:Finset GridPoint}{Y:GridPoint → Finset TubeLabel}{s A C η L ν c t:ℝ}
    {G:WWGlobalCellFrame l n w N k P Y s A C}{B:Finset (wwPhysicalCells n P Y)}
    (H:WWGlobalTaggedFrame G B η L ν c t)
    {β s₀ Γ Γc ρ B₀ cRec e K J Γfactor:ℝ}
    (hn:0<n)(ht:0<t)(ht2:t<2)(hβ:0 ≤ β)(hs:0 ≤ s)(hs₀:0 ≤ s₀)(hs₀1:s₀ ≤ 1)
    (hK:1 ≤ K)(hJ:1 ≤ J)(hM:0<M)(hk:0<k₀)(hkEq:(k₀:ℝ)=(delta n)^(-s))
    (hΓ:0<Γ)(hΓc:0<Γc)(hG:0 ≤ Γfactor)(hGamm:Γc ≤ Γfactor*Γ)
    (hB:0 ≤ B₀)(hC:0 ≤ C)(hcRec:0 ≤ cRec)(hLoss:η+ν ≤ e)
    (D:NiceConfig (l+n) 0 1 C M)(hP:P⊆D.P)
    (F:GridPoint → Finset TubeLabel)(hF:∀p ∈ P,F p⊆D.rows p)(hY:∀p ∈ P,Y p⊆F p)
    (I:Finset (WWBroadIndex G B))(hI:∀i ∈ I,(H.F i).tag=1)
    (hMass:(M:ℝ)*D.P.card ≤ J*∑i∈I,H.weight i)
    (hKT:∀q:GridPoint,∀r:ℝ,delta (l+n) ≤ r → ((D.P.filter (fun p=>gridDist (delta (l+n)) q p ≤ r)).card:ℝ) ≤ K*(r/delta (l+n))^t)
    (hUniform:∀p ∈ P,∀a ∈ wwGlobalParentSlopes n (F p),((F p).filter (fun T=>(coarseLabel n T).1=a)).card=k₀)
    (hAbs:∀p ∈ P,∀a r:ℝ,delta l ≤ r → (((wwGlobalParentSlopes n (F p)).filter (fun i:ℤ=>|delta l*(i:ℝ)-a| ≤ r)).card:ℝ)
      ≤ Γc*(r/delta l)^β)
    (hRel:∀p ∈ P,∀a r:ℝ,ρ ≤ r → (((D.rows p).filter (fun T=>|gridX (delta (l+n)) T-a| ≤ r)).card:ℝ)
      ≤ B₀*r^s₀*(D.rows p).card)
    (hInd:WWGlobalRecursiveAt l t β s₀ Γc (max ρ (delta l)) (2*B₀*(2*J)) (C+4) cRec e):
    cRec*((delta w)^(η+ν)/((1440*K*(2*J)^2*(Γfactor+1))*(2*J)))*(delta (l+n))^e*
        wwGlobalQuantity (delta (l+n)) t Γ M D.P.card ≤ D.U.card:=by
  let V:=H.rows I
  have hVF:∀p ∈ P,V p⊆F p:=fun p hp=>(H.rows_sub I p).trans ((G.Z_sub p hp).trans (hY p hp))
  have hMass':(M:ℝ)*D.P.card ≤ J*∑p∈P,((V p).card:ℝ):=by rw [H.rows_mass I];exact hMass
  have hU:P.biUnion Y⊆D.U:=by
    intro T hT
    obtain ⟨p,hp,hT⟩:=Finset.mem_biUnion.mp hT
    exact D.row_sub p (hP hp) (hF p hp (hY p hp hT))
  have hDense:∀p ∈ P,∀T ∈ (V p).image (coarseLabel n),(delta (n+w))^(-(3*s+t)/2+(η+ν)) ≤ ((tubeFiber n D.U T).card:ℝ):=by
    intro p hp T hT
    have H':=ww_actual_caseB_density H I hI p T hT
    have hSub:wwPhysicalCellRow n (fun _=>P.biUnion Y) T (0,0)⊆tubeFiber n D.U T:=Finset.filter_subset_filter _ hU
    rw [show -(3*s+t)/2+(η+ν)=-(3*s+t)/2+η+ν by ring]
    exact H'.trans (by exact_mod_cast Finset.card_le_card hSub)
  exact wwGlobal_caseB_from_mass l n w M k₀ hn ht ht2 hβ hs hs₀ hs₀1 hK hJ hM hk hkEq hΓ hΓc hG hGamm hB hC hcRec hLoss
    D P hP F V hF hVF hMass' hKT hUniform hAbs hRel hDense hInd

end
end R532.OS29
