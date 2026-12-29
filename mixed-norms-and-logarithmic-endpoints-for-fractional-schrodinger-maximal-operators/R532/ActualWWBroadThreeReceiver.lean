module
public import R532.ActualWWCaseAReceiver
public import R532.ActualWWGlobalBFrameCompose
public import R532.ActualWWGlobalCFrameCompose
public import R532.ActualWWRecursiveReceiver

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 8000000

/-- True broad three-case recurrence on exactly the same uniform
frame. The only recursive hypotheses concern strictly coarser scales,
and all remaining input inequalities are explicit scalar budgets. -/
theorem ww_actual_broad_three_receiver {l n w N k M k₀:ℕ}
    {P:Finset GridPoint}{Y:GridPoint → Finset TubeLabel}{s A C η L ν c t:ℝ}
    {G:WWGlobalCellFrame l n w N k P Y s A C}{B:Finset (wwPhysicalCells n P Y)}
    (H:WWGlobalTaggedFrame G B η L ν c t)
    {s₀ Γ Γc ρ B₀ cA cB cC e e' K J₀ L₀ L₁ Jcol Mc Γfactor target:ℝ}
    (hw:3 ≤ w)(hN:0 < N)(hTotal:n+w=w*N)(hn:0 < n)
    (hη:0 < η)(hη1:η ≤ 1)(hν:0 < ν)(hν1:ν/4 ≤ 1)(hc:0 < c)
    (hLarge:2*(w:ℝ) ≤ Real.sqrt η*n)
    (ht:0 < t)(ht2:t<2)(hs:0 ≤ s)(hs1:s ≤ 1)(hs₀:0 ≤ s₀)(hs₀1:s₀ ≤ 1)
    (hK:1 ≤ K)(hJ₀:1 ≤ J₀)(hL:1 ≤ L)(hM:0 < M)(hk:0 < k₀)(hkEq:(k₀:ℝ)=(delta n)^(-s))
    (hΓ:1 ≤ Γ)(hΓc:0 < Γc)(hB:0 ≤ B₀)(hC:0 ≤ C)
    (hG:0 ≤ Γfactor)(hGamm:Γc ≤ Γfactor*Γ)
    (hcA:0 < cA)(hcB:0 ≤ cB)(hcC:0 ≤ cC)
    (hMc:0 < Mc)(hL₀:0 ≤ L₀)(hL₁:0 ≤ L₁)(hJcol:0 ≤ Jcol)(hMret:(M:ℝ) ≤ L₀*(k₀:ℝ)*Mc)
    (he:ν/4 ≤ e')(hBLoss:η+ν ≤ e')(hCLoss:η ≤ (Real.sqrt η/2)*(e'-ν/4))
    (D:NiceConfig (l+n) 0 1 C M)(hP:P⊆D.P)
    (F:GridPoint → Finset TubeLabel)(hF:∀p∈P,F p⊆D.rows p)(hY:∀p∈P,Y p⊆F p)
    (hMass:(M:ℝ)*D.P.card ≤ J₀*∑p∈P,((G.Z p).card:ℝ))
    (hBroad:(∑p∈P,((G.Z p).card:ℝ))/4 ≤ ∑Q∈B,(((G.F Q).R.card:ℝ)*k))
    (hKT:wwPointKT (delta (l+n)) t K D.P)
    (hUniform:∀p∈P,∀q∈wwGlobalParentSlopes n (F p),((F p).filter (fun T=>(coarseLabel n T).1=q)).card=k₀)
    (hAbs:∀p∈P,wwRowKT (delta (l+n)) (min t (2-t)) Γ (D.rows p))
    (hAbsCoarse:∀p∈P,∀q r:ℝ,delta l ≤ r → 
      (((wwGlobalParentSlopes n (F p)).filter (fun i:ℤ=>|delta l*(i:ℝ)-q| ≤ r)).card:ℝ) ≤ Γc*(r/delta l)^(min t (2-t)))
    (hRel:∀p∈P,wwRowCoarse ρ (delta (l+n)) s₀ B₀ (D.rows p))
    (hMult:∀q:GridPoint,∀v:TubeLabel,
      ((P.filter (fun p=>coarseLabel l p=q∧∃T∈Y p,localTube n l q T=v)).card:ℝ) ≤ 
        Jcol/(cA*(delta l)^e)*Real.sqrt (Γc*L₁/(Mc*(delta l)^t)))
    (hBInd:WWGlobalRecursiveAt l t (min t (2-t)) s₀ Γc (max ρ (delta l)) (2*B₀*(2*(J₀*(12*L)))) (C+4) cB e')
    (hCInd:∀j d₁:ℕ,0 < j → j ≤ n → delta j ≤ (delta n)^(Real.sqrt η/2) → 0 < d₁ → ∀Γ':ℝ,
       Γ'=wwGlobalCComposeGamma l (n-j) j C Γ k₀ d₁ (wwGlobalCFrameAclocal n w C η) s (min t (2-t)) → 1 ≤ Γ' → 
       WWGlobalRecursiveAt (l+(n-j)) t (min t (2-t)) s₀ Γ' (max ρ (delta l))
         (wwGlobalCRelative (C+4) d₁ (2*d₁) B₀ (2*wwGlobalCFrameMassLoss N (P.biUnion Y).card (J₀*(12*L))))
         ((C+2)*(2:ℝ)^w+11) cC e')
    (hTarget:0 ≤ target)
    (hAcoeff:target*((J₀*(12*L))*(49*(11+4*C))*Jcol*L*(2:ℝ)^w*Real.sqrt ((Γc/Γ)*L₁*L₀)) ≤ cA*(delta l)^e)
    (hBcoeff:target ≤ cB*((delta w)^(η+ν)/((1440*K*(2*(J₀*(12*L)))^2*(Γfactor+1))*(2*(J₀*(12*L)))))*(delta (l+n))^e')
    (hCcoeff:target ≤ cC*(wwGlobalCBlockGain n w c ((C+2)*(2:ℝ)^w+4) η/
      ((1440*K*(2*wwGlobalCFrameMassLoss N (P.biUnion Y).card (J₀*(12*L)))^2*(wwGlobalCComposeFactor C (wwGlobalCFrameAclocal n w C η)+1))*
        (2*wwGlobalCFrameMassLoss N (P.biUnion Y).card (J₀*(12*L)))))*(delta (l+n))^e'):
    target*wwIncidenceQuantity (delta (l+n)) t Γ M D.P.card ≤ D.U.card:=by
  classical
  obtain ⟨b,hb⟩:=ww_actual_tagged_mass H (zero_le_one.trans hL) hBroad
  let I:Finset (WWBroadIndex G B):=(Finset.univ).filter (fun i=>(H.F i).tag=b)
  have hI:∀i∈I,(H.F i).tag=b:=fun i hi=>(Finset.mem_filter.mp hi).2
  let J:=J₀*(12*L)
  have hJ:1 ≤ J:=by
    dsimp[J]
    have hL':1 ≤ 12*L:=by linarith
    exact one_le_mul_of_one_le_of_one_le hJ₀ hL'
  have hM':(M:ℝ)*D.P.card ≤ J*∑i∈I,H.weight i:=
    hMass.trans ((mul_le_mul_of_nonneg_left hb (zero_le_one.trans hJ₀)).trans_eq (by dsimp[J];ring))
  have hY':∀p∈P,Y p⊆D.rows p:=fun p hp=>(hY p hp).trans (hF p hp)
  have hβ:0 ≤ min t (2-t):=le_min ht.le (by linarith)
  have hQ:0 ≤ wwIncidenceQuantity (delta (l+n)) t Γ M D.P.card:=wwIncidenceQuantity_nonneg (Nat.cast_nonneg _)
  fin_cases b
  · have hA:=ww_actual_caseA_receiver H I hI hM hP hY' hC hs ht.le ht2.le (zero_le_one.trans hL)
      (zero_lt_one.trans_le hΓ) hΓc.le hMc hcA hL₀ hL₁ hJcol (zero_le_one.trans hJ) hkEq hMret hM' hMult
    let F₁:=J*(49*(11+4*C))*Jcol*L*(2:ℝ)^w*Real.sqrt ((Γc/Γ)*L₁*L₀)
    have hF₁:0 < F₁:=by
      have hpos:0 < wwIncidenceQuantity (delta (l+n)) t Γ M D.P.card:=mul_pos
        (Real.sqrt_pos.2 (by exact div_pos (mul_pos (by positivity:0 < (M:ℝ)^3) (Real.rpow_pos_of_pos (delta_pos _) _)) (zero_lt_one.trans_le hΓ)))
          (by exact_mod_cast Finset.card_pos.mpr D.P_pos)
      have hLHS:0 < cA*(delta l)^e*wwIncidenceQuantity (delta (l+n)) t Γ M D.P.card:=mul_pos (mul_pos hcA (Real.rpow_pos_of_pos (delta_pos _) _)) hpos
      by_contra! hh
      exact (not_le_of_gt hLHS) (hA.trans (mul_nonpos_of_nonpos_of_nonneg hh (Nat.cast_nonneg _)))
    apply (le_of_mul_le_mul_right ?_ hF₁)
    calc
      _=(target*F₁)*wwIncidenceQuantity (delta (l+n)) t Γ M D.P.card:=by ring
      _ ≤ _:= (mul_le_mul_of_nonneg_right hAcoeff hQ).trans (hA.trans_eq (by dsimp[F₁];ring))
  · have hB':=wwGlobal_caseB_frame_compose H hn ht ht2 hβ hs hs₀ hs₀1 hK hJ hM hk hkEq (zero_lt_one.trans_le hΓ) hΓc hG hGamm hB hC hcB hBLoss
      D hP F hF hY I hI hM' hKT hUniform hAbsCoarse hRel hBInd
    change _ ≤ _ at hB'
    exact (mul_le_mul_of_nonneg_right hBcoeff hQ).trans hB'
  · have hC':=wwGlobal_caseC_frame_compose H hw hN hTotal hη hη1 hν hν1 hc hLarge ht ht2 hs hs1 hs₀ hs₀1 hK hJ hM hk hkEq
      hΓ hB hC hcC he hCLoss D hP F hF hY I hI hM' hKT hUniform hAbs hRel hCInd
    exact (mul_le_mul_of_nonneg_right hCcoeff hQ).trans hC'

end
end R532.OS29
