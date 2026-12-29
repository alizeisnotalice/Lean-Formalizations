module
public import R532.ActualWWBroadThreeReceiver
public import R532.ActualWWRecursiveScalar

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 9000000

theorem ww_actual_broad_normalized {l n w N k M k₀:ℕ}
    {P:Finset GridPoint}{Y:GridPoint → Finset TubeLabel}{s A C η L ν c t:ℝ}
    {G:WWGlobalCellFrame l n w N k P Y s A C}{B:Finset (wwPhysicalCells n P Y)}
    (H:WWGlobalTaggedFrame G B η L ν c t)
    {s₀ Γ Γc ρ B₀ e K J₀ L₀ L₁ Jcol Mc Γfactor J qpen cbase:ℝ}
    (hw:3 ≤ w)(hN:0 < N)(hTotal:n+w=w*N)(hn:0 < n)
    (hη:0 < η)(hη1:η ≤ 1)(hν:0 < ν)(hν1:ν/4 ≤ 1)(hc:0 < c)
    (hLarge:2*(w:ℝ) ≤ Real.sqrt η*n)
    (ht:0 < t)(ht2:t<2)(hs:0 ≤ s)(hs1:s ≤ 1)(hs₀:0 ≤ s₀)(hs₀1:s₀ ≤ 1)
    (hK:1 ≤ K)(hJ₀:1 ≤ J₀)(hL:1 ≤ L)(hM:0 < M)(hk:0 < k₀)(hkEq:(k₀:ℝ)=(delta n)^(-s))
    (hΓ:1 ≤ Γ)(hΓc:0 < Γc)(hB:0 ≤ B₀)(hC:0 ≤ C)
    (hG:0 ≤ Γfactor)(hGamm:Γc ≤ Γfactor*Γ)
    (hcbase:0 < cbase)(hJ:1440 ≤ J)
    (hMc:0 < Mc)(hL₀:0 ≤ L₀)(hL₁:0 ≤ L₁)(hJcol:0 ≤ Jcol)(hMret:(M:ℝ) ≤ L₀*(k₀:ℝ)*Mc)
    (he:ν/4 ≤ (e/2))(hBLoss:η+ν ≤ (e/2))(hCLoss:η ≤ (Real.sqrt η/2)*(e/2-ν/4))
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
        Jcol/((cbase*J^(-qpen))*(delta l)^e)*Real.sqrt (Γc*L₁/(Mc*(delta l)^t)))
    (hBInd:WWGlobalRecursiveAt l t (min t (2-t)) s₀ Γc (max ρ (delta l)) (2*B₀*(2*(J₀*(12*L)))) (C+4)
      (cbase*K*J^(-qpen)*(delta l)^(e/2)) (e/2))
    (hCInd:∀j d₁:ℕ,0 < j → j ≤ n → delta j ≤ (delta n)^(Real.sqrt η/2) → 0 < d₁ → ∀Γ':ℝ,
       Γ'=wwGlobalCComposeGamma l (n-j) j C Γ k₀ d₁ (wwGlobalCFrameAclocal n w C η) s (min t (2-t)) → 1 ≤ Γ' →
       WWGlobalRecursiveAt (l+(n-j)) t (min t (2-t)) s₀ Γ' (max ρ (delta l))
         (wwGlobalCRelative (C+4) d₁ (2*d₁) B₀ (2*wwGlobalCFrameMassLoss N (P.biUnion Y).card (J₀*(12*L))))
         ((C+2)*(2:ℝ)^w+11) (cbase*K*J^(-qpen)*(delta (l+n))^(e/2)*(delta n)^(-Real.sqrt η*e/4)) (e/2))
    (hALoss:J^(qpen+31)*(delta n)^e≤1)
    (hBL:J^(qpen+60)*(delta n)^(e/2)≤1)
    (hCL:J^(qpen+60)*(delta n)^(Real.sqrt η*e/4-η)≤1)
    (hAcoef:(J₀*(12*L))*(49*(11+4*C))*Jcol*L*(2:ℝ)^w*Real.sqrt ((Γc/Γ)*L₁*L₀) ≤ J^(30:ℝ))
    (hMassB:J₀*(12*L) ≤ J^(10:ℝ))
    (hGammaF:Γfactor+1≤J)
    (hBg:1/J≤(delta w)^(η+ν))
    (hCg:1/J≤wwGlobalCBlockGain n w c ((C+2)*(2:ℝ)^w+4) η)
    (hMassC:wwGlobalCFrameMassLoss N (P.biUnion Y).card (J₀*(12*L))≤J^(12:ℝ))
    (hCf:wwGlobalCComposeFactor C (wwGlobalCFrameAclocal n w C η)+1≤J^(8:ℝ)*(delta n)^(-η)):
    J*cbase*(delta (l+n))^e*wwIncidenceQuantity (delta (l+n)) t Γ M D.P.card≤D.U.card:=by
  have hJ1:1≤J:=by linarith
  have hJM:0<J₀*(12*L):=by positivity [lt_of_lt_of_le zero_lt_one hJ₀,lt_of_lt_of_le zero_lt_one hL]
  have hJc:0<wwGlobalCFrameMassLoss N (P.biUnion Y).card (J₀*(12*L)):=by
    unfold wwGlobalCFrameMassLoss
    exact mul_pos (mul_pos hJM (by exact_mod_cast hN)) (by positivity)
  have hFC:0<wwGlobalCComposeFactor C (wwGlobalCFrameAclocal n w C η)+1:=by
    unfold wwGlobalCComposeFactor wwGlobalCFrameAclocal
    positivity [delta_pos (n+w)]
  have hA':J*cbase*(delta (l+n))^e*((J₀*(12*L))*(49*(11+4*C))*Jcol*L*(2:ℝ)^w*Real.sqrt ((Γc/Γ)*L₁*L₀))≤
      (cbase*J^(-qpen))*(delta l)^e:=
    ww_actual_A_coefficient hJ1 (delta_pos n) (delta_pos (l+n)) (delta_pos l) hcbase.le (by positivity) (delta_add _ _) hAcoef
      (by convert hALoss using 1 <;> ring)
  have hB':J*cbase*(delta (l+n))^e ≤ (cbase*K*J^(-qpen)*(delta l)^(e/2))*
       ((delta w)^(η+ν)/((1440*K*(2*(J₀*(12*L)))^2*(Γfactor+1))*(2*(J₀*(12*L)))))*(delta (l+n))^(e/2):=by
    simpa only [mul_one] using (wwGlobal_normalized_B_scalar hJ hK (delta_pos n) (delta_pos l) (delta_add l n)
      hcbase.le (show 0≤(1:ℝ) by norm_num) hJM (by positivity : 0<Γfactor+1) hBg hMassB hGammaF hBL le_rfl)
  have hC':J*cbase*(delta (l+n))^e ≤ (cbase*K*J^(-qpen)*(delta (l+n))^(e/2)*(delta n)^(-Real.sqrt η*e/4))*
        (wwGlobalCBlockGain n w c ((C+2)*(2:ℝ)^w+4) η/
        ((1440*K*(2*wwGlobalCFrameMassLoss N (P.biUnion Y).card (J₀*(12*L)))^2*(wwGlobalCComposeFactor C (wwGlobalCFrameAclocal n w C η)+1))*
          (2*wwGlobalCFrameMassLoss N (P.biUnion Y).card (J₀*(12*L)))))*(delta (l+n))^(e/2):=by
    simpa only [mul_one] using (wwGlobal_normalized_C_scalar hJ hK (delta_pos n) (delta_pos (l+n)) hη.le hcbase.le (show 0≤(1:ℝ) by norm_num)
      hJc hFC hCg hMassC hCf hCL le_rfl)
  exact ww_actual_broad_three_receiver H hw hN hTotal hn hη hη1 hν hν1 hc hLarge ht ht2 hs hs1 hs₀ hs₀1 hK hJ₀ hL hM hk hkEq
    hΓ hΓc hB hC hG hGamm (by positivity) (by positivity [delta_pos l]) (by positivity [delta_pos (l+n),delta_pos n]) hMc hL₀ hL₁ hJcol hMret he hBLoss hCLoss
    D hP F hF hY hMass hBroad hKT hUniform hAbs hAbsCoarse hRel hMult hBInd hCInd (by positivity [delta_pos (l+n)]) hA' hB' hC'

end
end R532.OS29
