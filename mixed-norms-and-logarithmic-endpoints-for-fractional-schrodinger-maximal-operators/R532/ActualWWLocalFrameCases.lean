module
public import R532.ActualWWBroadNormalized
public import R532.ActualWWNarrowReceiver
public import R532.ActualWWGlobalBroadCells

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 12000000

theorem ww_actual_local_frame_cases {l n w N k M k₀:ℕ}
    {P:Finset GridPoint}{Y:GridPoint  →  Finset TubeLabel}{s A C η L ν c t:ℝ}
    (G:WWGlobalCellFrame l n w N k P Y s A C)
    {a JN:ℕ}{s₀ Γ Γc ρ B₀ e K J₀ L₀ L₁ Jcol Mc Γfactor J qpen cbase:ℝ}
    (hw:3  ≤  w)(hN:0  <  N)(hTotal:n+w=w*N)(hn:0  <  n)
    (hη:0  <  η)(hη1:η  ≤  1)(hν:0  <  ν)(hν1:ν/4  ≤  1)(hc:0  <  c)
    (hLarge:2*(w:ℝ)  ≤  Real.sqrt η*n)
    (ht:0  <  t)(ht2:t < 2)(hs:0  ≤  s)(hs1:s  ≤  1)(hs₀:0  ≤  s₀)(hs₀1:s₀  ≤  1)
    (hK:1  ≤  K)(hJ₀:1  ≤  J₀)(hL:1  ≤  L)(hM:0  <  M)(hk:0  <  k₀)(hkEq:(k₀:ℝ)=(delta n)^(-s))
    (hkSmall:0 < k)(hΓ:1  ≤  Γ)(hΓc:0  <  Γc)(hB:0  ≤  B₀)(hC:0  ≤  C)
    (hG:0  ≤  Γfactor)(hGamm:Γc  ≤  Γfactor*Γ)
    (hcbase:0  <  cbase)(hJ:1440  ≤  J)
    (hMc:0  <  Mc)(hL₀:0  ≤  L₀)(hL₁:0  ≤  L₁)(hJcol:0  ≤  Jcol)(hMret:(M:ℝ)  ≤  L₀*(k₀:ℝ)*Mc)
    (he:ν/4  ≤  (e/2))(hBLoss:η+ν  ≤  (e/2))(hCLoss:η  ≤  (Real.sqrt η/2)*(e/2-ν/4))
    (D:NiceConfig (l+n) 0 1 C M)(hP:P ⊆ D.P)
    (F:GridPoint  →  Finset TubeLabel)(hF:∀p ∈ P,F p ⊆ D.rows p)(hY:∀p ∈ P,Y p ⊆ F p)
    (hMass:(M:ℝ)*D.P.card  ≤  J₀*∑p ∈ P,((G.Z p).card:ℝ))
    (hKT:wwPointKT (delta (l+n)) t K D.P)
    (hUniform:∀p ∈ P,∀q ∈ wwGlobalParentSlopes n (F p),((F p).filter (fun T=>(coarseLabel n T).1=q)).card=k₀)
    (hAbsD:∀p ∈ D.P,wwRowKT (delta (l+n)) (min t (2-t)) Γ (D.rows p))
    (hAbsCoarse:∀p ∈ P,∀q r:ℝ,delta l  ≤  r  →  
      (((wwGlobalParentSlopes n (F p)).filter (fun i:ℤ=>|delta l*(i:ℝ)-q|  ≤  r)).card:ℝ)  ≤  Γc*(r/delta l)^(min t (2-t)))
    (hRelD:∀p ∈ D.P,wwRowCoarse ρ (delta (l+n)) s₀ B₀ (D.rows p))
    (hMult:∀q:GridPoint,∀v:TubeLabel,
      ((P.filter (fun p=>coarseLabel l p=q ∧ ∃T ∈ Y p,localTube n l q T=v)).card:ℝ)  ≤ 
        Jcol/((cbase*J^(-qpen))*(delta l)^e)*Real.sqrt (Γc*L₁/(Mc*(delta l)^t)))
    (hBInd:WWGlobalRecursiveAt l t (min t (2-t)) s₀ Γc (max ρ (delta l)) (2*B₀*(2*(J₀*(12*L)))) (C+4)
      (cbase*K*J^(-qpen)*(delta l)^(e/2)) (e/2))
    (hCInd:∀j d₁:ℕ,0  <  j  →  j  ≤  n  →  delta j  ≤  (delta n)^(Real.sqrt η/2)  →  0  <  d₁  →  ∀Γ':ℝ,
       Γ'=wwGlobalCComposeGamma l (n-j) j C Γ k₀ d₁ (wwGlobalCFrameAclocal n w C η) s (min t (2-t))  →  1  ≤  Γ'  → 
       WWGlobalRecursiveAt (l+(n-j)) t (min t (2-t)) s₀ Γ' (max ρ (delta l))
         (wwGlobalCRelative (C+4) d₁ (2*d₁) B₀ (2*wwGlobalCFrameMassLoss N (P.biUnion Y).card (J₀*(12*L))))
         ((C+2)*(2:ℝ)^w+11) (cbase*K*J^(-qpen)*(delta (l+n))^(e/2)*(delta n)^(-Real.sqrt η*e/4)) (e/2))
    (hALoss:J^(qpen+31)*(delta n)^e ≤ 1)
    (hBL:J^(qpen+60)*(delta n)^(e/2) ≤ 1)
    (hCL:J^(qpen+60)*(delta n)^(Real.sqrt η*e/4-η) ≤ 1)
    (hAcoef:(J₀*(12*L))*(49*(11+4*C))*Jcol*L*(2:ℝ)^w*Real.sqrt ((Γc/Γ)*L₁*L₀)  ≤  J^(30:ℝ))
    (hMassB:J₀*(12*L)  ≤  J^(10:ℝ))
    (hGammaF:Γfactor+1 ≤ J)
    (hBg:1/J ≤ (delta w)^(η+ν))
    (hCg:1/J ≤ wwGlobalCBlockGain n w c ((C+2)*(2:ℝ)^w+4) η)
    (hMassC:wwGlobalCFrameMassLoss N (P.biUnion Y).card (J₀*(12*L)) ≤ J^(12:ℝ))
    (hCf:wwGlobalCComposeFactor C (wwGlobalCFrameAclocal n w C η)+1 ≤ J^(8:ℝ)*(delta n)^(-η))
    (ha:a ≤ l+n)(hApos:0 < a)(hJN:2*C+3 ≤ JN)
    (hRecN:∀μ k':ℕ,0 < μ → 0 < k' → ∀E:NiceConfig (l+n-a) 0 1 (C+2) k',
      wwPointKT (delta (l+n-a)) t K E.P  → 
      (∀p ∈ E.P,wwRowKT (delta (l+n-a)) (min t (2-t)) (2*Γ/((μ:ℝ)*(delta a)^(min t (2-t)))) (E.rows p))  → 
      (∀p ∈ E.P,wwRowCoarse (max ρ (delta (l+n-a))) (delta (l+n-a)) s₀ (8*B₀*(2*J₀)*((Nat.log 2 M:ℝ)+1)) (E.rows p))  → 
      (cbase*J^(-qpen))*(delta (l+n-a))^e*wwIncidenceQuantity (delta (l+n-a)) t (2*Γ/((μ:ℝ)*(delta a)^(min t (2-t)))) k' E.P.card ≤ E.U.card)
    (hρ:0 ≤ ρ)
    (hNcoef:(2*(2*J₀))^3*(4*((Nat.log 2 M:ℝ)+1)^3)*((2*JN+1:ℕ)^2:ℝ) ≤ J^(40:ℝ))
    (hNL:J^(qpen+41)*(delta a)^e ≤ 1)
    (hPrepare:∀B:Finset (wwPhysicalCells n P Y),
      (∀Q ∈ B,∃p ∈ (G.F Q).R,∃S ⊆ (G.F Q).Z p,S.Nonempty ∧ (k:ℝ) ≤ 4*S.card ∧ 
        ∀T ∈ S,∃q ∈ (G.F Q).R,T ∈ (G.F Q).Z q  ∧  delta a/2 ≤ |gridY (delta (l+n)) q-gridY (delta (l+n)) p|)  → 
      Nonempty (WWGlobalTaggedFrame G B η L ν c t)):
    J*cbase*(delta (l+n))^e*wwIncidenceQuantity (delta (l+n)) t Γ M D.P.card ≤ D.U.card:=by
  have hJ1:1 ≤ J:=by linarith
  have hβ:0 ≤ min t (2-t):=le_min ht.le (by linarith)
  have hβ1:min t (2-t) ≤ 1:=by by_cases ht':t ≤ 1  <;> linarith [min_le_left t (2-t),min_le_right t (2-t)]
  have hY':∀p ∈ P,G.Z p ⊆ D.rows p:=fun p hp=>(G.Z_sub p hp).trans ((hY p hp).trans (hF p hp))
  obtain ⟨U,hU,hShade,hTag⟩:=ww_actual_variable_broad_narrow (delta (l+n)) (delta a/2) P G.Z
  rcases hTag with hNarrow|hBroad
  · let V:=fun p=>G.Z p∩U
    have hVS:∀p ∈ P,V p ⊆ G.Z p:=fun p hp=>Finset.inter_subset_left
    have hN':∀T ∈ P.biUnion V,wwNarrowFiber (delta (l+n)) (delta a) P G.Z T:=by
      intro T hT
      obtain ⟨p,hp,hTV⟩:=Finset.mem_biUnion.mp hT
      have H:=hNarrow T (Finset.mem_inter.mp hTV).2
      rwa[show 2*(delta a/2)=delta a by ring] at H
    have hL':1 ≤ 2*J₀:=by linarith
    have hMass':(M:ℝ)*D.P.card ≤ (2*J₀)*∑p ∈ P,((V p).card:ℝ):=
      hMass.trans (by
        calc
          _ = (2*J₀)*((∑p∈P,((G.Z p).card:ℝ))/2):=by ring
          _ ≤ _:=mul_le_mul_of_nonneg_left hShade (by positivity))
    have hh:a+(l+n-a)=l+n:=by omega
    let E:NiceConfig (a+(l+n-a)) 0 1 C M:=
      {P:=D.P,U:=D.U,rows:=D.rows,P_pos:=D.P_pos,P_box:=by rw[hh];exact D.P_box,
        row_sub:=D.row_sub,row_card:=D.row_card,row_inc:=by rw[hh];exact D.row_inc,
        row_nc:=by rw[hh];exact D.row_nc}
    have hAbsAll:∀p ∈ D.P,wwRowKT (delta (l+n)) (min t (2-t)) Γ (D.rows p):=hAbsD
    have H:=ww_actual_narrow_receiver (n:=a) (m:=l+n-a) (J:=JN)
      E hM hC hJN hL' hβ hβ1 (min_le_left _ _) hs₀ hs₀1 hB hρ (zero_lt_one.trans_le hΓ)
      (by positivity : 0 ≤ cbase*J^(-qpen))
      (by simpa only [E,hh] using hKT)
      (by simpa only [E,hh] using hAbsD)
      (by simpa only [E,hh] using hRelD)
      P hP G.Z V hY' hVS hMass'
      (by simpa only [hh] using hN') hRecN
    have H':cbase*J^(-qpen)*(delta (l+n-a))^e*wwIncidenceQuantity (delta (l+n)) t Γ M D.P.card  ≤  J^(40:ℝ)*(D.U.card:ℝ):=
      (by simpa only [E,hh] using H : _ ≤ _).trans (mul_le_mul_of_nonneg_right hNcoef (Nat.cast_nonneg _))
    have heq:delta (l+n)/delta (l+n-a)=delta a:=by
      apply (div_eq_iff (delta_pos (l+n-a)).ne').2
      exact (congrArg delta hh.symm).trans (delta_add a (l+n-a))
    exact ww_actual_gain_transport (delta_pos _) (delta_pos _) hcbase.le hJ1 (wwIncidenceQuantity_nonneg (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      (by rw[heq];convert hNL using 1  <;> ring) H'
  · obtain ⟨B,hBmass,hBdata⟩:=ww_actual_global_broad_cells G hkSmall U hU hShade (by simpa only [Nat.add_comm n l] using hBroad)
    obtain ⟨H⟩:=hPrepare B (by simpa only [Nat.add_comm n l] using hBdata)
    exact ww_actual_broad_normalized H hw hN hTotal hn hη hη1 hν hν1 hc hLarge ht ht2 hs hs1 hs₀ hs₀1 hK hJ₀ hL hM hk hkEq
      hΓ hΓc hB hC hG hGamm hcbase hJ hMc hL₀ hL₁ hJcol hMret he hBLoss hCLoss D hP F hF hY hMass hBmass hKT hUniform
      (fun p hp=>hAbsD p (hP hp)) hAbsCoarse (fun p hp=>hRelD p (hP hp)) hMult hBInd hCInd hALoss hBL hCL hAcoef hMassB hGammaF hBg hCg hMassC hCf

end
end R532.OS29
