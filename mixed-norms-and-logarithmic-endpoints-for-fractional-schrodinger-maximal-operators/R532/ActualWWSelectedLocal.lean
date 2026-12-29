module
public import R532.ActualWWLocalRecursions

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 20000000

def WWBroadPreparationAt (s₀ ν η ξ:ℝ)(w C₀ Nmin:ℕ)(c:ℝ):Prop :=
    ∀l n N k:ℕ,Nmin  ≤  N  →  n+w=w*N  →  0  <  k  →  
    ∀(P:Finset GridPoint)(Y:GridPoint  →  Finset TubeLabel)(s A C L t α:ℝ),
      s₀  ≤  s  →  s  ≤  1  →  0  ≤  C  →  (C+2)*(2:ℝ)^w+2  ≤  C₀  →  1  ≤  A  →  1  ≤  L  →  0  ≤  t  →  t  ≤  2  →  
      0  <  α  →  α  ≤  1  →  16*delta (n+3)  ≤  α  →  
      ∀G:WWGlobalCellFrame l n w N k P Y s A C,
      ∀B:Finset (wwPhysicalCells n P Y),
      (∀Q ∈ B,∃p ∈ (G.F Q).R,∃S ⊆ (G.F Q).Z p,S.Nonempty ∧ (k:ℝ)  ≤  4*S.card ∧ 
        ∀T ∈ S,∃q ∈ (G.F Q).R,T ∈ (G.F Q).Z q ∧ α  ≤  |gridY (delta (l+n)) q-gridY (delta (l+n)) p|)  →  
      (∀Q ∈ B,wwLocalRefinementLoss w N ξ (G.F Q).Ls  ≤  L)  →  
      A*L  ≤  (delta (n+w))^(-η)  →  L*(delta (n+w))^(-s+η)  ≤  k  →  (k:ℝ)  ≤  (delta (n+w))^(-s-η)  →  
      L*(delta (n+w))^η*(4*A)*((2+4*((C+2)*(2:ℝ)^w))/(α/16))^s  ≤  1  →  
      Nonempty (WWGlobalTaggedFrame G B η L ν c t)

/-- Actual broad preparation predicate is inhabited by the already
verified geometric theorem, with the exact original quantifier order. -/
theorem ww_actual_broad_preparation_at {s₀ ν ηcap:ℝ}(hs₀:0  <  s₀)(hs₁:s₀ ≤ 1)(hν:0 < ν)(hCap:0 < ηcap):
    ∃η:ℝ,0 < η ∧ η ≤ ηcap ∧ η ≤ 1 ∧ ∀ξ:ℝ,0 < ξ → ∃w₀:ℕ,∀w≥w₀,∀C₀:ℕ,1 ≤ C₀ → ∃c:ℝ,0 < c ∧ ∃Nmin,WWBroadPreparationAt s₀ ν η ξ w C₀ Nmin c:=
  ww_actual_broad_prepare hs₀ hs₁ hν hCap

/-- Genuine selected local induction, with only finite scalar
budgets and the already proved geometric preparation. -/
theorem ww_actual_selected_local {w N M cap b a JN C₀ Nmin:ℕ}
    {t C K B Γ ρ β₀ e Lpen c ηg s₀ ν η ξ η₁ J u cLocal:ℝ}
    (D:NiceConfig (w*N) 0 1 C M)(H:WWUniformGridShade D)
    (hw:3 ≤ w)(hb:b < N)(hM:0 < M)(ht:0 < t)(ht2:t < 2)
    (hC:1 ≤ C)(hK:1 ≤ K)(hB:1 ≤ B)(hΓ:1 ≤ Γ)(hβ:0 ≤ β₀)(hβ1:β₀ ≤ 1)
    (he:0 < e)(hLpen:1 ≤ Lpen)(hc:0 < c)(hηg:0 ≤ ηg)(hηg1:ηg ≤ 1)
    (hη:0 < η)(hη1:η ≤ 1)(hν:0 < ν)(hν1:ν/4 ≤ 1)(hLocC:0 < cLocal)
    (hE:ν/4 ≤ e/2)(hBLoss:η+ν ≤ e/2)(hCLoss:η ≤ (Real.sqrt η/2)*(e/2-ν/4))
    (hs₀:0 < s₀)(hu:s₀ ≤ u)(hu1:u ≤ 1)(hη₁:0 ≤ η₁)(hJ:1440 ≤ J)
    (hLarge:2*(w:ℝ) ≤ Real.sqrt η*(w*(N-b):ℕ))
    (hCscale:C*delta (w*(N-b)) ≤ 1)
    (hC₀:(C+2)*(2:ℝ)^w+2 ≤ C₀)(hNmin:Nmin ≤ N-b+1)
    (hJN:2*C+3 ≤ JN)(ha:0 < a)(ha1:a ≤ w*N)
    (hSep:16*delta (w*(N-b)+3) ≤ delta a/2)
    (hρ:0 ≤ ρ)(hρcap:∀i < cap,ρ ≤ (delta i)^ηg)
    (hR:delta (w*b) ≤ (delta (w*N))^ηg)
    (hlcap:w*b < cap)(hacap:w*N-a < cap)
    (hccap:∀j:ℕ,0 < j → j ≤ w*(N-b) → delta j ≤ (delta (w*(N-b)))^(Real.sqrt η/2) → w*N-j < cap)
    (hInd:∀i < cap,WWGridInternalAt i t ηg β₀ e Lpen c)
    (hKT:wwPointKT (delta (w*N)) t K D.P)
    (hAbs:∀p ∈ D.P,wwRowKT (delta (w*N)) (min t (2-t)) Γ (D.rows p))
    (hRel:∀p ∈ D.P,wwRowCoarse ρ (delta (w*N)) β₀ B (D.rows p))
    (hK0:(wwLeafProduct H.g (N-b):ℝ)=(delta (w*(N-b)))^(-u))
    (hMass:(M:ℝ)*D.P.card ≤ (3*(2*C+1)*(delta (w*N))^(-ξ))*(wwLeafProduct H.g N:ℝ)*H.P.card)
    (hGamma:∀p ∈ H.P,∀x r:ℝ,delta (w*b) ≤ r → r ≤ 1 → 
      (((wwNodeSet (2^w) (H.S p) (N-b)).filter (fun i:ℕ=>|delta (w*b)*(i:ℝ)-x| ≤ r)).card:ℝ) ≤ 5*(2:ℝ)^w*Γ*(r/delta (w*b))^(min t (2-t)))
    (hLocal:∀p ∈ H.P,∀q ∈ wwNodeSet (2^w) (H.S p) (N-b),
      let R:=(H.S p).filter (fun i=>i/(2^w)^(N-b)=q)
      (R.card:ℝ)=(delta (w*(N-b)))^(-u) ∧ 
        ∀x r:ℝ,delta (w*N) ≤ r → r ≤ delta (w*b) → 
          ((R.filter (fun i:ℕ=>|delta (w*N)*(i:ℝ)-x| ≤ r)).card:ℝ) ≤ 
            (5*(2:ℝ)^w*(delta (w*(N-b)))^(-η₁))*(r/delta (w*b))^u*R.card)
    (hPrep:WWBroadPreparationAt s₀ ν η ξ w C₀ Nmin cLocal)
    (hL0:1 ≤ 3*(2*C+1)*(delta (w*N))^(-ξ))
    (hL01:3*(2*C+1)*(delta (w*N))^(-ξ) ≤ J)
    (hStep:wwStepOneLoss D ≤ J)(hCol:wwStepOneColumnLoss D ≤ J)
    (hBranch:2*((Nat.log 2 H.P.card:ℝ)+1)*(2*(2*w+1):ℝ)^(N-b+1) ≤ J)
    (hRef:∀S:Finset GridPoint,S.card ≤ D.P.card → wwLocalRefinementLoss w (N-b+1) ξ S ≤ J)
    (hB1:2*(C+2)+1 ≤ J)(hB2:2*C+9 ≤ J)
    (hGf:5*(2:ℝ)^w+1 ≤ J)(hCmul:49*(11+4*C) ≤ J)
    (hCrec:(C+2)*(2:ℝ)^w+11 ≤ J)(hCbig:2*((C+2)*(2:ℝ)^w+4)+1 ≤ J)
    (hW:(delta w)^(-1:ℝ) ≤ J)(hWpow:(2:ℝ)^w ≤ J)
    (hCbase:2*(C+4)+1 ≤ J)(hJN1:(2*JN+1:ℝ) ≤ J)
    (hLog:(Nat.log 2 M:ℝ)+1 ≤ J)(hLogU:(Nat.log 2 D.used.card:ℝ)+1 ≤ J)
    (hN1:(N-b+1:ℕ) ≤ J)
    (hAngle:(2+4*((C+2)*(2:ℝ)^w))/(delta a/32) ≤ J*(delta (w*(N-b)))^(-η₁))
    (hBG:1/J ≤ (delta w)^(η+ν))
    (hCG:1/J ≤ wwGlobalCBlockGain (w*(N-b)) w cLocal ((C+2)*(2:ℝ)^w+4) η)
    (hAL:J^(30*Lpen+31)*(delta (w*(N-b)))^e ≤ 1)
    (hBL:J^(30*Lpen+60)*(delta (w*(N-b)))^(e/2) ≤ 1)
    (hCL:J^(30*Lpen+60)*(delta (w*(N-b)))^(Real.sqrt η*e/4-η) ≤ 1)
    (hNL:J^(30*Lpen+41)*(delta a)^e ≤ 1)
    (hCoefficient:J^5*(delta (w*(N-b)))^(η-η₁) ≤ 1)
    (hDegree:J^4*(delta (w*(N-b)))^η ≤ 1)
    (hCover:J^7*(delta (w*(N-b)))^(η-2*η₁) ≤ 1):
    J*(c*(C^4*K*B)^(-Lpen))*(delta (w*N))^e*wwIncidenceQuantity (delta (w*N)) t Γ M D.P.card ≤ D.U.card:=by
  let l:=w*b
  let n:=w*(N-b)
  let N':=N-b+1
  let L₀:=3*(2*C+1)*(delta (w*N))^(-ξ)
  let Gf:=5*(2:ℝ)^w
  let Γc:=Gf*Γ
  let A₀:=Gf*(delta n)^(-η₁)
  let Jbucket:=(2*(C+2)+1)*(2*C+9)
  let A:=A₀*Jbucket*(2:ℝ)^w
  let J₀:=L₀*(2*(C+2)+1)*wwStepOneLoss D*(2*C+9)*Jbucket*(2*((Nat.log 2 H.P.card:ℝ)+1)*(2*(2*w+1):ℝ)^(N-b+1))
  let base:=c*(C^4*K*B)^(-Lpen)
  let qpen:=30*Lpen
  have hIdx:l+n=w*N:=by dsimp[l,n];rw[←Nat.mul_add];congr 1;omega
  have hIdx':w*b+w*(N-b)=w*N:=hIdx
  have hTot:n+w=w*N':=by dsimp[n,N'];rw[Nat.mul_add,mul_one]
  have hN':0 < N':=by dsimp[N'];omega
  have hn:0 < n:=by dsimp[n];exact Nat.mul_pos (by omega) (by omega)
  have hJ1:1 ≤ J:=by linarith
  have hJp:0 < J:=by linarith
  have hβg:0 ≤ min t (2-t):=le_min ht.le (by linarith)
  have hβg1:min t (2-t) ≤ 1:=by by_cases ht':t ≤ 1 <;> linarith [min_le_left t (2-t),min_le_right t (2-t)]
  have hΓc:0 < Γc:=by dsimp[Γc,Gf];positivity
  have hA₀:1 ≤ A₀:=by
    have h1:1 ≤ Gf:=by dsimp[Gf];nlinarith [(one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) : 1≤(2:ℝ)^w)]
    exact one_le_mul_of_one_le_of_one_le h1 (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (delta_pos _) (delta_le_one _) (by linarith))
  have hStep0:1 ≤ wwStepOneLoss D:=by unfold wwStepOneLoss;nlinarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 D.P.card),Nat.cast_nonneg (α:=ℝ) (Nat.log 2 D.used.card),mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 D.P.card)) (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 D.used.card))]
  have hCol0:0 ≤ wwStepOneColumnLoss D:=by unfold wwStepOneColumnLoss;positivity
  have hBranch0:1 ≤ 2*((Nat.log 2 H.P.card:ℝ)+1)*(2*(2*w+1):ℝ)^(N-b+1):=
    one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 H.P.card)]) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) w]))
  have hb0:0 < base:=by dsimp[base];positivity
  have hBudget:=ww_actual_stepOne_budget hJ (zero_le_one.trans hC) (zero_lt_one.trans_le hΓ) hΓc.le le_rfl hL0 hL01 (by linarith:1 ≤ 2*(C+2)+1) hB1 (by linarith:1 ≤ 2*C+9) hB2
    (show Jbucket=(2*(C+2)+1)*(2*C+9) from rfl) hStep0 hStep hBranch0 hBranch
    (show J₀=L₀*(2*(C+2)+1)*wwStepOneLoss D*(2*C+9)*Jbucket*_ from rfl)
    hCol0 hCol (zero_le_one.trans hStep0) hStep (by dsimp[Gf];positivity) hGf (by positivity:(0:ℝ) ≤ 2^w) hWpow hCmul
  obtain ⟨hJ₀,hMass7,hMass10,hBucket,hAcoef⟩:=hBudget
  have hCGamma:∀p ∈ H.P,∀x r:ℝ,delta l ≤ r → r ≤ 1 → 
      (((wwNodeSet (2^w) (H.S p) (N-b)).filter (fun i:ℕ=>|delta l*(i:ℝ)-x| ≤ r)).card:ℝ) ≤ Γc*(r/delta l)^(min t (2-t)):=hGamma
  have hRecNear:∀k:ℕ,0 < k → ∀E:NiceConfig l 0 1 (C+2) k,
      wwPointKT (delta l) t K E.P → 
      (∀p ∈ E.P,wwRowKT (delta l) (min t (2-t)) Γc (E.rows p)) → 
      (∀p ∈ E.P,wwRowCoarse (max ρ (delta l)) (delta l) β₀ (2*B*L₀*wwStepOneLoss D) (E.rows p)) → 
      (base*J^(-qpen))*(delta l)^e*wwIncidenceQuantity (delta l) t Γc k E.P.card ≤ E.U.card:=by
    intro k hk E hKT' hR' hC'
    have hRho:max ρ (delta l) ≤ (delta l)^ηg:=max_le (hρcap l hlcap)
      (by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_ge (delta_pos l) (delta_le_one l) hηg1))
    have hB':1 ≤ 2*B*L₀*wwStepOneLoss D:=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hL0) hStep0
    have hB'1:2*B*L₀*wwStepOneLoss D ≤ J^20*B:=by
      calc
        _ ≤ J*B*J*J:=by gcongr <;> try linarith <;> try positivity [delta_pos n]
        _=J^3*B:=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hJ1 (by decide)) (by positivity)
    exact ww_actual_recursive_plain_bound (hInd l hlcap) hc.le hLpen hC hK hB hJ1 (by linarith) (by linarith) hB' hB'1
      (le_max_right _ _) hRho hk E hKT' hR' hC'
  obtain ⟨k,hk,hkLo,hkHi,Y,hY,G,hMass',hMult,hMret⟩:=
    ww_actual_stepOne_package H hb.le hw (zero_le_one.trans hC) hβg hΓc hβ hβ1 (zero_le_one.trans hB) (zero_lt_one.trans_le hL0) (by positivity :0 < base*J^(-qpen))
      (hs₀.le.trans hu) hu1 hA₀ hCscale hMass hK0 hKT hRel hGamma hLocal hRecNear
  -- independent local numeric branch receiver, with genuine tagged physical data
  let E:NiceConfig (l+n) 0 1 C M:=
    {P:=D.P,U:=D.U,rows:=D.rows,P_pos:=D.P_pos,P_box:=by rw[hIdx];exact D.P_box,
      row_sub:=D.row_sub,row_card:=D.row_card,row_inc:=by rw[hIdx];exact D.row_inc,row_nc:=by rw[hIdx];exact D.row_nc}
  have hF:∀p ∈ H.P,H.rows p ⊆ E.rows p:=by
    intro p hp T hT
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hT
    exact H.F_mem p hp i hi
  have hRefUniform:∀p ∈ H.P,∀q ∈ wwGlobalParentSlopes n (H.rows p),((H.rows p).filter (fun T=>(coarseLabel n T).1=q)).card=wwLeafProduct H.g (N-b):=by
    intro p hp q hq
    obtain ⟨T,hT,hEq⟩:=Finset.mem_image.mp hq
    have hH:coarseLabel n T ∈ (H.rows p).image (coarseLabel n):=Finset.mem_image_of_mem _ hT
    rw[←hEq]
    exact (ww_actual_coarse_shade_profile H hp hb.le (coarseLabel n) (fun _ _=>rfl)).2 _ hH
  have hAbsCoarse:∀p ∈ H.P,∀x r:ℝ,delta l ≤ r → 
      (((wwGlobalParentSlopes n (H.rows p)).filter (fun i:ℤ=>|delta l*(i:ℝ)-x| ≤ r)).card:ℝ) ≤ Γc*(r/delta l)^(min t (2-t)):=
    fun p hp=>ww_actual_reference_parent_gamma H hp hb.le hβg hΓc.le (hCGamma p hp)
  let Jtot:=J₀*(12*J)
  let U:=H.P.biUnion Y
  let Jc:=wwGlobalCFrameMassLoss N' U.card Jtot
  have hU:U ⊆ D.used:=by
    intro T hT
    obtain ⟨p,hp,hT'⟩:=Finset.mem_biUnion.mp hT
    exact Finset.mem_biUnion.mpr ⟨p,H.P_sub hp,hF p hp (hY p hp hT')⟩
  have hLogU':(Nat.log 2 U.card:ℝ)+1 ≤ J:=
    (add_le_add (show (Nat.log 2 U.card:ℝ) ≤ Nat.log 2 D.used.card by exact_mod_cast Nat.log_mono_right (b:=2) (Finset.card_le_card hU)) le_rfl).trans hLogU
  have hJtot:1 ≤ Jtot:=one_le_mul_of_one_le_of_one_le hJ₀ (by linarith)
  have hJc:1 ≤ Jc:=by
    unfold Jc wwGlobalCFrameMassLoss
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hJtot (by exact_mod_cast hN')) (by linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 U.card)])
  have hJc12:Jc ≤ J^(12:ℝ):=wwGlobal_C_mass_loss_bound hJ1 (zero_le_one.trans hJtot)
    (by simpa only [show (10:ℝ)=(10:ℕ) by norm_num,Real.rpow_natCast] using hMass10) hN1 hLogU'
  have hJc12':Jc ≤ J^12:=by simpa only [show (12:ℝ)=(12:ℕ) by norm_num,Real.rpow_natCast] using hJc12
  have hBInd:WWGlobalRecursiveAt l t (min t (2-t)) β₀ Γc (max ρ (delta l)) (2*B*(2*Jtot)) (C+4)
      (base*K*J^(-qpen)*(delta l)^(e/2)) (e/2):=by
    intro m hm R hKT' hRows hRel'
    have hRho:max ρ (delta l) ≤ (delta l)^ηg:=max_le (hρcap l hlcap) (by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_ge (delta_pos l) (delta_le_one l) hηg1))
    have hBudget:2*B*(2*Jtot) ≤ J^20*B:=by
      have hJtot10:Jtot ≤ J^10:=by simpa only [show (10:ℝ)=(10:ℕ) by norm_num,Real.rpow_natCast] using hMass10
      calc
        _=4*B*Jtot:=by ring
        _ ≤ J*B*J^10:=by gcongr <;> try linarith <;> try positivity [delta_pos n]
        _=J^11*B:=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hJ1 (by decide)) (by positivity)
    have hB':1 ≤ 2*B*(2*Jtot):=one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    exact ww_actual_recursive_K_bound (hInd l hlcap) hc.le hLpen hC hK hB (by linarith) (by linarith) (by linarith) hB' hBudget
      (le_max_right _ _) hRho (Real.rpow_nonneg (delta_pos _).le _) le_rfl hm R hKT' hRows hRel'
  have hCInd:∀j d₁:ℕ,0 < j → j ≤ n → delta j ≤ (delta n)^(Real.sqrt η/2) → 0 < d₁ → ∀Γ':ℝ,
      Γ'=wwGlobalCComposeGamma l (n-j) j C Γ (wwLeafProduct H.g (N-b)) d₁ (wwGlobalCFrameAclocal n w C η) u (min t (2-t)) → 1 ≤ Γ' → 
      WWGlobalRecursiveAt (l+(n-j)) t (min t (2-t)) β₀ Γ' (max ρ (delta l))
        (wwGlobalCRelative (C+4) d₁ (2*d₁) B (2*Jc)) ((C+2)*(2:ℝ)^w+11)
        (base*K*J^(-qpen)*(delta (l+n))^(e/2)*(delta n)^(-Real.sqrt η*e/4)) (e/2):=by
    intro j d₁ hj hjn hjScale hd₁ Γ' hΓ' hΓ'1 m hm R hKT' hRows hRel'
    have hRho:max ρ (delta l) ≤ (delta (l+(n-j)))^ηg:=max_le (hρcap _ (by have hh:=hccap j hj hjn hjScale;omega))
      (hR.trans (Real.rpow_le_rpow (delta_pos _).le (by rw[←hIdx,show l+n=l+(n-j)+j by omega];exact delta_add_le_left _ _) hηg))
    have hRhoLo:delta (l+(n-j)) ≤ max ρ (delta l):=(delta_add_le_left _ _).trans (le_max_right _ _)
    have hForm:wwGlobalCRelative (C+4) d₁ (2*d₁) B (2*Jc)=16*(2*C+9)*B*Jc:=by
      unfold wwGlobalCRelative
      field_simp [show (d₁:ℝ)≠0 by exact_mod_cast hd₁.ne'] <;> ring
    have hB':1 ≤ wwGlobalCRelative (C+4) d₁ (2*d₁) B (2*Jc):=by
      rw[hForm]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by nlinarith) hB) hJc
    have hB'1:wwGlobalCRelative (C+4) d₁ (2*d₁) B (2*Jc) ≤ J^20*B:=by
      rw[hForm]
      calc
        _ ≤ J*J*B*J^12:=by gcongr <;> try linarith <;> try positivity [delta_pos n]
        _=J^14*B:=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hJ1 (by decide)) (by positivity)
    have hRecCap:l+(n-j) < cap:=by have h:=hccap j hj hjn hjScale;omega
    have hReserve:=ww_actual_suffix_reserve (l:=l) hjn he.le hjScale
    have Hrec:=ww_actual_recursive_K_bound (hInd _ hRecCap) hc.le hLpen hC hK hB (by linarith)
      (by linarith [show 0≤(C+2)*(2:ℝ)^w by positivity] :1≤(C+2)*(2:ℝ)^w+11) hCrec hB' hB'1 hRhoLo hRho
      (by positivity [delta_pos (l+n),delta_pos n] :0 ≤ (delta (l+n))^(e/2)*(delta n)^(-Real.sqrt η*e/4)) hReserve hm R hKT' hRows hRel'
    exact (by convert Hrec using 1 <;> dsimp[base,qpen,wwGlobalQuantity,wwIncidenceQuantity] <;> ring)
  have hRecN:∀μ k':ℕ,0 < μ → 0 < k' → ∀R:NiceConfig (l+n-a) 0 1 (C+2) k',
      wwPointKT (delta (l+n-a)) t K R.P → 
      (∀p ∈ R.P,wwRowKT (delta (l+n-a)) (min t (2-t)) (2*Γ/((μ:ℝ)*(delta a)^(min t (2-t)))) (R.rows p)) → 
      (∀p ∈ R.P,wwRowCoarse (max ρ (delta (l+n-a))) (delta (l+n-a)) β₀ (8*B*(2*J₀)*((Nat.log 2 M:ℝ)+1)) (R.rows p)) → 
      (base*J^(-qpen))*(delta (l+n-a))^e*wwIncidenceQuantity (delta (l+n-a)) t (2*Γ/((μ:ℝ)*(delta a)^(min t (2-t)))) k' R.P.card ≤ R.U.card:=by
    intro μ k' hμ hk' R hKT' hRow' hRel'
    have hRho:max ρ (delta (l+n-a)) ≤ (delta (l+n-a))^ηg:=max_le (hρcap _ (by omega))
      (by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_ge (delta_pos (l+n-a)) (delta_le_one (l+n-a)) hηg1))
    have hB':1 ≤ 8*B*(2*J₀)*((Nat.log 2 M:ℝ)+1):=one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) (by linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 M)])
    have hB'1:8*B*(2*J₀)*((Nat.log 2 M:ℝ)+1) ≤ J^20*B:=by
      calc
        _=16*B*J₀*((Nat.log 2 M:ℝ)+1):=by ring
        _ ≤ J*B*J^7*J:=by gcongr <;> try linarith <;> try positivity [delta_pos n]
        _=J^9*B:=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hJ1 (by decide)) (by positivity)
    exact ww_actual_recursive_plain_bound (hInd _ (by omega)) hc.le hLpen hC hK hB hJ1 (by linarith) (by linarith) hB' hB'1
      (le_max_right _ _) hRho hk' R hKT' hRow' hRel'
  have hNcoef:(2*(2*J₀))^3*(4*((Nat.log 2 M:ℝ)+1)^3)*((2*JN+1:ℕ)^2:ℝ) ≤ J^(40:ℝ):=by
    have hJ0':2*(2*J₀) ≤ J^8:=by
      calc
        _=4*J₀:=by ring
        _ ≤ J*J^7:=by gcongr <;> try linarith <;> try positivity [delta_pos n]
        _=_:=by ring
    push_cast
    calc
      _ ≤ (J^8)^3*(J*J^3)*J^2:=by gcongr <;> try linarith <;> try positivity [delta_pos n]
      _=J^30:=by ring
      _ ≤ _:=by rw[←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have hGf':Gf≤J:=by dsimp[Gf];linarith
  have hAupper:A ≤ J^4*(delta n)^(-η₁):=by
    dsimp[A,A₀]
    calc
      _  ≤  J*(delta n)^(-η₁)*J^2*J:=by
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hGf' (Real.rpow_nonneg (delta_pos n).le _)) hBucket (by dsimp[Jbucket];positivity) (mul_nonneg hJp.le (Real.rpow_nonneg (delta_pos n).le _))) hWpow (by positivity) (mul_nonneg (mul_nonneg hJp.le (Real.rpow_nonneg (delta_pos n).le _)) (sq_nonneg J))
      _=_:=by ring
  have hCfactor:wwGlobalCComposeFactor C (wwGlobalCFrameAclocal n w C η)+1 ≤ J^(8:ℝ)*(delta n)^(-η):=
    wwGlobal_C_factor_bound n w (zero_le_one.trans hC) hη.le hJ hCbig hCbase ((Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by linarith: -1 ≤  -η)).trans hW)
  have hAngle0:1 ≤ (2+4*((C+2)*(2:ℝ)^w))/(delta a/32):=by
    apply (le_div_iff₀ (by positivity [delta_pos a])).2
    nlinarith [delta_le_one a,show 0 ≤ (C+2)*(2:ℝ)^w by positivity]
  obtain ⟨hCoeff,hDegree',hUp,hCover'⟩:=ww_actual_broad_scalar_budget (hs₀.le.trans hu) hu1 hη.le hη₁ hJ
    (show 0 ≤ A by dsimp[A,A₀,Jbucket,Gf];positivity) hAupper hk (by dsimp[Jbucket];positivity) hBucket hK0 hkLo hkHi hW hAngle0 hAngle hCoefficient hDegree hCover
  have hPrepare:∀B':Finset (wwPhysicalCells n H.P Y),
      (∀Q ∈ B',∃p ∈ (G.F Q).R,∃S ⊆ (G.F Q).Z p,S.Nonempty ∧ (k:ℝ) ≤ 4*S.card ∧ 
        ∀T ∈ S,∃q ∈ (G.F Q).R,T ∈ (G.F Q).Z q ∧ delta a/2 ≤ |gridY (delta (l+n)) q-gridY (delta (l+n)) p|) → 
      Nonempty (WWGlobalTaggedFrame G B' η J ν cLocal t):=by
    intro B' hB'
    have hA:1 ≤ A:=one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA₀
      (by dsimp[Jbucket];exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))) (one_le_pow₀ (by norm_num))
    apply hPrep l n N' k hNmin hTot hk H.P Y u A C J t (delta a/2) hu hu1 (zero_le_one.trans hC) hC₀ hA hJ1 ht.le ht2.le (by positivity [delta_pos a]) (by linarith [delta_le_one a]) hSep G B' hB'
    · intro Q hQ
      apply hRef
      rw[(G.F Q).Ls_eq]
      exact Finset.card_image_le.trans ((Finset.card_le_card (G.F Q).R_sub).trans ((Finset.card_filter_le _ _).trans (Finset.card_le_card H.P_sub)))
    · exact hCoeff
    · exact hDegree'
    · exact hUp
    · simpa only [show delta a / 2 / 16 = delta a / 32 by ring] using hCover'
  have HR:=ww_actual_local_frame_cases G (a:=a) (JN:=JN) (J:=J) (qpen:=qpen) (cbase:=base) hw hN' hTot hn hη hη1 hν hν1 hLocC hLarge
    ht ht2 (hs₀.le.trans hu) hu1 hβ hβ1 hK hJ₀ hJ1 hM (wwLeafProduct_pos _ _) hK0 hk hΓ hΓc (zero_le_one.trans hB) (zero_le_one.trans hC) (by dsimp[Gf];positivity) le_rfl hb0 hJ
    (by exact_mod_cast H.coarse_pos hb.le) (zero_le_one.trans hL0) (zero_le_one.trans hStep0) hCol0 hMret hE hBLoss hCLoss
    E H.P_sub H.rows hF hY hMass' (by simpa only [E,hIdx,hIdx'] using hKT) hRefUniform (by simpa only [E,hIdx,hIdx'] using hAbs) hAbsCoarse (by simpa only [E,hIdx,hIdx'] using hRel)
    hMult hBInd hCInd hAL hBL hCL hAcoef hMass10 hGf hBG hCG hJc12 hCfactor (by omega) ha hJN hRecN hρ hNcoef hNL hPrepare
  simpa only [E,hIdx,hIdx'] using HR

end
end R532.OS29
