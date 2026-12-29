module
public import R532.ActualWWGlobalCDepth
public import R532.ActualWWGlobalCSelection

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 12000000

def wwGlobalCFrameAclocal (n w:ℕ)(C η:ℝ):ℝ:=
  448*(2*((C+2)*(2:ℝ)^w+4)+1)*(4*(delta (n+w))^(-η))

def wwGlobalCFrameMassLoss (N U:ℕ)(J:ℝ):ℝ:=
  J*N*((Nat.log 2 U:ℝ)+1)

/-- The actual C branch of the exact same H/G frame. The dyadic
suffix and common coarse-cardinality count are obtained by real
finite mass selection; the local hereditary restoration transfers
to actual aligned physical cells of D.U. -/
theorem wwGlobal_caseC_frame_compose {l n w N k M k₀:ℕ}
    {P:Finset GridPoint}{Y:GridPoint → Finset TubeLabel}{s A C η L ν c t:ℝ}
    {G:WWGlobalCellFrame l n w N k P Y s A C}{B:Finset (wwPhysicalCells n P Y)}
    (H:WWGlobalTaggedFrame G B η L ν c t)
    {s₀ Γ ρ B₀ cRec e K J:ℝ}
    (hw:3 ≤ w)(hN:0<N)(hTotal:n+w=w*N)(hη:0<η)(hη1:η ≤ 1)(hν:0<ν)(hν1:ν/4 ≤ 1)(hc:0<c)
    (hLarge:2*(w:ℝ) ≤ Real.sqrt η*n)
    (ht:0<t)(ht2:t<2)(hs:0 ≤ s)(hs1:s ≤ 1)(hs₀:0 ≤ s₀)(hs₀1:s₀ ≤ 1)
    (hK:1 ≤ K)(hJ:1 ≤ J)(hM:0<M)(hk:0<k₀)(hkEq:(k₀:ℝ)=(delta n)^(-s))
    (hΓ:1 ≤ Γ)(hB:0 ≤ B₀)(hC:0 ≤ C)(hcRec:0 ≤ cRec)
    (he:ν/4 ≤ e)(hLoss:η ≤ (Real.sqrt η/2)*(e-ν/4))
    (D:NiceConfig (l+n) 0 1 C M)(hP:P⊆D.P)
    (F:GridPoint → Finset TubeLabel)(hF:∀p ∈ P,F p⊆D.rows p)(hY:∀p ∈ P,Y p⊆F p)
    (I:Finset (WWBroadIndex G B))(hI:∀i ∈ I,(H.F i).tag=2)
    (hMass:(M:ℝ)*D.P.card ≤ J*∑i∈I,H.weight i)
    (hKT:∀q:GridPoint,∀r:ℝ,delta (l+n) ≤ r → ((D.P.filter (fun p=>gridDist (delta (l+n)) q p ≤ r)).card:ℝ)
      ≤ K*(r/delta (l+n))^t)
    (hUniform:∀p ∈ P,∀q ∈ wwGlobalParentSlopes n (F p),((F p).filter (fun T=>(coarseLabel n T).1=q)).card=k₀)
    (hAbs:∀p ∈ P,∀u r:ℝ,delta (l+n) ≤ r → (((D.rows p).filter (fun T=>|gridX (delta (l+n)) T-u| ≤ r)).card:ℝ)
      ≤ Γ*(r/delta (l+n))^(min t (2-t)))
    (hRel:∀p ∈ P,∀u r:ℝ,ρ ≤ r → (((D.rows p).filter (fun T=>|gridX (delta (l+n)) T-u| ≤ r)).card:ℝ)
      ≤ B₀*r^s₀*(D.rows p).card)
    (hInd:∀j d₁:ℕ,0<j → j ≤ n → delta j ≤ (delta n)^(Real.sqrt η/2) → 0<d₁ → ∀Γc:ℝ,
      Γc=wwGlobalCComposeGamma l (n-j) j C Γ k₀ d₁ (wwGlobalCFrameAclocal n w C η) s (min t (2-t)) → 1 ≤ Γc →
      WWGlobalRecursiveAt (l+(n-j)) t (min t (2-t)) s₀ Γc (max ρ (delta l))
        (wwGlobalCRelative (C+4) d₁ (2*d₁) B₀ (2*wwGlobalCFrameMassLoss N (P.biUnion Y).card J))
        ((C+2)*(2:ℝ)^w+11) cRec e):
    cRec*(wwGlobalCBlockGain n w c ((C+2)*(2:ℝ)^w+4) η/
      ((1440*K*(2*wwGlobalCFrameMassLoss N (P.biUnion Y).card J)^2*(wwGlobalCComposeFactor C (wwGlobalCFrameAclocal n w C η)+1))*
        (2*wwGlobalCFrameMassLoss N (P.biUnion Y).card J)))*(delta (l+n))^e*
        wwGlobalQuantity (delta (l+n)) t Γ M D.P.card ≤ D.U.card:=by
  classical
  obtain ⟨u,hu,I',hI',hSuffix,hU,hTail⟩:=ww_actual_caseC_suffix H hN I hI
  have hI'0:I'.Nonempty:=by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty,mul_zero] at hSuffix
    have H':(M:ℝ)*D.P.card ≤ 0:=hMass.trans ((mul_le_mul_of_nonneg_left hSuffix (by linarith)).trans_eq (mul_zero _))
    exact (not_le_of_gt (mul_pos (by exact_mod_cast hM) (by exact_mod_cast D.P_pos.card_pos))) H'
  let j:=wwActualCDepth n w N u
  obtain ⟨hj,hjn,hjm,hjScale⟩:=wwGlobal_suffix_depth n w N u j hw hTotal hu hη hη1 (hTail hI'0) hLarge rfl
  let C' := (C+2)*(2:ℝ)^w+4
  let Alocal:=wwGlobalCFrameAclocal n w C η
  let g:=wwGlobalCBlockGain n w c C' η
  let Gblock:=2*g*(delta n)^η*(delta j)^(-1+ν/4)*k₀
  let U:=P.biUnion Y
  let V:=H.rows I'
  let Jc:=wwGlobalCFrameMassLoss N U.card J
  have hCp:0 ≤ C':=by unfold C';positivity
  have hA0:0 ≤ Alocal:=by unfold Alocal wwGlobalCFrameAclocal;positivity [delta_pos (n+w)]
  have hg:0<g:=by unfold g wwGlobalCBlockGain;positivity [delta_pos w]
  have hGb:0<Gblock:=by unfold Gblock;positivity [delta_pos n,delta_pos j]
  have hJc:1 ≤ Jc:=by
    unfold Jc wwGlobalCFrameMassLoss
    have HN:1 ≤ (N:ℝ):=by exact_mod_cast hN
    have HL:1 ≤ ((Nat.log 2 U.card:ℝ)+1):=by linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 U.card)]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hJ HN) HL
  have hVF:∀p ∈ P,V p⊆F p:=fun p hp=>(H.rows_sub I' p).trans ((G.Z_sub p hp).trans (hY p hp))
  have hVY:∀p ∈ P,V p⊆Y p:=fun p hp=>(H.rows_sub I' p).trans (G.Z_sub p hp)
  have hVU:∀p ∈ P,V p⊆U:=fun p hp T hT=>Finset.mem_biUnion.mpr ⟨p,hp,hVY p hp hT⟩
  have hUsub:U⊆D.U:=by
    intro T hT
    obtain ⟨p,hp,hT⟩:=Finset.mem_biUnion.mp hT
    exact D.row_sub p (hP hp) (hF p hp (hY p hp hT))
  have hVcard:∀p ∈ P,((V p).card:ℝ) ≤ M:=fun p hp=>by
    exact_mod_cast (Finset.card_le_card ((hVF p hp).trans (hF p hp))).trans_eq (D.row_card p (hP hp))
  have hGain:∀i ∈ I',Gblock ≤ c/(32*(2*((C+2)*(2:ℝ)^w+4)+1)*((Nat.log 2 (H.F i).prep.R.k':ℝ)+1))*
        (delta (w*(N-u)))^(-1+ν/4)*(H.F i).prep.R.k':=by
    intro i hi
    exact wwGlobal_C_block_gain n w (w*(N-u)) j k₀ (H.F i).prep.R.k' hs hs1 hη.le hη1 (by positivity) hν1 hc hCp hjm hkEq
      (H.F i).prep.k_low (H.F i).prep.k_high
  have hBlock:∀p ∈ P,∀Q ∈ (V p).image (coarseLabel n),Nonempty (WWPhysicalCBlock l n j Q p U ((C+2)*(2:ℝ)^w+11) Alocal (min s (min t (2-t))) Gblock):=by
    intro p hp Q hQ
    exact ww_actual_caseC_cell H hw hTotal hC hs hs1 ht.le ht2.le hη hc hν (fun p hp=>D.P_box p (hP hp))
      (fun p hp T hT=>D.row_inc p (hP hp) T (hF p hp (hY p hp hT))) u I' (fun i hi=>hI i (hI' hi)) hU hGain p Q hQ
  obtain ⟨W,V',d₁,hd₁,hV',hRet,hData⟩:=ww_actual_C_global_select (M:=M) hGb hA0 hVU hVcard hBlock
  have hMass':(M:ℝ)*D.P.card ≤ Jc*∑p∈P,((V' p).card:ℝ):=by
    have H':(M:ℝ)*D.P.card ≤ J*(N:ℝ)*∑p∈P,((V p).card:ℝ):=by
      rw [H.rows_mass I']
      exact hMass.trans ((mul_le_mul_of_nonneg_left hSuffix (by linarith)).trans_eq (by ring))
    exact H'.trans ((mul_le_mul_of_nonneg_left hRet (by positivity [show 0 ≤ J by linarith])).trans_eq (by unfold Jc wwGlobalCFrameMassLoss;ring))
  let a:=n-j
  have hAJ:a+j=n:=by omega
  have hIndex:l+a+j=l+n:=by rw [Nat.add_assoc,hAJ]
  let D':NiceConfig (l+a+j) 0 1 C M:=
    { P:=D.P, U:=D.U, rows:=D.rows, P_pos:=D.P_pos, P_box:=by rw [hIndex];exact D.P_box,
      row_sub:=D.row_sub,row_card:=D.row_card,row_nc:=by rw [hIndex];exact D.row_nc,
      row_inc:=by rw [hIndex];exact D.row_inc }
  have hInd':∀Γc:ℝ,Γc=wwGlobalCComposeGamma l a j C Γ k₀ d₁ Alocal s (min t (2-t)) → 1 ≤ Γc →
      WWGlobalRecursiveAt (l+a) t (min t (2-t)) s₀ Γc (max ρ (delta l))
        (wwGlobalCRelative (C+4) d₁ (2*d₁) B₀ (2*Jc)) ((C+2)*(2:ℝ)^w+11) cRec e:=
    hInd j d₁ hj hjn hjScale hd₁
  have H':=wwGlobal_caseC_from_mass l a j M k₀ d₁ (Gblock:=Gblock) hj ht ht2 hs hs1 hs₀ hs₀1 hK hJc hM hk
    (by rw [hAJ];exact hkEq) hd₁ hΓ hB hC hA0 hg hcRec (by positivity:0 ≤ ν/4) he
    (by rw [hAJ];exact hjScale) hLoss
    (by rw [hAJ];dsimp[Gblock];ring_nf <;> exact le_rfl)
    D' P hP F V' W hF (fun p hp=>(hV' p hp).trans (hVF p hp)) hMass'
    (by simpa only [D',hIndex] using hKT) (by rw [hAJ];exact hUniform)
    (by simpa only [D',hIndex] using hAbs) (by simpa only [D',hIndex] using hRel)
    (by rw [hAJ];exact fun p hp q hq=> (hData p hp q hq).2.2.1)
    (by rw [hAJ];exact fun p hp q hq=>⟨(hData p hp q hq).1,(hData p hp q hq).2.1⟩)
    (by rw [hAJ];exact fun p hp q hq=> (hData p hp q hq).2.2.2.1)
    (by rw [hAJ];intro p hp q hq v hv
        exact ((hData p hp q hq).2.2.2.2.1 v hv).trans
          (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hUsub) :
            ((tubeFiber j U v).card:ℝ) ≤ ((tubeFiber j D.U v).card:ℝ)))
    (by rw [hAJ];exact fun p hp q hq u r hr=>(hData p hp q hq).2.2.2.2.2 u r hr)
    hInd'
  simpa only [D',hIndex] using H'

end
end R532.OS29
