module
public import R532.ActualWWGlobalRetainRows
public import R532.ActualWWGlobalLocalC

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 7500000

theorem ww_list_finset_sum_bound {α:Type*}[DecidableEq α](f:α → ℝ)(I:List α)(h:∀x∈I,0  ≤  f x):
    ∑x∈I.toFinset,f x   ≤   (I.map f).sum:=by
  induction I with
  | nil => simp
  | cons a I ih =>
    have ha:=h a (List.mem_cons_self)
    have hI:=ih (fun x hx=>h x (List.mem_cons_of_mem a hx))
    rw[List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases hMem:a∈I.toFinset
    · rw[Finset.insert_eq_of_mem hMem];linarith
    · rw[Finset.sum_insert hMem];linarith

theorem ww_hereditary_list_crosswalk {n:ℕ}{A s m:ℝ}(hA:0 < A)(hm:0 < m)
    (K:Finset TubeLabel)
    (hHer:∀I:Finset (ℝ×ℝ),(∀J∈I,delta n  ≤  J.2∧J.2  ≤  1) → 
        (∑J∈I,J.2^s)  ≤  1/A → m  ≤  ((K.filter (fun v=>¬wwHorizontalCut n I v)).card:ℝ)):
    ∀I:List (ℝ×ℝ),(∀J∈I,delta n  ≤  J.2∧J.2  ≤  1) → 
        (I.map (fun J=>J.2^s)).sum  ≤  1/A → max 1 m  ≤  ((K.filter (fun v=>∀J∈I,J.2 < |gridX (delta n) v-J.1|)).card:ℝ):=by
  intro I hI hSmall
  have h1:∑J∈I.toFinset,J.2^s  ≤  1/A:=(ww_list_finset_sum_bound (fun J:ℝ×ℝ=>J.2^s) I
    (fun J hJ=>Real.rpow_nonneg ((delta_pos n).le.trans (hI J hJ).1) _)).trans hSmall
  have H:=hHer I.toFinset (fun J hJ=>hI J (List.mem_toFinset.mp hJ)) h1
  have he:K.filter (fun v=>¬wwHorizontalCut n I.toFinset v)=K.filter (fun v=>∀J∈I,J.2 < |gridX (delta n) v-J.1|):=by
    ext v
    simp only [Finset.mem_filter,wwHorizontalCut,not_exists,not_and,List.mem_toFinset,not_le]
  rw[he] at H
  exact max_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by intro h0;rw[h0,Nat.cast_zero] at H;linarith)) H

/-- Actual physical C block at the common suffix level. Fine density
and number of restored coarse cells are coupled quantitatively;
the local absolute NC is true on all radii, not inferred from a
comparison of two total cardinalities. -/
structure WWPhysicalCBlock (l n k:ℕ)(Q:TubeLabel)(p:GridPoint)(U:Finset TubeLabel)
    (C A θ gain:ℝ) where
  W : Finset TubeLabel
  b : ℕ
  b_pos : 0 < b
  W_pos : W.Nonempty
  prod_lower : gain  ≤  (b:ℝ)*W.card
  parent : ∀v∈W,coarseLabel (n-k) v=Q
  near : ∀v∈W,incidence (delta (l+(n-k))) C (coarseLabel k p) v ∧ |gridX (delta (l+(n-k))) v|  ≤  1
  dense : ∀v∈W,b  ≤  (tubeFiber k U v).card
  localNC : ∀x r:ℝ,delta (l+(n-k))  ≤  r → 
      ((W.filter (fun v=>|gridX (delta (l+(n-k))) v-x|  ≤  r)).card:ℝ)  ≤  A*W.card*(r/delta l)^θ

def wwActualCDepth (n w N u:ℕ):ℕ:=min n (w*(N-u)-(w-3))

theorem ww_actual_caseC_block {l n w N k:ℕ}{P:Finset GridPoint}{Y:GridPoint → Finset TubeLabel}{s A C η L ν c t:ℝ}
    {G:WWGlobalCellFrame l n w N k P Y s A C}{B:Finset (wwPhysicalCells n P Y)}
    (H:WWGlobalTaggedFrame G B η L ν c t)
    (hw:3  ≤  w)(hTotal:n+w=w*N)(hC:0  ≤  C)(hs:0  ≤  s)(hs1:s  ≤  1)(ht:0  ≤  t)(ht2:t  ≤  2)
    (hη:0 < η)(hc:0 < c)(hν:0 < ν)
    (hBox:∀p∈P,inBox (l+n) p)
    (hInc:∀p∈P,∀T∈Y p,incidence (delta (l+n)) C p T∧|gridX (delta (l+n)) T|  ≤  1)
    (i:WWBroadIndex G B)(hi:(H.F i).tag=2)(p:GridPoint)(T:TubeLabel)(hpT:T∈(H.F i).prep.R.liftRow p):
    let u:=(H.F i).suffix
    let j:=wwActualCDepth n w N u
    let R:=(H.F i).prep.R
    let θ:=min s (min t (2-t))
    let C':=(C+2)*(2:ℝ)^w+4
    let A':=4*(delta (n+w))^(-η)
    let gain:=c/(32*(2*C'+1)*((Nat.log 2 R.k':ℝ)+1))*(delta (w*(N-u)))^(-1+ν/4)*R.k'
    Nonempty (WWPhysicalCBlock l n j i.1.val.val p (P.biUnion Y) (C'+7) (448*(2*C'+1)*A') θ gain):=by
  classical
  intro u j R θ C' A' gain
  obtain ⟨hu,hLen,hHer⟩:=(H.F i).caseC hi
  have hPos:=H.lift_mem i hpT
  let Q:=i.1.val.val
  let a:=wwPaddedPointChart l n w Q p
  have ha:a∈R.D.P:=(R.lift_char hpT).2.1
  let m:=w*(N-u)
  let K₁:=((pointFiber m R.D.P (coarseLabel m a)).biUnion R.D.rows).image (coarseLabel m)
  obtain ⟨b,hb,hNear,hB,hSub,hCut⟩:=hHer a ha
  have hRpos:0 < (R.k':ℝ):=by exact_mod_cast R.k_pos
  have hTheta0:0  ≤  θ:=le_min hs (le_min ht (by linarith))
  have hTheta1:θ  ≤  1:=(min_le_left _ _).trans hs1
  have hThetaS:θ  ≤  s:=min_le_left _ _
  have hCp:0  ≤  C':=by dsimp[C'];positivity
  have hAp:0 < A':=by dsimp[A'];exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (delta_pos _) _)
  have hSlope:∀T∈P.biUnion Y,|gridX (delta (l+n)) T|  ≤  1:=by
    intro T hT;obtain ⟨p,hp,hT⟩:=Finset.mem_biUnion.mp hT;exact (hInc p hp T hT).2
  let M:=max (c/(4*((Nat.log 2 R.k':ℝ)+1))*(delta m)^(-1+ν/4)*(R.k':ℝ)/b)
      ((delta (w*u))^(-s)/(2*(delta (n+w))^(-η)))
  have hM:0 < M:=lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos (delta_pos _) _) (mul_pos (by norm_num) (Real.rpow_pos_of_pos (delta_pos _) _)))
      (max_le_iff.mp (show M  ≤  M from le_rfl)).2
  have hMlo:(delta (w*u))^(-s)/(2*(delta (n+w))^(-η))  ≤  M:=max_le_iff.mp (le_rfl : M  ≤  M) |>.2
  have hMhi:c/(4*((Nat.log 2 R.k':ℝ)+1))*(delta m)^(-1+ν/4)*(R.k':ℝ)/b  ≤  M:=le_max_left _ _
  have hK₁:∀I:Finset (ℝ×ℝ),(∀J∈I,delta (w*u)  ≤  J.2∧J.2  ≤  1) → 
    (∑J∈I,J.2^θ)  ≤  1/A' → M  ≤  ((K₁.filter (fun v=>¬wwHorizontalCut (w*u) I v)).card:ℝ):=by
    intro I hI hI'
    exact hCut I hI hI'
  have hKempty:M  ≤  (K₁.card:ℝ):=by
    have H':=hK₁ ∅ (by simp) (by simp[hAp.le])
    simpa[wwHorizontalCut] using H'
  have hM':0 < max 1 M:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hAA:1  ≤  A'*max 1 M*(delta (w*u))^θ:=by
    have hP:0 < (delta (w*u))^s:=Real.rpow_pos_of_pos (delta_pos _) _
    have hLL:2  ≤  A'*M*(delta (w*u))^s:=by
      have H' := mul_le_mul_of_nonneg_left hMlo hAp.le
      have hh:A'*((delta (w*u))^(-s)/(2*(delta (n+w))^(-η)))=2*(delta (w*u))^(-s):=by
        dsimp[A'];field_simp [(Real.rpow_pos_of_pos (delta_pos _) (-η)).ne'] <;> ring
      rw[hh] at H'
      have H'' := mul_le_mul_of_nonneg_right H' hP.le
      rw[mul_assoc 2,←Real.rpow_add (delta_pos _),neg_add_cancel,Real.rpow_zero,mul_one] at H''
      exact H''
    have hPow: (delta (w*u))^s  ≤  (delta (w*u))^θ:=Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) hThetaS
    exact (by norm_num: (1:ℝ)  ≤  2).trans (hLL.trans (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) hAp.le)
      hPow hP.le (mul_nonneg hAp.le (le_of_lt hM'))))
  have heChart:wwPaddedTubeChart n w=wwGlobalChartFine n (w-3):=by
    funext T;ext <;> simp only [wwPaddedTubeChart,wwPhysicalTubeChart,padLabel,wwGlobalChartFine] <;> ring
  have heLine:wwGlobalPaddedLine l n (w-3) Q p=a:=by
    dsimp[a];ext <;> simp only [wwGlobalPaddedLine,wwGlobalUnpaddedLine,wwPaddedPointChart,padLabel,wwPhysicalPointChart,wwPhysicalPointX,wwPhysicalPointY,wwGlobalChartLineX,wwGlobalChartLineY] <;> ring
  have hE:R.E⊆(tubeFiber n (P.biUnion Y) Q).image (wwGlobalChartFine n (w-3)):=by
    have hh:=H.carrier_sub i
    rw[heChart] at hh
    exact hh
  have hParent:coarseLabel n T=Q:=hPos.2.2
  have hPhysI:=hInc p hPos.1 T (G.Z_sub p hPos.1 hPos.2.1)
  have hB' : 0 < (b:ℝ):=by exact_mod_cast hb
  by_cases hZero:u = 0
  · have hj:j=n:=by unfold j wwActualCDepth;rw[hZero,Nat.sub_zero,←hTotal];omega
    have hm:m=n+w:=by dsimp[m];rw[hZero,Nat.sub_zero,←hTotal]
    have hKU:K₁⊆{(0,0)}:=by
      intro v hv
      have hvE:=hSub v hv
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hvE
      obtain ⟨z',hz',he⟩:=Finset.mem_image.mp (hE hz)
      have hzB:inBox (n+w) z:=by rw[←he,←heChart];exact ww_paddedTube_box n w hw z'
      have hCoarse:inBox 0 (coarseLabel m z):=coarseLabel_box_general 0 m (by simpa[hm] using hzB)
      have hx:0  ≤  (coarseLabel m z).1∧(coarseLabel m z).1 < 1:=by simpa[gridBase] using And.intro hCoarse.1 hCoarse.2.1
      have hy:0  ≤  (coarseLabel m z).2∧(coarseLabel m z).2<1:=by simpa[gridBase] using And.intro hCoarse.2.2.1 hCoarse.2.2.2
      change coarseLabel m z∈({(0,0)}:Finset TubeLabel)
      exact Finset.mem_singleton.mpr (Prod.ext (by change (coarseLabel m z).1=0;omega) (by change (coarseLabel m z).2=0;omega))
    have hKUCard:(K₁.card:ℝ)  ≤  1:=by exact_mod_cast (Finset.card_le_card hKU)
    have hOne:M  ≤  1:=hKempty.trans hKUCard
    have hKK:K₁.Nonempty:=Finset.card_pos.mp (by
      have hh:0 < (K₁.card:ℝ):=hM.trans_le hKempty
      exact_mod_cast hh)
    obtain ⟨v,hv⟩:=hKK
    have hDense:b  ≤  (tubeFiber n (P.biUnion Y) Q).card:=by
      have Hb:=hB v hv
      rw[←Hb]
      have H': (pointFiber m R.E v).card  ≤  (R.E).card:=Finset.card_filter_le _ _
      exact H'.trans ((Finset.card_le_card hE).trans Finset.card_image_le)
    refine ⟨⟨{Q},b,hb,by simp,?_,?_,?_,?_,?_⟩⟩
    · rw[Finset.card_singleton,Nat.cast_one,mul_one]
      have H₁:= (div_le_iff₀ hB').mp (hMhi.trans hOne)
      have hJ:0 < 8*(2*C'+1):=by positivity
      have hJ1:1  ≤  8*(2*C'+1):=by linarith
      have he:gain*(8*(2*C'+1))=c/(4*((Nat.log 2 R.k':ℝ)+1))*(delta m)^(-1+ν/4)*(R.k':ℝ):=by
        dsimp[gain,m];field_simp [show 2*C'+1≠0 by positivity,show ((Nat.log 2 R.k':ℝ)+1)≠0 by positivity] <;> ring
      have hh:gain ≤ gain*(8*(2*C'+1)):=by
        have hG:0 ≤ gain:=by dsimp[gain];exact mul_nonneg (mul_nonneg (div_nonneg hc.le (by positivity)) (Real.rpow_nonneg (delta_pos _).le _)) hRpos.le
        exact (by simpa only [mul_one] using (mul_le_mul_of_nonneg_left hJ1 hG))
      exact hh.trans (by rw[he];simpa only [one_mul] using H₁)
    · intro v hv;rw[Finset.mem_singleton.mp hv,hj,Nat.sub_self];simp[coarseLabel,gridBase,Q]
    · intro v hv;rw[Finset.mem_singleton.mp hv,hj,Nat.sub_self,Nat.add_zero]
      have H':=coarse_incidence_general l n hC (hBox p hPos.1) hPhysI.2 hPhysI.1
      rw[hParent] at H'
      refine ⟨?_,by rw[←hParent];exact coarse_slope_general l n hPhysI.2⟩
      unfold incidence at H' ⊢
      have hCmul: C+4 ≤ C'+7:=by
        have H₂:(1:ℝ) ≤ 2^w:=one_le_pow₀ (by norm_num)
        have H₃:=mul_le_mul_of_nonneg_left H₂ (show 0 ≤ C+2 by linarith)
        dsimp[C'];linarith
      exact H'.trans (mul_le_mul_of_nonneg_right hCmul (delta_pos l).le)
    · intro v hv;rw[Finset.mem_singleton.mp hv,hj];exact hDense
    · intro x r hr
      rw[hj,Nat.sub_self,Nat.add_zero] at hr ⊢
      have hA1:1  ≤  A':=by
        have Hd:=Real.one_le_rpow_of_pos_of_le_one_of_nonpos (delta_pos (n+w)) (delta_le_one _) (by linarith : -η  ≤  0)
        dsimp[A'];linarith
      have hr1:1  ≤  r/delta l:=(le_div_iff₀ (delta_pos _)).mpr (by simpa using hr)
      have hR:1  ≤  (r/delta l)^θ:=Real.one_le_rpow hr1 hTheta0
      have hCount:((( {Q}:Finset TubeLabel).filter (fun v=>|gridX (delta l) v-x|  ≤  r)).card:ℝ)  ≤  1:=by
        exact_mod_cast Finset.card_filter_le _ _
      have H₁:1 ≤ A'*(r/delta l)^θ:=by
        exact (one_le_mul_of_one_le_of_one_le hA1 hR)
      have H₂:1 ≤ 448*(2*C'+1):=by linarith
      exact hCount.trans (by
        rw[Finset.card_singleton,Nat.cast_one,mul_one]
        calc
          _  ≤  A'*(r/delta l)^θ:=H₁
          _  ≤  (448*(2*C'+1))*(A'*(r/delta l)^θ):=by exact (le_mul_of_one_le_left (zero_le_one.trans H₁) H₂)
          _=_:=by ring)
  · have huPos:0 < u:=Nat.pos_of_ne_zero hZero
    have hWm:w  ≤  m:=by dsimp[m];simpa using Nat.mul_le_mul_left w (show 1  ≤  N-u by omega)
    have hu':u < N:=hu
    have hN:m+w*u=n+w:=by dsimp[m];rw[←Nat.mul_add,show N-u+u=N by omega,←hTotal]
    have hj':j=m-(w-3):=by
      dsimp[j,wwActualCDepth]
      apply min_eq_right
      have H':w  ≤  w*u:=by simpa using Nat.mul_le_mul_left w (show 1  ≤  u by omega)
      omega
    have hjn:j  ≤  n:=min_le_left _ _
    have hEq:m=j+(w-3):=by omega
    have hScale:n+3-j=w*u:=by omega
    have hMnear:∀v∈K₁,incidence (delta (n+3-j)) C' (coarseLabel (j+(w-3)) (wwGlobalPaddedLine l n (w-3) Q p)) v:=by
      intro v hv;rw[hScale,←hEq,heLine];exact hNear v hv
    have hMSub:K₁⊆R.E.image (coarseLabel (j+(w-3))):=by rw[←hEq];exact hSub
    have hMDense:∀v∈K₁,(b:ℝ)  ≤  ((tubeFiber (j+(w-3)) R.E v).card:ℝ):=by
      intro v hv;rw[←hEq];exact_mod_cast le_of_eq (hB v hv).symm
    have hMfloor:1  ≤  A'*(max 1 M)*(delta (n+3-j))^θ:=by rw[hScale];exact hAA
    have hList:=ww_hereditary_list_crosswalk hAp hM K₁ hK₁
    rw[←hScale] at hList
    obtain ⟨W,hWlo,hWhi,hWPar,hWNear,hWDense,hWNC⟩:=wwGlobal_localC_restore l n (w-3) j hjn hCp hAp hM' hTheta0 hTheta1
      Q p (hBox p hPos.1) (P.biUnion Y) R.E K₁ hSlope hE hMSub hMnear hMDense hMfloor hList
    have hWp:0 < (W.card:ℝ):=(div_pos hM' (by positivity)).trans_le hWlo
    have hW₀:W.Nonempty:=Finset.card_pos.mp (by exact_mod_cast hWp)
    refine ⟨⟨W,b,hb,hW₀,?_,hWPar,hWNear,?_,?_⟩⟩
    · have hJ:0 < 8*(2*C'+1):=by positivity
      have hMul: max 1 M  ≤  (W.card:ℝ)*(8*(2*C'+1)):=(div_le_iff₀ hJ).mp hWlo
      have HH: c/(4*((Nat.log 2 R.k':ℝ)+1))*(delta m)^(-1+ν/4)*(R.k':ℝ)/b   ≤   (W.card:ℝ)*(8*(2*C'+1)):=
        hMhi.trans ((le_max_right _ _).trans hMul)
      have HH':= (div_le_iff₀ hB').mp HH
      apply (le_of_mul_le_mul_right ?_ hJ)
      have he:gain*(8*(2*C'+1))=c/(4*((Nat.log 2 R.k':ℝ)+1))*(delta m)^(-1+ν/4)*(R.k':ℝ):=by
        dsimp[gain];field_simp [show 2*C'+1≠0 by positivity,show ((Nat.log 2 R.k':ℝ)+1)≠0 by positivity] <;> ring
      rw[he]
      exact HH'.trans_eq (by ring)
    · intro v hv;exact_mod_cast hWDense v hv
    · intro x r hr
      have hMsize:max 1 M  ≤  (W.card:ℝ)*(8*(2*C'+1)):=(div_le_iff₀ (by positivity)).mp hWlo
      refine (hWNC x r hr).trans ?_
      calc
        _  ≤  56*A'*((W.card:ℝ)*(8*(2*C'+1)))*(r/delta l)^θ:=mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hMsize (by positivity)) (Real.rpow_nonneg (div_nonneg ((delta_pos _).le.trans hr) (delta_pos _).le) _)
        _=_:=by ring

end
end R532.OS29
