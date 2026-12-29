module
public import R532.OS29.HorizontalProduct

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- A product configuration in the literal physical dyadic grid, with
one common explicit loss parameter. The adapter to OSProductConfig is
pure coordinate identification. -/
structure RealProductConfig (n:ℕ)(s τ K:ℝ) where
  Y : Finset ℝ
  X : ℝ→Finset ℝ
  R : ℝ→ℝ→Finset TubeLabel
  Y_box : realGridBox n 1 Y
  Y_pos : (delta n)^(-τ)/K≤Y.card
  Y_nc : lineNC (delta n) τ K Y
  X_box : ∀y∈Y,realGridBox n 4 (X y)
  X_pos : ∀y∈Y,(delta n)^(-s)/K≤(X y).card
  X_upper : ∀y∈Y,((X y).card:ℝ)≤K*(delta n)^(-s)
  X_nc : ∀y∈Y,lineNC (delta n) s K (X y)
  R_pos : ∀y∈Y,∀x∈X y,(delta n)^(-s)/K≤(R y x).card
  R_upper : ∀y∈Y,∀x∈X y,((R y x).card:ℝ)≤K*(delta n)^(-s)
  R_nc : ∀y∈Y,∀x∈X y,slopeNC (delta n) s K (R y x)
  R_box : ∀y∈Y,∀x∈X y,∀T∈R y x,|T.1|≤gridBase n∧|T.2|≤6*gridBase n
  R_residual : ∀y∈Y,∀x∈X y,∀T∈R y x,
    |gridX (delta n) T*y+gridY (delta n) T-x|≤2*delta n

def RealProductConfig.tubes {n:ℕ}{s τ K:ℝ}(D:RealProductConfig n s τ K):Finset TubeLabel:=
    D.Y.biUnion fun y=>(D.X y).biUnion (D.R y)

/-- All physical product geometry from one selected actual coarse tube.
The supplied energy and rich row budgets are exactly those produced by
A.3–A.4, not a product hypothesis. -/
theorem real_product_from_common (n J:ℕ){s τ A B C C' m M E K:ℝ}
    (hs:0≤s)(hτ:0≤τ)(hA:1≤A)(hB:1≤B)(hC:0≤C)(hC':1≤C')
    (hm:0<m)(hM:0<M)(hE:0≤E)(hK:1≤K)
    (hSmall:C*delta n≤1/2)(hJ:C+3≤J)(hJbox:(J:ℤ)≤gridBase n)
    (Q:Finset GridPoint)(hQ:Q.Nonempty)(hQbox:∀q∈Q,inBox n q)
    (T₀:TubeLabel)(hSlope:|gridX (delta n) T₀|≤1)
    (hQNC:pointNC (delta n) τ B Q)(hQinc:∀q∈Q,incidence (delta n) C' q T₀)
    (Good:GridPoint→Finset GridPoint)(hGood:∀q∈Q,(Good q).Nonempty)
    (hGoodBox:∀q∈Q,∀p∈Good q,inBox (2*n) p∧coarseLabel n p=q)
    (U:Finset TubeLabel)(rows:GridPoint→Finset TubeLabel)
    (hsub:∀q∈Q,∀p∈Good q,rows p⊆U)
    (hNC:∀q∈Q,∀p∈Good q,slopeNC (delta (2*n)) s A (rows p))
    (hInj:∀q∈Q,∀p∈Good q,Set.InjOn (gridX (delta (2*n))) (rows p))
    (hMrow:∀q∈Q,∀p∈Good q,(rows p).card≤M)
    (hshape:∀q∈Q,∀p∈Good q,∀T∈rows p,incidence (delta (2*n)) C p T)
    (hRich:∀q∈Q,∀p∈Good q,m≤(((rows p).filter fun T=>coarseLabel n T=T₀).card:ℝ))
    (hEnergy:∀q∈Q,directionEnergy (delta n) s ((Good q).image (localLabel n)) T₀≤E*((Good q).card:ℝ)^2)
    (hKY:4*(B*(2+2*C')^τ)≤K)(hKX:4*max 1 (4*E*4^s)≤K)
    (hKRl:(delta n)^(-s)/K≤m)(hKRu:A*(delta n)^s*M≤K*(delta n)^(-s))
    (hKRnc:A*(delta n)^s*M/m≤K):
    ∃D:RealProductConfig n s τ K,
      D.tubes⊆rowExpansion n J (U.filter fun T=>coarseLabel n T=T₀):=by
  let d:=delta n
  let W:=rowExpansion n J (U.filter fun T=>coarseLabel n T=T₀)
  obtain ⟨Y,hYsub,hYl,hYu,hYNC⟩:=coarse_vertical_thin (delta_pos n) (delta_le_one n)
    hτ hB hC' Q hQ T₀ hQNC hQinc hSlope
  have hYbox:realGridBox n 1 Y:=by
    intro y hy
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp (hYsub hy)
    obtain ⟨_,_,hq0,hq1⟩:=hQbox q hq
    exact ⟨q.2,hq0,by simpa using hq1,rfl⟩
  have hYpos:d^(-τ)/K≤Y.card:=by
    apply le_trans _ hYl
    have hb:0<B*(2+2*C')^τ:=by positivity
    exact div_le_div_of_nonneg_left (by positivity [delta_pos n]) (by positivity) (by linarith)
  have hYnc:lineNC d τ K Y:=lineNC_enlarge (delta_pos n) hKY hYNC
  have hRow:∀y∈Y,∃X:Finset ℝ,realGridBox n 4 X∧
      d^(-s)/K≤X.card ∧ (X.card:ℝ)≤K*d^(-s)∧lineNC d s K X∧
      ∀x∈X,∃R⊆W,d^(-s)/K≤(R.card:ℝ)∧(R.card:ℝ)≤K*d^(-s)∧slopeNC d s K R∧
        ∀T∈R,|T.1|≤gridBase n∧|T.2|≤6*gridBase n∧
          |gridX d T*y+gridY d T-x|≤2*d:=by
    intro y hy
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp (hYsub hy)
    obtain ⟨X,hXbox,hXl,hXu,hXnc,hR⟩:=actual_horizontal_product n J hs hA hC hm hM hE hSmall hJ hJbox
      (Good q) q (hGood q hq) (fun p hp=>(hGoodBox q hq p hp).2) (fun p hp=>(hGoodBox q hq p hp).1)
      T₀ U rows (hsub q hq) (hNC q hq) (hInj q hq) (hMrow q hq) (hshape q hq) (hRich q hq) (hEnergy q hq)
    refine ⟨X,hXbox,?_,?_,lineNC_enlarge (delta_pos n) hKX hXnc,?_⟩
    · apply le_trans _ hXl
      exact div_le_div_of_nonneg_left (by positivity [delta_pos n]) (by positivity) (by linarith [le_max_left (1:ℝ) (4*E*4^s)])
    · exact hXu.trans (le_mul_of_one_le_left (by positivity [delta_pos n]) hK)
    · intro x hx
      obtain ⟨R,hRsub,hRl,hRu,hRnc,hRbox⟩:=hR x hx
      refine ⟨R,hRsub,hKRl.trans hRl,hRu.trans hKRu,?_,hRbox⟩
      intro u r hr
      exact (hRnc _ _ hr).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKRnc (Real.rpow_nonneg ((delta_pos n).trans_le hr).le _)) (by positivity))
  classical
  choose X hXBox hXPos hXUpper hXNC hR using hRow
  have hRow' : ∀y:ℝ,∃X':Finset ℝ, ∀hy:y∈Y,X'=X y hy:=by
    intro y
    by_cases hy:y∈Y
    · exact ⟨X y hy,fun _=>rfl⟩
    · exact ⟨∅,fun hy'=>False.elim (hy hy')⟩
  choose X' hX' using hRow'
  have hAll:∀y x:ℝ,∃R:Finset TubeLabel,∀hy:y∈Y,∀hx:x∈X' y,R⊆W∧d^(-s)/K≤(R.card:ℝ)∧
      (R.card:ℝ)≤K*d^(-s)∧slopeNC d s K R∧
      ∀T∈R,|T.1|≤gridBase n∧|T.2|≤6*gridBase n∧|gridX d T*y+gridY d T-x|≤2*d:=by
    intro y x
    by_cases hy:y∈Y
    · by_cases hx:x∈X' y
      · rw [hX' y hy] at hx
        obtain ⟨R,hRsub,hRl,hRu,hRnc,hRbox⟩:=hR y hy x hx
        exact ⟨R,fun _ _=>⟨hRsub,hRl,hRu,hRnc,hRbox⟩⟩
      · exact ⟨∅,fun _ hx'=>False.elim (hx hx')⟩
    · exact ⟨∅,fun hy' _=>False.elim (hy hy')⟩
  choose R hRall using hAll
  let D:RealProductConfig n s τ K :=
    { Y:=Y, X:=X', R:=R, Y_box:=hYbox,Y_pos:=hYpos,Y_nc:=hYnc,
      X_box:=fun y hy=>by rw [hX' y hy]; exact hXBox y hy,
      X_pos:=fun y hy=>by rw [hX' y hy]; exact hXPos y hy,
      X_upper:=fun y hy=>by rw [hX' y hy]; exact hXUpper y hy,
      X_nc:=fun y hy=>by rw [hX' y hy]; exact hXNC y hy,
      R_pos:=fun y hy x hx=>(hRall y x hy hx).2.1,
      R_upper:=fun y hy x hx=>(hRall y x hy hx).2.2.1,
      R_nc:=fun y hy x hx=>(hRall y x hy hx).2.2.2.1,
      R_box:=fun y hy x hx T hT=>⟨((hRall y x hy hx).2.2.2.2 T hT).1,((hRall y x hy hx).2.2.2.2 T hT).2.1⟩,
      R_residual:=fun y hy x hx T hT=>((hRall y x hy hx).2.2.2.2 T hT).2.2 }
  refine ⟨D,?_⟩
  intro T hT
  obtain ⟨y,hy,hT'⟩:=Finset.mem_biUnion.mp hT
  obtain ⟨x,hx,hT''⟩:=Finset.mem_biUnion.mp hT'
  exact (hRall y x hy hx).1 hT''

end
end R532.OS29
