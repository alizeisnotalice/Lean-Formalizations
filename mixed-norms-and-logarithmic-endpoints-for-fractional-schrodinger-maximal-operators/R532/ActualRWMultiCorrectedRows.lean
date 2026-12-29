module
public import R532.ActualRWMultiTubeCorrection

@[expose] public section
namespace R532.OS29
open Set Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 4500000

def rwMultiCorrectionShifts (J:ℕ):Finset TubeLabel:=
    ({0,-1}:Finset ℤ).product (Finset.Icc (-(J:ℤ)) (J:ℤ))
def rwMultiCorrectionLoss (J:ℕ):ℕ:=2*(2*J+1)

theorem rwMultiCorrectionShifts_card (J:ℕ):
    (rwMultiCorrectionShifts J).card=rwMultiCorrectionLoss J:=by
  simp [rwMultiCorrectionShifts,rwMultiCorrectionLoss,Finset.card_product,Int.card_Icc]
  omega

theorem rwMultiCorrectionShifts_nonempty (J:ℕ):(rwMultiCorrectionShifts J).Nonempty:=by
  exact Finset.card_pos.mp (by rw [rwMultiCorrectionShifts_card];unfold rwMultiCorrectionLoss;omega)

def rwMultiCorrectionShift (n:ℕ) (p:GridPoint) (T:TubeLabel):TubeLabel:=
    rwMultiCorrectedTube n p T-T

theorem rwMultiCorrectionShift_mem {n J:ℕ}{p:GridPoint}{T:TubeLabel}{C:ℝ}
    (hJ:C+2 ≤ J) (hp:inBox n p) (ha:|gridX (delta n) T| ≤ 1) (hI:incidence (delta n) C p T):
    rwMultiCorrectionShift n p T ∈ rwMultiCorrectionShifts J:=by
  have hSlope: (rwMultiCorrectedTube n p T).1=T.1 ∨ (rwMultiCorrectedTube n p T).1=T.1-1:=
    (rwMultiCorrected_slope ha).2.2
  have hShift:=abs_le.mp ((rwMultiCorrected_intercept_shift hp ha hI).trans hJ)
  have h1:-(J:ℤ) ≤ (rwMultiCorrectedTube n p T).2-T.2:=by exact_mod_cast hShift.1
  have h2:(rwMultiCorrectedTube n p T).2-T.2 ≤ (J:ℤ):=by exact_mod_cast hShift.2
  apply Finset.mem_product.mpr
  constructor
  · change (rwMultiCorrectedTube n p T).1-T.1∈({0,-1}:Finset ℤ)
    rcases hSlope with H|H
    · rw [H,sub_self];simp
    · have he:(rwMultiCorrectedTube n p T).1-T.1= -1:=by omega
      rw [he];simp
  · exact Finset.mem_Icc.mpr ⟨h1,h2⟩

theorem rwMultiCorrectionShift_eq {n:ℕ}{p:GridPoint}{T e:TubeLabel}
    (h:rwMultiCorrectionShift n p T=e):
    rwMultiCorrectedTube n p T=T+e:=by
  unfold rwMultiCorrectionShift at h
  rw [←h]
  abel

/-- Genuine translated row selected inside each incident row. All chosen
tubes have one common correction shift, so row cardinal and slope
nonconcentration have exactly the asserted loss. -/
theorem rwMultiCorrection_select {n M J:ℕ}{s A C:ℝ}
    (hJ:C+2 ≤ J) (hM:0 < M) (D:NiceConfig n s A C M):
    ∃E:GridPoint → TubeLabel,∃V:GridPoint → Finset TubeLabel,∃m:ℕ,
      0 < m ∧ M ≤ rwMultiCorrectionLoss J*m ∧ 
      ∀p∈D.P,E p∈rwMultiCorrectionShifts J ∧ V p⊆D.rows p ∧ (V p).card=m ∧ 
        ∀T∈V p,rwMultiCorrectedTube n p T=T+E p:=by
  let S:=rwMultiCorrectionShifts J
  let w:=fun p e=>((D.rows p).filter (fun T=>rwMultiCorrectionShift n p T=e)).card
  have hRows:∀p:GridPoint,∃e:TubeLabel,∀hp:p∈D.P,
      e∈S ∧ M ≤ S.card*w p e:=by
    intro p
    by_cases hp:p∈D.P
    · have hm:(↑(D.rows p):Set TubeLabel).MapsTo (rwMultiCorrectionShift n p) S:=by
        intro T hT
        exact rwMultiCorrectionShift_mem hJ (D.P_box p hp) (D.row_inc p hp T hT).2 (D.row_inc p hp T hT).1
      have H:(D.rows p).card=∑e∈S,w p e:=Finset.card_eq_sum_card_fiberwise hm
      obtain ⟨e,he,hmax⟩:=R532.ww_weighted_pigeonhole S (rwMultiCorrectionShifts_nonempty J) (w p)
      rw [D.row_card p hp] at H
      exact ⟨e,fun _=>⟨he,H.le.trans hmax⟩⟩
    · exact ⟨0,fun hh=>False.elim (hp hh)⟩
  choose E hE using hRows
  let W:=fun p=>(D.rows p).filter (fun T=>rwMultiCorrectionShift n p T=E p)
  let H:=D.P.image (fun p=>(W p).card)
  have hH:H.Nonempty:=D.P_pos.image _
  let m:=H.min' hH
  have hmMass:M ≤ rwMultiCorrectionLoss J*m:=by
    obtain ⟨p,hp,he⟩:=Finset.mem_image.mp (Finset.min'_mem H hH)
    have h:= (hE p hp).2
    rw [rwMultiCorrectionShifts_card] at h
    change M ≤ rwMultiCorrectionLoss J*(W p).card at h
    exact h.trans_eq (congrArg (rwMultiCorrectionLoss J * ·) he)
  have hm:0 < m:=by
    by_contra! h
    have he:m=0:=by omega
    rw [he,mul_zero] at hmMass
    omega
  have hV:∀p:GridPoint,∃V:Finset TubeLabel,∀hp:p∈D.P,V⊆W p ∧ V.card=m:=by
    intro p;by_cases hp:p∈D.P
    · obtain ⟨V,hV,hVc⟩:=Finset.exists_subset_card_eq (Finset.min'_le H (W p).card (Finset.mem_image.mpr ⟨p,hp,rfl⟩))
      exact ⟨V,fun _=>⟨hV,hVc⟩⟩
    · exact ⟨∅,fun hh=>False.elim (hp hh)⟩
  choose V hV using hV
  refine ⟨E,V,m,hm,hmMass,?_⟩
  intro p hp
  exact ⟨(hE p hp).1,(hV p hp).1.trans (Finset.filter_subset _ _),(hV p hp).2,
    fun T hT=>rwMultiCorrectionShift_eq (Finset.mem_filter.mp ((hV p hp).1 hT)).2⟩

def rwMultiCorrectedPairSet (P:Finset GridPoint) (E:GridPoint → TubeLabel) (V:GridPoint → Finset TubeLabel):Finset (GridPoint×TubeLabel):=
    P.biUnion (fun p=>(V p).image (fun T=>(rwMultiSwap p,T+E p)))

theorem rwMultiCorrectedPairSet_row {P:Finset GridPoint}(E:GridPoint → TubeLabel) (V:GridPoint → Finset TubeLabel)
    {p:GridPoint}(hp:p∈P):
    R532.rwTubeRow (rwMultiCorrectedPairSet P E V) (rwMultiSwap p)=(V p).image (fun T=>T+E p):=by
  ext T
  simp only [R532.rwTubeRow,rwMultiCorrectedPairSet,Finset.mem_image,Finset.mem_filter,Finset.mem_biUnion]
  constructor
  · rintro ⟨x,⟨⟨q,hq,U,hU,hx⟩,hp'⟩,hT⟩
    have hq':q=p:=rwMultiSwap_inj ((congrArg Prod.fst hx).trans hp')
    subst q
    exact ⟨U,hU,(congrArg Prod.snd hx).trans hT⟩
  · rintro ⟨U,hU,rfl⟩
    exact ⟨(rwMultiSwap p,U+E p),⟨⟨p,hp,U,hU,rfl⟩,rfl⟩,rfl⟩

theorem rwMultiCorrectedPairSet_tubes {P U:Finset GridPoint}{J:ℕ}
    {E:GridPoint → TubeLabel}{V:GridPoint → Finset TubeLabel}
    (hE:∀p∈P,E p∈rwMultiCorrectionShifts J) (hV:∀p∈P,V p⊆U):
    ((rwMultiCorrectedPairSet P E V).image Prod.snd).card ≤ rwMultiCorrectionLoss J*U.card:=by
  let W:=(rwMultiCorrectionShifts J).product U
  have hSub:(rwMultiCorrectedPairSet P E V).image Prod.snd⊆W.image (fun z=>z.2+z.1):=by
    intro T hT
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hT
    obtain ⟨p,hp,hxp⟩:=Finset.mem_biUnion.mp hx
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hxp
    exact Finset.mem_image.mpr ⟨(E p,t),Finset.mem_product.mpr ⟨hE p hp,hV p hp ht⟩,rfl⟩
  calc
    _ ≤ (W.image (fun z=>z.2+z.1)).card:=Finset.card_le_card hSub
    _ ≤ W.card:=Finset.card_image_le
    _ = _:=by simp [W,Finset.card_product,rwMultiCorrectionShifts_card]

/-- Actual ball-density in slope/intercept plane follows from genuine
direction nonconcentration of the original row and count retention.
The translated row is injective, and a meeting cell's lower slope
coordinate is within 2r of the ball center. -/
theorem rwMultiCorrected_row_ball {d s A L:ℝ}(hd:0 < d) (hs:0 ≤ s) (hs1:s ≤ 1)
    (hA:0 ≤ A) (hL:0 ≤ L) (U V:Finset TubeLabel) (hV:V⊆U)
    (hLoss:(U.card:ℝ) ≤ L*V.card) (hNC:slopeNC d s A U) (e:TubeLabel):
    R532.rwBallDensity (V.image (fun T=>T+e)) d s (2*A*L):=by
  let f:=fun T:TubeLabel=>T+e
  let Q:=V.image f
  have hF:Function.Injective f:=fun x y h=>add_right_cancel h
  have hQ:Q.card=V.card:=Finset.card_image_of_injective _ hF
  intro z r hr hr1
  let W:=U.filter (fun T=>|gridX d T-(z.re-d*(e.1:ℝ))| ≤ 2*r)
  have hSub:R532.rwMeetingCells Q d r z⊆W.image f:=by
    intro t ht
    obtain ⟨htQ,x,⟨y,hy,rfl⟩,hx⟩:=Finset.mem_filter.mp ht
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp htQ
    have hDist:|y.1-z.re| < r:=by
      have hd':dist (R532.rwComplexPoint y) z < r:=hx
      rw [dist_eq_norm] at hd'
      exact (Complex.abs_re_le_norm (R532.rwComplexPoint y-z)).trans_lt hd'
    have hδ:|y.1-gridX d (f T)| < d:= (R532.rwCell_coordinate_close hy (R532.rwCell_lower_mem hd (f T))).1
    have he:gridX d T-(z.re-d*(e.1:ℝ))=gridX d (f T)-z.re:=by
      simp only [gridX,f,Prod.fst_add,Int.cast_add]
      ring
    have hW:T∈W:=Finset.mem_filter.mpr ⟨hV hT,by
      rw [he]
      have H:=abs_sub_le (gridX d (f T)) y.1 z.re
      rw [abs_sub_comm (gridX d (f T)) y.1] at H
      exact H.trans (by linarith)⟩
    exact Finset.mem_image.mpr ⟨T,hW,rfl⟩
  have hCount:((R532.rwMeetingCells Q d r z).card:ℝ) ≤ W.card:=by
    exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le
  have hrp:0 < r:=hd.trans_le hr
  have H:=hNC (z.re-d*(e.1:ℝ)) (2*r) (by linarith)
  change (W.card:ℝ) ≤ A*(2*r)^s*U.card at H
  have h2:(2:ℝ)^s ≤ 2:=by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hs1
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hrp.le] at H
  change ((R532.rwMeetingCells Q d r z).card:ℝ) ≤ 2*A*L*r^s*Q.card
  rw [hQ]
  calc
    _ ≤ A*(2^s*r^s)*U.card:=hCount.trans H
    _ ≤ A*(2*r^s)*(L*V.card):=by gcongr
    _ = _:=by ring

/-- Exact physical receiver for all actual local tolerance-C
configurations. Correcting and choosing one shift per row costs only a
constant squared in the normalized ratio, not a scale power. -/
theorem rwMultiCorrected_configuration {n M J:ℕ}{s A C:ℝ}
    (hs:0 ≤ s) (hs1:s ≤ 1) (hA:0 ≤ A) (hJ:C+2 ≤ J) (hM:0 < M)
    (D:NiceConfig n s A C M):
    ∃m:ℕ,0 < m ∧ ∃R:Finset (GridPoint×TubeLabel),
      M ≤ rwMultiCorrectionLoss J*m ∧ 
      ((R.image Prod.snd).card:ℝ) ≤ rwMultiCorrectionLoss J*D.U.card ∧ 
      (∀x∈R,x.1∈D.P.image rwMultiSwap ∧ R532.rwIncident (delta n) x.1 x.2) ∧ 
      (∀u∈R.image Prod.snd,-1 ≤ delta n*u.1 ∧ delta n*((u.1:ℝ)+1) ≤ 1) ∧ 
      (∀q∈D.P.image rwMultiSwap,(R532.rwTubeRow R q).card=m) ∧ 
      (∀q∈D.P.image rwMultiSwap,R532.rwBallDensity (R532.rwTubeRow R q) (delta n) s (2*A*rwMultiCorrectionLoss J)):=by
  obtain ⟨E,V,m,hm,hMloss,hV⟩:=rwMultiCorrection_select hJ hM D
  let R:=rwMultiCorrectedPairSet D.P E V
  refine ⟨m,hm,R,hMloss,?_,?_,?_,?_,?_⟩
  · exact_mod_cast rwMultiCorrectedPairSet_tubes (fun p hp=>(hV p hp).1) (fun p hp=>(hV p hp).2.1.trans (D.row_sub p hp))
  · intro x hx
    obtain ⟨p,hp,hx'⟩:=Finset.mem_biUnion.mp hx
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hx'
    exact ⟨Finset.mem_image_of_mem _ hp,(hV p hp).2.2.2 t ht ▸ rwMultiCorrected_incident n p t⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨p,hp,hxp⟩:=Finset.mem_biUnion.mp hx
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hxp
    have H:=rwMultiCorrected_slope_physical (p:=p) (D.row_inc p hp t ((hV p hp).2.1 ht)).2
    rw [(hV p hp).2.2.2 t ht] at H
    exact ⟨H.1,H.2.1⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    rw [rwMultiCorrectedPairSet_row E V hp,Finset.card_image_of_injective _ (fun x y h=>add_right_cancel h)]
    exact (hV p hp).2.2.1
  · intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    rw [rwMultiCorrectedPairSet_row E V hp]
    have hL:((D.rows p).card:ℝ) ≤ (rwMultiCorrectionLoss J:ℝ)*(V p).card:=by
      rw [D.row_card p hp,(hV p hp).2.2.1]
      exact_mod_cast hMloss
    exact rwMultiCorrected_row_ball (delta_pos n) hs hs1 hA (by positivity) _ _ (hV p hp).2.1 hL (D.row_nc p hp) (E p)

end
end R532.OS29
