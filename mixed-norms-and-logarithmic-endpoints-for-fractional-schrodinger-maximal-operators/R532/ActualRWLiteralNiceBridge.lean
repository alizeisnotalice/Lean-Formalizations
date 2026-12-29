module
public import R532.ActualRWMultiSemiBlock

@[expose] public section
namespace R532.OS29
open Set Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 5000000

theorem rwLiteral_cell_box {n:ℕ}{p:GridPoint}
    (hp:R532.rwCell (delta n) p⊆Set.Ico (0:ℝ) 1 ×ˢ Set.Ico 0 1):inBox n p:=by
  have hd:=delta_pos n
  have hG:=delta_mul_base n
  obtain ⟨hx,hy⟩:=hp (R532.rwCell_lower_mem hd p)
  have h1:0 ≤ (p.1:ℝ):=nonneg_of_mul_nonneg_right hx.1 hd
  have h2:(p.1:ℝ)<gridBase n:=by
    apply (mul_lt_mul_iff_right₀ hd).mp
    nlinarith [hx.2]
  have h3:0 ≤ (p.2:ℝ):=nonneg_of_mul_nonneg_right hy.1 hd
  have h4:(p.2:ℝ)<gridBase n:=by
    apply (mul_lt_mul_iff_right₀ hd).mp
    nlinarith [hy.2]
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2,by exact_mod_cast h3,by exact_mod_cast h4⟩

/-- Physical RW incidence is transported to the actual corner
residual of the reflected chart, with fixed tolerance four. -/
theorem rwLiteral_incidence_corner {d:ℝ} (hd:0 < d){p T:GridPoint}
    (hp:R532.rwCell d p⊆Set.Ico (0:ℝ) 1 ×ˢ Set.Ico 0 1)
    (hT:-1 ≤ d*T.1 ∧ d*((T.1:ℝ)+1) ≤ 1) (hI:R532.rwIncident d p T):
    incidence d 4 (rwMultiSwap p) T ∧ |gridX d T| ≤ 1:=by
  obtain ⟨z,⟨w,hw,rfl⟩,v,hv,hLine⟩:=hI
  let x:=gridX d p
  let y:=gridY d p
  let a:=gridX d T
  let b:=gridY d T
  have hx0:0≤x:=(hp (R532.rwCell_lower_mem hd p)).1.1
  have hx:|x| ≤ 1:=abs_le.mpr ⟨by linarith,(hp (R532.rwCell_lower_mem hd p)).1.2.le⟩
  have ha:|a| ≤ 1:=abs_le.mpr ⟨hT.1,by dsimp[a,gridX];nlinarith [hT.2]⟩
  have hv1:|v.1| ≤ 1:=abs_le.mpr ⟨hT.1.trans hv.1.1,hv.1.2.le.trans hT.2⟩
  have hPdiff:=R532.rwCell_coordinate_close hw (R532.rwCell_lower_mem hd p)
  have hTdiff:=R532.rwCell_coordinate_close hv (R532.rwCell_lower_mem hd T)
  change |w.1-x|<d ∧ |w.2-y|<d at hPdiff
  change |v.1-a|<d ∧ |v.2-b|<d at hTdiff
  have hL:w.2=v.1*w.1+v.2:=hLine
  have he:a*x+b-y=(a-v.1)*x+v.1*(x-w.1)+(b-v.2)+(w.2-y):=by linarith [show _= _ from (by ring : (a-v.1)*x+v.1*(x-w.1)+(b-v.2)+(w.2-y)=a*x+b-y+(w.2-(v.1*w.1+v.2)))]
  have h1:|(a-v.1)*x| ≤ d:=by rw [abs_mul,abs_sub_comm];exact (mul_le_mul hTdiff.1.le hx (abs_nonneg _) hd.le).trans_eq (mul_one _)
  have h2:|v.1*(x-w.1)| ≤ d:=by
    rw [abs_mul,abs_sub_comm]
    exact (mul_le_mul hv1 hPdiff.1.le (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have h3:|b-v.2| ≤ d:=by rw [abs_sub_comm];exact hTdiff.2.le
  have h4:|w.2-y| ≤ d:=hPdiff.2.le
  refine ⟨?_,ha⟩
  change |a*x+b-y| ≤ 4*d
  rw [he]
  linarith [abs_add_le ((a-v.1)*x) (v.1*(x-w.1)),
    abs_add_le ((a-v.1)*x+v.1*(x-w.1)) (b-v.2),
    abs_add_le ((a-v.1)*x+v.1*(x-w.1)+(b-v.2)) (w.2-y)]

/-- Entire original physical row on a true incident point. Small
slope interval forces intercept into a same-size interval, so
original Euclidean tube NC gives slope NC with constant 7. -/
theorem rwLiteral_row_slope {d s A:ℝ} (hd:0 < d) (hs:0 ≤ s) (hs1:s ≤ 1) (hA:1 ≤ A)
    (p:GridPoint) (hP:R532.rwCell d p⊆Set.Ico (0:ℝ) 1 ×ˢ Set.Ico 0 1)
    (V:Finset TubeLabel) (hI:∀T∈V,incidence d 4 (rwMultiSwap p) T)
    (hBall:R532.rwBallDensity V d s A):
    slopeNC d s (7*A) V:=by
  let x:=gridX d p
  let y:=gridY d p
  have hx0:0≤x:=(hP (R532.rwCell_lower_mem hd p)).1.1
  have hx:|x| ≤ 1:=abs_le.mpr ⟨by linarith,(hP (R532.rwCell_lower_mem hd p)).1.2.le⟩
  intro u r hr
  let F:=V.filter (fun T=>|gridX d T-u| ≤ r)
  let z:ℂ:=⟨u,y-u*x⟩
  have hrp:0 < r:=hd.trans_le hr
  have h7:(7:ℝ)^s ≤ 7:=by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 7) hs1
  by_cases hSmall:7*r ≤ 1
  · have hSub:F⊆R532.rwMeetingCells V d (7*r) z:=by
      intro T hT
      obtain ⟨hTV,hSlope⟩:=Finset.mem_filter.mp hT
      have hRes:=hI T hTV
      let a:=gridX d T
      let b:=gridY d T
      change |a*x+b-y| ≤ 4*d at hRes
      have hb:|b-(y-u*x)| ≤ 5*r:=by
        rw [show b-(y-u*x)=(a*x+b-y)+(u-a)*x by ring]
        have h:|(u-a)*x| ≤ r:=by
          rw [abs_mul,abs_sub_comm]
          exact (mul_le_mul hSlope hx (abs_nonneg _) hrp.le).trans_eq (mul_one _)
        exact (abs_add_le _ _).trans (by linarith)
      have hDist:dist (R532.rwComplexPoint (a,b)) z < 7*r:=by
        rw [dist_eq_norm]
        apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
        change |a-u|+|b-(y-u*x)|<7*r
        linarith
      exact Finset.mem_filter.mpr ⟨hTV,⟨R532.rwComplexPoint (a,b),
        ⟨(a,b),R532.rwCell_lower_mem hd T,rfl⟩,hDist⟩⟩
    have hC:((F.card:ℕ):ℝ) ≤ (R532.rwMeetingCells V d (7*r) z).card:=by exact_mod_cast Finset.card_le_card hSub
    have H:=hBall z (7*r) (by linarith) hSmall
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 7) hrp.le] at H
    exact hC.trans (H.trans ((by gcongr : A*(7^s*r^s)*V.card ≤ A*(7*r^s)*V.card).trans_eq (by ring)))
  · have hR:1 ≤ (7*r)^s:=Real.one_le_rpow (le_of_not_ge hSmall) hs
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 7) hrp.le] at hR
    have hR':1 ≤ 7*A*r^s:=hR.trans (by
      have H:(7:ℝ)^s ≤ 7*A:=h7.trans (by nlinarith)
      gcongr)
    exact (by exact_mod_cast Finset.card_filter_le V _ : (F.card:ℝ) ≤ V.card).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hR' (Nat.cast_nonneg V.card))

theorem rwLiteral_pointNC {d t A:ℝ} (hd:0 < d) (ht:0 ≤ t) (ht2:t ≤ 2) (hA:1 ≤ A)
    (P:Finset GridPoint) (hBall:R532.rwBallDensity P d t A):
    pointNC d t (9*A) (P.image rwMultiSwap):=by
  let Q:=P.image rwMultiSwap
  have hQ:Q.card=P.card:=Finset.card_image_of_injective _ rwMultiSwap_inj
  intro q r hr
  let F:=Q.filter (fun p=>gridDist d q p ≤ r)
  let z:ℂ:=⟨gridY d q,gridX d q⟩
  have hrp:0 < r:=hd.trans_le hr
  have h3:(3:ℝ)^t ≤ 9:=(Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) ht2).trans_eq (by norm_num [Real.rpow_two])
  by_cases hSmall:3*r ≤ 1
  · have hSub:F⊆(R532.rwMeetingCells P d (3*r) z).image rwMultiSwap:=by
      intro p hp
      obtain ⟨hpQ,hpd⟩:=Finset.mem_filter.mp hp
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hpQ
      have h1:|gridX d q-gridY d u| ≤ r:=(le_max_left _ _).trans hpd
      have h2:|gridY d q-gridX d u| ≤ r:=(le_max_right _ _).trans hpd
      have hDist:dist (R532.rwComplexPoint (gridX d u,gridY d u)) z < 3*r:=by
        rw [dist_eq_norm]
        apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
        change |gridX d u-gridY d q|+|gridY d u-gridX d q|<3*r
        rw [abs_sub_comm (gridX d u),abs_sub_comm (gridY d u)]
        linarith
      exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,⟨R532.rwComplexPoint (gridX d u,gridY d u),
        ⟨_,R532.rwCell_lower_mem hd u,rfl⟩,hDist⟩⟩,rfl⟩
    have hC:(F.card:ℝ) ≤ (R532.rwMeetingCells P d (3*r) z).card:=by
      exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le
    have H:=hBall z (3*r) (by linarith) hSmall
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hrp.le] at H
    change (F.card:ℝ) ≤ 9*A*r^t*Q.card
    rw [hQ]
    exact hC.trans (H.trans ((by gcongr : A*(3^t*r^t)*P.card ≤ A*(9*r^t)*P.card).trans_eq (by ring)))
  · have H:1 ≤ (3*r)^t:=Real.one_le_rpow (le_of_not_ge hSmall) ht
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hrp.le] at H
    have H':1 ≤ 9*A*r^t:=H.trans (by
      have H1:(3:ℝ)^t ≤ 9*A:=h3.trans (by nlinarith)
      gcongr)
    exact (by exact_mod_cast Finset.card_filter_le Q _ : (F.card:ℝ) ≤ Q.card).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right H' (Nat.cast_nonneg Q.card))

/-- Exact bridge from the manuscript's original physical nice
configuration with common row cardinal M into the actual finite
OS29 chart. No point or tube loss occurs. -/
theorem rwLiteral_to_Nice {n M:ℕ}{s t A:ℝ} (hs:0 ≤ s) (hs1:s ≤ 1) (ht:0 ≤ t) (ht2:t ≤ 2) (hA:1 ≤ A) (hM:0 < M)
    (P:Finset GridPoint) (hP:P.Nonempty) (R:Finset (GridPoint × TubeLabel))
    (hBox:∀p∈P,R532.rwCell (delta n) p⊆Set.Ico (0:ℝ) 1 ×ˢ Set.Ico 0 1)
    (hInc:∀x∈R,x.1∈P ∧ R532.rwIncident (delta n) x.1 x.2)
    (hSlope:∀u∈R.image Prod.snd,-1 ≤ delta n*u.1 ∧ delta n*((u.1:ℝ)+1) ≤ 1)
    (hDeg:∀p∈P,(R532.rwTubeRow R p).card=M)
    (hPG:R532.rwBallDensity P (delta n) t A)
    (hTG:∀p∈P,R532.rwBallDensity (R532.rwTubeRow R p) (delta n) s A):
    ∃D:NiceConfig n s (7*A) 4 M,D.P=P.image rwMultiSwap ∧ D.U=R.image Prod.snd ∧ 
      pointNC (delta n) t (9*A) D.P:=by
  let rows:=fun p=>R532.rwTubeRow R (rwMultiSwap p)
  have hRep:∀p∈P.image rwMultiSwap,rwMultiSwap p∈P:=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    rwa [rwMultiSwap_invol]
  have hr:∀p∈P.image rwMultiSwap,∀T∈rows p,incidence (delta n) 4 p T ∧ |gridX (delta n) T| ≤ 1:=by
    intro p hp T hT
    have hRT:(rwMultiSwap p,T)∈R:=(R532.rwTubeRow_mem_iff R _ _).1 hT
    have H:=rwLiteral_incidence_corner (delta_pos n) (hBox _ (hRep p hp))
      (hSlope T (Finset.mem_image.mpr ⟨_,hRT,rfl⟩)) (hInc _ hRT).2
    rwa [rwMultiSwap_invol] at H
  let D:NiceConfig n s (7*A) 4 M:=
    {
      P:=P.image rwMultiSwap
      U:=R.image Prod.snd
      rows:=rows
      P_pos:=hP.image _
      P_box:=fun p hp=>by
        have H:=rwMulti_swap_box (rwLiteral_cell_box (hBox _ (hRep p hp)))
        rwa [rwMultiSwap_invol] at H
      row_sub:=fun p hp T hT=>Finset.mem_image.mpr ⟨_,(R532.rwTubeRow_mem_iff R _ _).1 hT,rfl⟩
      row_card:=fun p hp=>hDeg _ (hRep p hp)
      row_nc:=fun p hp=>by
        apply rwLiteral_row_slope (delta_pos n) hs hs1 hA (rwMultiSwap p) (hBox _ (hRep p hp))
        · intro T hT;rw [rwMultiSwap_invol];exact (hr p hp T hT).1
        · exact hTG _ (hRep p hp)
      row_inc:=hr }
  exact ⟨D,rfl,rfl,rwLiteral_pointNC (delta_pos n) ht ht2 hA P hPG⟩

end
end R532.OS29
