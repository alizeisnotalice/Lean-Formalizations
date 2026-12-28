module
public import R552.ActualComparisonChannelLimit
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem actualComparisonChannel_im_at_zero {n : ℕ} (hn : 0<n) (p : StrictExponent) {j : ℕ} (hj : 1≤j) (hj' : j≤n) :
    Tendsto (fun η=>(actualComparisonChannel n hn p j η).im) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_iff_seq_tendsto]
  intro y hy
  obtain ⟨hyL,hyP⟩ := tendsto_nhdsWithin_iff.mp hy
  let Y (i : ℕ) := if 0<y i then y i else 1
  have hY (i : ℕ) : 0<Y i := by unfold Y; split <;> linarith
  have hYY : Y=ᶠ[atTop] y := by filter_upwards [hyP] with i hi; exact if_pos hi
  have hYL : Tendsto Y atTop (𝓝[>] 0) := hy.congr' hYY.symm
  let u (i : ℕ) := actualComparisonChannel n hn p j (Y i)
  have hu (i : ℕ) := actualComparisonChannel_upper hn p hj hj' (hY i)
  have hr (i : ℕ) := actualComparisonChannel_realRange hn p hj hj' (hY i)
  have hEq (i : ℕ) : actualToothMap n p (u i)=actualUniformChannel p j (Y i) :=
    (actualToothInverse_right hn p (actualComparisonChannel_domain p hj hj' (hY i))).2
  have hT := (actualUniformChannel_at_zero (p:=p) j).comp hYL
  have hT' : Tendsto (fun i=>(actualToothMap n p (u i)).im) atTop atBot := hT.congr' (Eventually.of_forall fun i=>congrArg Complex.im (hEq i).symm)
  obtain ⟨B,C,hBC⟩ := actual_toothHeight_upper_control (n:=n) p
  let D := max B ((|C|+1)/toothSlope n p)
  have hbound : ∀ᶠ i in atTop,(u i).im≤D := by
    filter_upwards [hT'.eventually_lt_atBot 0] with i hi
    by_contra! h
    have HB : B<(u i).im := (le_max_left _ _).trans_lt h
    have HD : (|C|+1)/toothSlope n p<(u i).im := (le_max_right _ _).trans_lt h
    have H := (abs_le.mp (hBC _ HB).2).1
    have HH := (div_lt_iff₀ (toothSlope_pos n p)).mp HD
    linarith [le_abs_self C]
  have hUbound : ∀ᶠ i in atTop,u i∈Metric.closedBall 0 (2*Real.pi+D) := by
    filter_upwards [hbound] with i hi
    apply mem_closedBall_zero_iff.mpr
    have h := hr i
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by rw [abs_of_pos h.1,abs_of_pos (show 0<(u i).im from hu i)]; linarith [h.2])
  have hUL : Tendsto (fun i=>(u i).im) atTop (𝓝 0) := by
    by_contra! hbad
    obtain ⟨V,hV,hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hbad
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hV
    have hfar : ∃ᶠ i in atTop,ε≤(u i).im := hfreq.mono (fun i hi=> by
      by_contra! h
      exact hi (hsub (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (show 0<(u i).im from hu i)]; exact h)))
    have hC : IsCompact (Metric.closedBall (0:ℂ) (2*Real.pi+D)∩{z : ℂ | ε≤z.im}) :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    obtain ⟨s,hs,φ,hφ,hlim⟩ := hC.tendsto_subseq' (hfar.and_eventually hUbound |>.mono (fun i hi=>⟨hi.2,hi.1⟩))
    have hTφ := hT'.comp hφ.tendsto_atTop
    have hspos : s∈upperHalfPlane := lt_of_lt_of_le hε hs.2
    have hh := (actualToothMap_derivative hn p hspos).continuousAt.tendsto.comp hlim
    exact (not_tendsto_nhds_of_tendsto_atBot hTφ _) (Complex.continuous_im.continuousAt.tendsto.comp hh)
  apply hUL.congr'
  filter_upwards [hYY] with i hi
  simp [u,hi]

theorem actualComparisonChannel_root_at_zero {n : ℕ} (hn : 0<n) (p : StrictExponent)
    (j : Fin (n+2)) (hj : 1≤j.val) (hj' : j.val≤n) :
    Tendsto (actualComparisonChannel n hn p j.val) (𝓝[>] 0) (𝓝 (toothNode n p j:ℂ)) := by
  let u := actualComparisonChannel n hn p j.val
  let t := toothNode n p j
  let L : Fin (n+1) := ⟨j.val-1,by omega⟩
  let R : Fin (n+1) := ⟨j.val,by omega⟩
  have hL : L.succ=j := Fin.ext (by dsimp [L]; omega)
  have hR : R.castSucc=j := Fin.ext rfl
  have ha : toothNode n p L.castSucc<t := by unfold t; rw [←hL]; exact (toothNode n p).strictMono Fin.castSucc_lt_succ
  have hb : t<toothNode n p R.succ := by unfold t; rw [←hR]; exact (toothNode n p).strictMono Fin.castSucc_lt_succ
  have hη := actualComparisonChannel_im_at_zero hn p hj hj'
  have hRe : Tendsto (fun η=>(u η).re) (𝓝[>] 0) (𝓝 t) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let a := t-min (ε/2) ((t-toothNode n p L.castSucc)/2)
    let b := t+min (ε/2) ((toothNode n p R.succ-t)/2)
    have hat : a<t := sub_lt_self _ (lt_min (by positivity) (by linarith))
    have hbt : t<b := lt_add_of_pos_right _ (lt_min (by positivity) (by linarith))
    have ha' : a∈Ioo (toothNode n p L.castSucc) (toothNode n p L.succ) := by
      rw [hL]
      exact ⟨by unfold a; linarith [min_le_right (ε/2) ((t-toothNode n p L.castSucc)/2)],hat⟩
    have hb' : b∈Ioo (toothNode n p R.castSucc) (toothNode n p R.succ) := by
      rw [hR]
      exact ⟨hbt,by unfold b; linarith [min_le_right (ε/2) ((toothNode n p R.succ-t)/2)]⟩
    have hag := actual_toothGap_between_nodes p L ha'
    have hbg := actual_toothGap_between_nodes p R hb'
    have hA : (toothBoundaryMap n p a).re<actualChannelX p j.val := by
      rw [actualToothBoundaryMap_re p hag,actual_rootsBefore_gap_rank p L ha']
      have H := (abs_lt.mp (actual_toothBoundaryAngle_range p hag)).2
      have H' : (L.val:ℝ)=(j.val:ℝ)-1 := by dsimp [L]; rw [Nat.cast_sub hj,Nat.cast_one]
      unfold toothCenter actualChannelX uniformOffset uniformPeriod
      rw [H']
      nlinarith [mul_pos Real.pi_pos (sub_pos.mpr p.2)]
    have hB : actualChannelX p j.val<(toothBoundaryMap n p b).re := by
      rw [actualToothBoundaryMap_re p hbg,actual_rootsBefore_gap_rank p R hb']
      have H := (abs_lt.mp (actual_toothBoundaryAngle_range p hbg)).1
      unfold toothCenter actualChannelX uniformOffset uniformPeriod R
      nlinarith [mul_pos Real.pi_pos (sub_pos.mpr p.2)]
    -- eventual comparison on actual horizontal slices approaching lower edge
    have hUp (s : ℝ) : Tendsto (fun η=> (s:ℂ)+((u η).im:ℝ)*Complex.I) (𝓝[>] 0) (𝓝[upperHalfPlane] (s:ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_,?_⟩
      · have H := (Complex.continuous_ofReal.tendsto 0).comp hη
        have H' := (H.mul_const Complex.I).const_add (s:ℂ)
        simpa using H'
      · filter_upwards [self_mem_nhdsWithin] with η hη
        change 0<((s:ℂ)+((u η).im:ℝ)*Complex.I).im
        have H : 0<(u η).im := actualComparisonChannel_upper hn p hj hj' hη
        simpa [Complex.add_im,Complex.mul_im] using H
    have haE := ((Complex.continuous_re.continuousAt.tendsto.comp (actualToothMap_boundary_limit p hag)).comp (hUp a)).eventually_lt_const hA
    have hbE := ((Complex.continuous_re.continuousAt.tendsto.comp (actualToothMap_boundary_limit p hbg)).comp (hUp b)).eventually_const_lt hB
    obtain ⟨δ,hδ,hnear⟩ := Metric.mem_nhdsWithin_iff.mp (haE.and hbE)
    refine ⟨δ,hδ,?_⟩
    intro η hη hηnear
    have H := hnear ⟨hηnear,hη⟩
    have hx := actualUniformChannel_re p j.val hη
    have hD := actualComparisonChannel_domain p hj hj' hη
    have he : (actualToothMap n p (u η)).re=actualChannelX p j.val := by unfold u actualComparisonChannel; rw [(actualToothInverse_right hn p hD).2,hx]
    have hU := actualComparisonChannel_upper hn p hj hj' hη
    let f (x : ℝ) := (actualToothMap n p ((x:ℂ)+((u η).im:ℝ)*Complex.I)).re
    have hm := actual_toothMap_horizontal_strictMono hn p (show 0<(u η).im from hU)
    have hF : f (u η).re=actualChannelX p j.val := by
      unfold f
      rw [show (((u η).re:ℂ)+((u η).im:ℝ)*Complex.I)=u η by apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im],he]
    have hLeft : a<(u η).re := hm.lt_iff_lt.mp (show f a<f (u η).re from hF.symm ▸ H.1)
    have hRight : (u η).re<b := hm.lt_iff_lt.mp (show f (u η).re<f b from hF.symm ▸ H.2)
    rw [Real.dist_eq,abs_lt]
    unfold a at hLeft
    unfold b at hRight
    constructor <;> linarith [min_le_left (ε/2) ((t-toothNode n p L.castSucc)/2),min_le_left (ε/2) ((toothNode n p R.succ-t)/2)]
  have H1 := (Complex.continuous_ofReal.tendsto t).comp hRe
  have H2 := ((Complex.continuous_ofReal.tendsto 0).comp hη).mul_const Complex.I
  have H := H1.add H2
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at H
  apply H.congr'
  filter_upwards with η
  apply Complex.ext <;> simp [u,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]

end R552
