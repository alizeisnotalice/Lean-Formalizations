module
public import R532.ShortInteriorLowMax

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 4000000

theorem shortInteriorLowBudget_growth {e:ℝ}(he:0<e)(γ:ℝ):∃C>0,∀A≥1,
    shortInteriorLowBudget e γ A≤C*shortInteriorLowPower e γ A:=by
  obtain ⟨C,hC,R,hR,hBound,hPos,_,_⟩:=shortInteriorLowSlope_control e γ
  let f:=shortInteriorLowPower e γ
  have hF:ContinuousOn f (Ici 1):=(shortInteriorLowPower_smooth e γ).continuousOn.mono (fun u hu=>zero_lt_one.trans_le hu)
  have hM:MonotoneOn f (Ici R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact hF.mono (fun u hu=>hR.trans hu)
    · rw [interior_Ici];exact (shortInteriorLowPower_smooth e γ).differentiableOn (by simp) |>.mono (fun u hu=>show 0<u from by linarith [show R<u from hu])
    · intro u hu;rw [interior_Ici] at hu
      have hu0:0<u:=by linarith [show R<u from hu]
      apply nonneg_of_mul_nonneg_right _ hu0
      rw [(shortInteriorLowPower_jets e γ hu0).1]
      exact mul_nonneg (shortInteriorLowPower_pos hu0 _ _).le (hPos he u hu.le)
  obtain ⟨m,hm,hmMin⟩:=isCompact_Icc.exists_isMinOn (show (Icc 1 R).Nonempty from ⟨1,le_rfl,hR⟩) (hF.mono Icc_subset_Ici_self)
  have hm0:0<f m:=shortInteriorLowPower_pos (zero_lt_one.trans_le hm.1) _ _
  let B:=max 1 (f m)⁻¹
  have hB:0<B:=zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro A hA
  have hA0:0<A:=zero_lt_one.trans_le hA
  have hMin:f m≤f A:=by
    rcases le_total A R with h|h
    · exact hmMin ⟨hA,h⟩
    · exact (hmMin (show R∈Icc 1 R from ⟨hR,le_rfl⟩)).trans (hM (show R∈Ici R from le_rfl) h h)
  have h1:1≤B*f A:=by
    apply (le_trans (b:= (f m)⁻¹*f m)) (by rw [inv_mul_cancel₀ hm0.ne'])
    exact mul_le_mul (le_max_right _ _) hMin hm0.le hB.le
  unfold shortInteriorLowBudget
  exact max_le h1 (le_mul_of_one_le_left (shortInteriorLowPower_pos hA0 _ _).le (le_max_left _ _))

theorem shortInteriorLowBudget_decay {e:ℝ}(he:e<0)(γ:ℝ):∃C>0,∀A≥1,
    shortInteriorLowBudget e γ A≤C:=by
  obtain ⟨C,hC,R,hR,hBound,_,hNeg,_⟩:=shortInteriorLowSlope_control e γ
  let f:=shortInteriorLowPower e γ
  have hF:ContinuousOn f (Ici 1):=(shortInteriorLowPower_smooth e γ).continuousOn.mono (fun u hu=>zero_lt_one.trans_le hu)
  have hM:AntitoneOn f (Ici R):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact hF.mono (fun u hu=>hR.trans hu)
    · rw [interior_Ici];exact (shortInteriorLowPower_smooth e γ).differentiableOn (by simp) |>.mono (fun u hu=>show 0<u from by linarith [show R<u from hu])
    · intro u hu;rw [interior_Ici] at hu
      have hu0:0<u:=by linarith [show R<u from hu]
      apply nonpos_of_mul_nonpos_right _ hu0
      rw [(shortInteriorLowPower_jets e γ hu0).1]
      exact mul_nonpos_of_nonneg_of_nonpos (shortInteriorLowPower_pos hu0 _ _).le (hNeg he u hu.le)
  obtain ⟨M,hM'⟩:=isCompact_Icc.bddAbove_image (hF.mono (fun u hu=>hu.1))
  let B:=max 1 M
  have hB:0<B:=zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro A hA
  unfold shortInteriorLowBudget
  apply max_le (le_max_left _ _)
  rcases le_total A R with h|h
  · exact (hM' (mem_image_of_mem _ (show A∈Icc 1 R from ⟨hA,h⟩))).trans (le_max_right _ _)
  · exact (hM (show R∈Ici R from le_rfl) h h).trans ((hM' (mem_image_of_mem _ (show R∈Icc 1 R from ⟨hR,le_rfl⟩))).trans (le_max_right _ _))

theorem shortInteriorLowBudget_critical (γ A:ℝ):shortInteriorLowBudget 0 γ A=max 1 (shortInteriorLog A^(-γ)):=by
  unfold shortInteriorLowBudget shortInteriorLowPower;rw [Real.rpow_zero,one_mul]

theorem shortInteriorRate_identity {A:ℝ}(hA:0<A)(α D s γ:ℝ):
    A^(-α)*shortInteriorLowBudget (α+D-s) γ A=max (A^(-α)) (A^(D-s)*shortInteriorLog A^(-γ)):=by
  unfold shortInteriorLowBudget shortInteriorLowPower
  rw [mul_max_of_nonneg _ _ (by positivity:A^(-α)≥0),mul_one,←mul_assoc,←Real.rpow_add hA,show -α+(α+D-s)=D-s by ring]

end
end R532
