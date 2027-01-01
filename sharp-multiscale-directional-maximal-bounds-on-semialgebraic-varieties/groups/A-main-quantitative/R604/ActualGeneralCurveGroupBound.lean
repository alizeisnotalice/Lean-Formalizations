module
public import R604.ActualJointCurveCover
public import R604.ActualGroupScaleL2
public import R604.ActualConflictCurveGroup
public import R604.ActualCurveCoverPolynomial

@[expose] public section
namespace R604
open Set MeasureTheory
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem groupMaximal_cover_square {n s:ℕ}{α:Type*}(E:Finset α)(F:Finset (Finset α))
    (hF:F.biUnion id=E)(v:α→Fin s→Ambient n)(f:Ambient n→ℂ)(x:Ambient n):
    (groupMaximal E v f x)^2≤∑J∈F,(groupMaximal J v f x)^2:=by
  unfold groupMaximal
  simp_rw [ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)]
  apply iSup_le;intro z
  apply iSup_le;intro hz
  rw [←hF] at hz
  obtain ⟨J,hJ,hzJ⟩:=Finset.mem_biUnion.mp hz
  apply iSup_le;intro r
  apply iSup_le;intro hr
  let W:=fun K=>(groupMaximal K v f x)^2
  apply LE.le.trans (b:=W J)
  · unfold W groupMaximal
    simp_rw [ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)]
    exact le_iSup_of_le z (le_iSup_of_le hzJ (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))
  · simpa [W,groupMaximal,ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)] using
      Finset.single_le_sum (f:=W) (fun _ _=>zero_le) hJ


/-- Actual curve piece L² bound, with exact arbitrary real scaling
including zero vectors. All operators retain every original radius. -/
theorem actual_joint_curve_piece_bound (n s:ℕ):
    ∃C:ℝ≥0∞,C≠⊤∧∀{α:Type*}(E:Finset α)(t:α→ℝ)(v:ℝ→Fin s→Ambient (n+1))
      (H:JointCurvePiece E t v)(f:AmbientL2 (n+1)),
      (∫⁻x,(groupMaximal E (fun z=>v (t z)) f x)^2∂volume)≤
        C*(ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨C,hC,HC⟩:=preparedCurveLabels_bound n s
  let L:=ENNReal.ofReal (Real.log 2)^2
  have hL:L≠0:=by
    unfold L
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))).ne'
  have hL':L≠⊤:=by unfold L;finiteness
  let B:ℝ≥0∞:=24^s/L+C
  refine ⟨B,by unfold B;have :=ENNReal.inv_ne_top.mpr hL;finiteness,?_⟩
  intro α E t v H f
  rcases H with ⟨w,hW⟩|⟨a,c,hac,Q,scale,hT,hScale⟩
  · have hEq:=groupMaximal_image_labels E (fun _=>()) (fun z=>v (t z)) (fun _=>w) hW f
    simp_rw [hEq]
    have hCard:(E.image (fun _=>())).card≤1:=by
      simpa using Finset.card_le_univ (E.image (fun _=>()))
    have hI:=groupMaximalL2_integral_square (E.image (fun _=>())) (fun _=>w) f
    apply hI.trans
    have hLog:Real.log 2≤Real.log (2+(E.card:ℝ)):=Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) E.card])
    have hBL:(24:ℝ≥0∞)^s≤B*(ENNReal.ofReal (Real.log (2+E.card)))^2:=by
      have H:24^s/L≤B:=le_add_right (le_refl _)
      have H':=mul_le_mul' H (show L≤(ENNReal.ofReal (Real.log (2+E.card)))^2 from
        pow_le_pow_left' (ENNReal.ofReal_le_ofReal hLog) 2)
      rwa [div_eq_mul_inv,mul_assoc,ENNReal.inv_mul_cancel hL hL',mul_one] at H'
    exact mul_le_mul' ((mul_le_mul' (show ((E.image (fun _=>())).card:ℝ≥0∞)≤(1:ℝ≥0∞) from by exact_mod_cast hCard) (le_refl ((24:ℝ≥0∞)^s))).trans (by simpa using hBL)) le_rfl
  · let w:α→Fin s→Ambient (n+1):=fun z=>curveDirections Q (t z)
    have hW:∀z∈E,∀i,v (t z) i=scale (t z) i • w z i:=by
      intro z hz i
      rw [hScale z hz i]
      unfold w curveDirections
      rw [chainExtended_agrees (Q i) hac 0 (Nat.zero_le _) (hT z hz)]
    have hComp:=actual_group_labels_scaled_le E (fun z=>v (t z)) w (fun z=>scale (t z)) hW f
    apply (lintegral_mono_ae (hComp.mono (fun x hx=>pow_le_pow_left' hx 2))).trans
    let D:PreparedCurveLabels (n+1) s α E w:=⟨a,c,hac,Q,t,hT,fun z hz=>rfl⟩
    exact (HC E w D f).trans (mul_le_mul' (mul_le_mul' (le_add_left (le_refl C)) le_rfl) le_rfl)

/-- Unconditional actual one-parameter semialgebraic group logarithmic
bound.  All original labels (including repeats and zero components)
are covered, and the fixed-degree quantitative factor is explicit. -/
theorem actual_one_parameter_group_log_bound (n s:ℕ):
    ∃C:ℝ≥0∞,C≠⊤∧∀{D:ℕ}{S:Set (Ambient 1)}{V:Ambient 1→Fin s→Ambient (n+1)}
      (H:GroupCarrier D 1 S V){α:Type*}(E:Finset α)(y:α→Ambient 1)(hy:∀z∈E,y z∈S)(f:AmbientL2 (n+1)),
      (∫⁻x,(groupMaximal E (fun z=>V (y z)) f x)^2∂volume)≤
        C*(((curveGroupCoverBudgetPoly (n+1) s).eval D:ℕ):ℝ≥0∞)*
          (ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨C,hC,HC⟩:=actual_joint_curve_piece_bound n s
  refine ⟨C,hC,?_⟩
  intro D S V H α E y hy f
  obtain ⟨A,hAS,hAD,hA⟩:=actual_one_parameter_group_coordinates H
  let t:=fun z=>(y z) 0
  have hY:∀z,scalarPoint (t z)=y z:=by
    intro z;ext i;fin_cases i;rfl
  let v:=fun u=>V (scalarPoint u)
  obtain ⟨F,hF,hCov,hPieces⟩:=actual_joint_curve_cover (Nat.succ_pos n) E t v
    (fun z hz=>by change scalarPoint (t z)∈S;rw [hY];exact hy z hz) A hAS hAD hA
  have hEq:(fun z=>V (y z))=(fun z=>v (t z)):=by funext z;dsimp [v];rw [hY]
  rw [hEq]
  apply (lintegral_mono (groupMaximal_cover_square E F hCov (fun z=>v (t z)) f)).trans
  rw [lintegral_finsetSum' _ (fun J _=>(groupMaximalL2_aemeasurable J (fun z=>v (t z)) f).pow_const 2)]
  have hSub:∀J∈F,J⊆E:=by
    intro J hJ z hz
    rw [←hCov]
    exact Finset.mem_biUnion.mpr ⟨J,hJ,hz⟩
  have hLog:∀J∈F,Real.log (2+(J.card:ℝ))≤Real.log (2+(E.card:ℝ)):=by
    intro J hJ
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_left (Finset.card_le_card (hSub J hJ)) 2)
  calc
    _≤∑J∈F,C*(ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖f‖^2:=
      Finset.sum_le_sum fun J hJ=>(HC J t v (hPieces J hJ) f).trans
        (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hLog J hJ)) 2)) le_rfl)
    _=C*(F.card:ℝ≥0∞)*(ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖f‖^2:=by
      rw [Finset.sum_const,nsmul_eq_mul];ac_rfl
    _≤_:=by
      rw [curveGroupCoverBudgetPoly_eval]
      exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (by exact_mod_cast hF)) le_rfl) le_rfl

end
end R604
