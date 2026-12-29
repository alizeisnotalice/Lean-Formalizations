module
public import R532.CFJLZ36.AdjointRows

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 3000000

theorem truncatedMax_le_HL_mono {g G:ℝ→ℝ}(hG:Measurable G)(hGn:∀x,0≤G x)
    {B:ℝ}(hB:0≤B)(hb:∀x,G x≤B)(h:∀x,g x≤G x){r:ℝ}(hr:0<r)(x:ℝ):
    truncatedMax g r x ≤ shortInteriorCenteredMax G x:=by
  have hh:truncatedMaxE g r x≤truncatedMaxE G r x:=by
    unfold truncatedMaxE
    apply iSup_le
    intro a
    by_cases ha:r≤(a:ℝ)
    · rw [if_pos ha]
      refine le_iSup_of_le a ?_
      rw [if_pos ha]
      unfold radiusAverage ballMass
      exact ENNReal.div_le_div (lintegral_mono (fun y=>ENNReal.ofReal_le_ofReal (h y))) le_rfl
    · rw [if_neg ha];exact zero_le
  have hMax:=truncatedMaxE_le_HL hG hGn hB hb hr x
  have h':0 ≤ shortInteriorCenteredMax G x:=ENNReal.toReal_nonneg
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hh.trans hMax)).trans_eq (ENNReal.toReal_ofReal h')

theorem low_adjoint_rows {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s):
    ∃A>0,∀N≥1,∀T:ℝ→ℝ,Measurable T→∀g:ℝ→ℂ,Measurable g→Integrable g→
      ∀B≥0,(∀x,‖g x‖≤B)→(∀y,g y≠0→N^α*|T y|≤1)→∀x:ℝ,
      ‖annulusAdj α s s N T g x‖≤A*N^(-s)*truncatedMax (fun y=>‖g y‖) (1/N) x:=by
  obtain ⟨C,hC,K,hK,H⟩:=annulusKernel_bounds hα hα1 hs
  let A:=4*K*C+16*C/K
  have hA:0<A:=by dsimp [A];positivity
  refine ⟨A,hA,?_⟩
  intro N hN T hT g hg hI B hB hb hTime x
  let b:=truncatedMax (fun y=>‖g y‖) (1/N) x
  let F:=ball x (K*1/N)
  have hF:MeasurableSet F:=measurableSet_ball
  have hNear:=annulusAdj_near_from_kernel hα hα1 hs (σ:=s) hC hK hN (R:=1) le_rfl hC.le hT hg hI hB hb
    (fun y hy z=>(H N hN 1 le_rfl (-T y) z).1) x
  have hFar:=annulusAdj_far_from_kernel hα hα1 hs (σ:=s) hC hK hN (R:=1) le_rfl hT hg hI hB hb hTime
    (fun t z ht hz=>(H N hN 1 le_rfl t z).2.2 ht hz) hF.compl x
    (fun y hy=>le_of_not_gt (show ¬dist y x<K*1/N from hy))
  have HNorm:=norm_add_le (annulusAdj α s s N T (F.indicator g) x) (annulusAdj α s s N T (Fᶜ.indicator g) x)
  rw [←annulusAdj_split hα hα1 hs s hN hT hg hI hF] at HNorm
  refine (HNorm.trans (add_le_add hNear hFar)).trans_eq ?_
  change 4*K*C*N^(-s)*1*b+(16*C/K)*N^(-s)/1*b=A*N^(-s)*b
  dsimp[A];ring

end
end R532.CFJLZ36
