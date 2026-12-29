module
public import R532.CubicStoppingEnergy

@[expose] public section
namespace R532
open MeasureTheory Set Finset FourierTransform
open scoped SchwartzMap FourierTransform ENNReal Classical BigOperators
noncomputable section
set_option maxHeartbeats 6000000

theorem cubic_schwartz_L2_sq (f:CubicSchwartz):
    ‖f.toLp 2‖^2=(∫x:ℝ,‖f x‖^2):=by
  rw [SchwartzMap.norm_toLp' (by norm_num) (by simp)]
  norm_num
  rw [←Real.sqrt_eq_rpow,Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))]

theorem cubic_schwartz_Linf_le (f:CubicSchwartz){M:ℝ}(hM:0 ≤ M)(hf:∀x,‖f x‖ ≤ M):
    ‖f.toLp ⊤‖ ≤ M:=by
  apply Lp.norm_le_of_ae_bound_top hM
  filter_upwards [f.coeFn_toLp (by simp: (⊤:ℝ≥0∞)≠0) volume] with x hx
  rw [hx];exact hf x

def CubicStopSchedule.energyBudget (S:CubicStopSchedule)(n:ℕ):ℝ:=
  64*(S.B+1)*(∑j∈Finset.range n,(S.amp j)^2)

theorem CubicStopSchedule.energyBudget_nonneg (S:CubicStopSchedule)(n:ℕ):0 ≤ S.energyBudget n:=by
  unfold CubicStopSchedule.energyBudget
  exact mul_nonneg (by linarith [S.B_pos]) (Finset.sum_nonneg (fun j hj=>sq_nonneg _))

/-- Finite terminal construction, all genuine physical norm and measure
conclusions; the only analytic callback is the individual explicit packet layer.
The stopping threshold is chosen using the terminal energy budget before
constructing ANY layers. -/
theorem cubic_stop_terminal:
    ∃C:ℝ,0 < C ∧ ∀ S W U, CubicStageProducer S W U →
      ∀ n:ℕ,∀ M η:ℝ,0 ≤ M→0 < η→(∀j,S.amp j ≤ M) →
      (∑j∈Finset.range n,S.loss j) ≤ η/2 →
      ∃p:CubicStopState,
        (∀x,(p.raw x).im=0) ∧
        MeasurableSet (cubicParentUnion p.P) ∧
        (∀q∈p.P,S.a < (q.time:ℝ)∧(q.time:ℝ) < 2*S.a) ∧
        (∀q∈p.P,∀x∈q.interval,S.mass n/2 ≤ (U p.raw q.time x).re) ∧
        cubicParentUnion p.P⊆Icc (-S.B) S.B ∧
        volume (Icc (-S.B) S.B \ cubicParentUnion p.P) ≤ ENNReal.ofReal η ∧
        ‖(W p.raw).toLp 2‖ ≤ Real.sqrt (S.energyBudget n) ∧
        ‖(W p.raw).toLp ⊤‖ ≤ C*Real.sqrt (8*(S.energyBudget n+1)/η)+1+M+S.tailSum n:=by
  obtain ⟨C,hC,hCbb⟩:=cubic_stop_run_lost_HL
  refine ⟨C,hC,?_⟩
  intro S W U hProducer n M η hM hη hAmp hLoss
  let E:=S.energyBudget n
  let t:=Real.sqrt (8*(E+1)/η)
  let A:=C*t
  have hE:0 ≤ E:=S.energyBudget_nonneg n
  have ht:0 < t:=by dsimp [t];positivity
  have hA:0 ≤ A:=mul_nonneg hC.le ht.le
  obtain ⟨R⟩:=cubic_stop_run_exists S W U hA hM hAmp hProducer
  let p:=R.state n
  have hp:=R.valid n
  have hEnergy:(∫x:ℝ,‖W p.raw x‖^2) ≤ E:=R.energy_bound n
  have hLossENN:(∑j∈Finset.range n,ENNReal.ofReal (S.loss j)) ≤ ENNReal.ofReal (η/2):=by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun j hj=>by
      unfold CubicStopSchedule.loss
      exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) S.B_pos.le) (S.width_pos j).le)
        (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) S.a_pos.le) (S.v_pos j).le) (S.r_pos j).le))]
    exact ENNReal.ofReal_le_ofReal hLoss
  have hLost:=hCbb S W U A M R n t ht le_rfl (cubic_schwartz_square_finite (W p.raw))
  have hBadBound:ENNReal.ofReal (4/t^2)*(∫⁻y:ℝ,ENNReal.ofReal (‖W p.raw y‖^2)) ≤ ENNReal.ofReal (η/2):=by
    rw [←ofReal_integral_eq_lintegral_ofReal (cubic_schwartz_square_integrable (W p.raw)) (ae_of_all _ (fun _=>sq_nonneg _)),
      ←ENNReal.ofReal_mul (by positivity:0 ≤ 4/t^2)]
    apply ENNReal.ofReal_le_ofReal
    have ht2:t^2=8*(E+1)/η:=Real.sq_sqrt (by positivity)
    rw [ht2]
    have H:0 < 8*(E+1)/η:=by positivity
    calc
      _  ≤  (4/(8*(E+1)/η))*E:=mul_le_mul_of_nonneg_left hEnergy (by positivity)
      _  ≤  η/2:=by
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ H).mpr
        suffices (η/2)*(8*(E+1)/η)=4*(E+1) by rw [this];linarith
        field_simp [hη.ne'];ring
  refine ⟨p,hp.2.1,cubicParentUnion_measurable _,cubicParentStateGeometry_times hp.1 (S.time_bound n),
    hp.2.2.1,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨q,hq,hxq⟩:=Set.mem_iUnion₂.mp hx
    obtain ⟨hl,hm,hu,_⟩:=hp.1.1 q hq
    exact ⟨hl.trans hxq.1,hxq.2.trans hu⟩
  · exact hLost.trans ((add_le_add hBadBound hLossENN).trans_eq (by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity)];congr 1;ring))
  · have H:‖(W p.raw).toLp 2‖^2 ≤ E:=by rw [cubic_schwartz_L2_sq];exact hEnergy
    exact (Real.le_sqrt (norm_nonneg _) hE).mpr H
  · have hT:0 ≤ S.tailSum n:=Finset.sum_nonneg (fun j hj=>S.tail_nonneg j)
    exact cubic_schwartz_Linf_le _ (show 0 ≤ A+1+M+S.tailSum n by linarith) hp.2.2.2.2.2

end
end R532
