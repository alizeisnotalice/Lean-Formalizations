module
public import R532.ShortInteriorHighFactor

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 4000000

theorem shortInteriorLog_monotone_nonneg:
    MonotoneOn shortInteriorLog (Ici 0):=by
  intro x hx y hy hxy
  change Real.log (Real.exp 1+actualJapanese x)≤Real.log (Real.exp 1+actualJapanese y)
  apply Real.log_le_log (by positivity [actualJapanese_ge_one x])
  unfold actualJapanese
  gcongr

theorem shortInteriorHighSlope_control {δ γ:ℝ}(h:0<δ∨δ=0∧0≤γ):
    ∃C>0,∀ᶠ A:ℝ in atTop,1≤A ∧ ∀u≥1,
      shortInteriorHighSlope δ γ A u≤0 ∧
      |shortInteriorHighSlope δ γ A u|≤C ∧
      u*|deriv (shortInteriorHighSlope δ γ A) u|≤C*|shortInteriorHighSlope δ γ A u| ∧
      (0<δ→shortInteriorHighSlope δ γ A u≤ -δ/2):=by
  rcases h with hδ|⟨rfl,hγ⟩
  · let C:=δ+|γ|+10*|γ|/δ+1
    have hC:0<C:=by unfold C;positivity
    refine ⟨C,hC,?_⟩
    have hLog:∀ᶠ A:ℝ in atTop,2*|γ|/δ≤shortInteriorLog A:=(actualLogLevel_atTop 1).eventually_ge_atTop _
    filter_upwards [eventually_ge_atTop (1:ℝ),hLog] with A hA hLog
    refine ⟨hA,?_⟩
    intro u hu
    have hA0:0<A:=by linarith
    have hu0:0<u:=by linarith
    have hl:=shortInteriorLogSlope_bounds (mul_pos hA0 hu0)
    have hL:=shortInteriorLog_monotone_nonneg (show A∈Ici 0 by exact hA0.le) (show A*u∈Ici 0 by change 0≤A*u;positivity)
      (le_mul_of_one_le_right hA0.le hu)
    have hP:|γ| *shortInteriorLogSlope (A*u)≤δ/2:=by
      refine (mul_le_mul_of_nonneg_left hl.2 (abs_nonneg _)).trans ?_
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (shortInteriorLog_pos _)).2
      have H:2*|γ|≤δ*shortInteriorLog A:=(div_le_iff₀ hδ).1 hLog |>.trans_eq (by ring)
      nlinarith [mul_le_mul_of_nonneg_left hL hδ.le]
    have hS:shortInteriorHighSlope δ γ A u≤ -δ/2:=by
      unfold shortInteriorHighSlope
      have H: -γ*shortInteriorLogSlope (A*u)≤|γ| *shortInteriorLogSlope (A*u):=
        mul_le_mul_of_nonneg_right (neg_le_abs _) hl.1.le
      linarith
    have hB:=shortInteriorHighSlope_bound hA0 hu0 δ γ
    have hC1:|δ|+|γ|≤C:=by unfold C;rw [abs_of_pos hδ];linarith [show 0≤10*|γ|/δ by positivity]
    refine ⟨by linarith, hB.1.trans hC1, hB.2.trans ?_,fun _=>hS⟩
    have hP1:=shortInteriorLogSlope_le_one (mul_pos hA0 hu0)
    have hSabs:δ/2≤|shortInteriorHighSlope δ γ A u|:=by rw [abs_of_nonpos (by linarith)];linarith
    calc
      _≤5*|γ|:=mul_le_of_le_one_right (by positivity) hP1
      _=(10*|γ|/δ)*(δ/2):=by field_simp <;> ring
      _≤C*|shortInteriorHighSlope δ γ A u|:=mul_le_mul (by unfold C;linarith [abs_nonneg γ]) hSabs (by positivity) hC.le
  · refine ⟨γ+6,by linarith,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with A hA
    refine ⟨hA,?_⟩
    intro u hu
    have hA0:0<A:=by linarith
    have hu0:0<u:=by linarith
    have hP:=shortInteriorLogSlope_bounds (mul_pos hA0 hu0)
    have hS:shortInteriorHighSlope 0 γ A u≤0:=by unfold shortInteriorHighSlope;linarith [mul_nonneg hγ hP.1.le]
    have hB:=shortInteriorHighSlope_bound hA0 hu0 0 γ
    refine ⟨hS,hB.1.trans (by simp [abs_of_nonneg hγ]),hB.2.trans ?_,by simp⟩
    rw [abs_of_nonpos hS,abs_of_nonneg hγ,shortInteriorHighSlope,neg_zero,zero_sub,neg_neg]
    calc
      _=5*(γ*shortInteriorLogSlope (A*u)):=by ring
      _≤(γ+6)*(γ*shortInteriorLogSlope (A*u)):=mul_le_mul_of_nonneg_right (by linarith) (by positivity [hP.1])

end
end R532
