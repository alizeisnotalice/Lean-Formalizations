module
public import R532.Gliding.ShortTimeScaledAmplitude

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section

def shortTimeCutoff (high:Bool)(y:ℝ):ℝ:=if high then 1-actualFarBump y else actualFarBump y

theorem shortTimeCutoff_smooth (high:Bool):ContDiff ℝ ∞ (shortTimeCutoff high):=by
  cases high
  · exact actualFarBump.contDiff
  · exact contDiff_const.sub actualFarBump.contDiff

theorem shortTimeCutoff_bounds:
    ∃M>0,∀high:Bool,∀y>0,
      |shortTimeCutoff high y| ≤M ∧ |deriv (shortTimeCutoff high) y| ≤M/y ∧
      |deriv (deriv (shortTimeCutoff high)) y| ≤M/y^2:=by
  obtain ⟨C,hC,hT⟩:=actualTruncation_derivative_bounds actualFarBump actualFarBump.contDiff (S:=3) (by norm_num)
    (fun y hy=>actualFarBump.zero_of_le_dist (by change (3:ℝ)≤dist y 0;simpa [Real.dist_eq] using hy.le))
  have HE:actualTruncation actualFarBump 1=actualFarBump:=by funext y;simp [actualTruncation]
  have hBase:∀y>0, |actualFarBump y| ≤C ∧ |deriv actualFarBump y| ≤C/y ∧ |deriv (deriv actualFarBump) y| ≤C/y^2:=by
    intro y hy
    have H:=hT 1 le_rfl y
    rw [HE] at H
    by_cases h:1≤y
    · exact ⟨H.1,(H.2.2.2 h).1,(H.2.2.2 h).2⟩
    · have h':y≤1:=(lt_of_not_ge h).le
      exact ⟨H.1,H.2.1.trans (le_div_self hC.le hy h'),
        H.2.2.1.trans (le_div_self hC.le (sq_pos_of_pos hy) (by nlinarith [mul_le_mul_of_nonneg_right h' hy.le]))⟩
  refine ⟨C+1,by positivity,?_⟩
  intro high y hy
  have H:=hBase y hy
  cases high
  · exact ⟨H.1.trans (by linarith),H.2.1.trans (div_le_div_of_nonneg_right (by linarith) hy.le),
      H.2.2.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))⟩
  · have hD:deriv (shortTimeCutoff true)=fun y=> -deriv actualFarBump y:=by
      funext x
      have H:= (hasDerivAt_const x (1:ℝ)).sub ((actualFarBump.contDiff : ContDiff ℝ ∞ (actualFarBump:ℝ→ℝ)).differentiable (by simp) x).hasDerivAt
      exact H.deriv.trans (zero_sub _)
    have hDD:deriv (deriv (shortTimeCutoff true)) y= -deriv (deriv actualFarBump) y:=by
      rw [hD]
      have H : ContDiff ℝ ∞ (deriv (actualFarBump:ℝ→ℝ)):=(contDiff_infty_iff_deriv.mp actualFarBump.contDiff).2
      exact ((H.differentiable (by simp) y).hasDerivAt.neg).deriv
    have hFirst:|shortTimeCutoff true y| ≤C+1:=by
      change |1-actualFarBump y| ≤C+1
      exact (abs_sub _ _).trans (by rw [abs_one];linarith [H.1])
    refine ⟨hFirst,?_,?_⟩
    · rw [hD,abs_neg]
      exact H.2.1.trans (div_le_div_of_nonneg_right (by linarith) hy.le)
    · rw [hDD,abs_neg]
      exact H.2.2.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))

def shortScaledCutoffAmplitude (high:Bool)(s γ N y:ℝ):ℝ:=shortTimeCutoff high y*actualBesselWeight s γ 0 0 N y

theorem shortScaledCutoffAmplitude_smooth (high:Bool)(s γ N:ℝ):
    ContDiff ℝ ∞ (shortScaledCutoffAmplitude high s γ N):=(shortTimeCutoff_smooth high).mul (actualBesselWeight_smooth s γ 0 0 N)

theorem shortScaledCutoffAmplitude_deriv_bounds (s γ:ℝ):
    ∃C>0,∀high:Bool,∀N≥1,∀y>0,
      let w:=shortScaledCutoffAmplitude high s γ N
      let W:=actualBesselWeight s γ 0 0 N y
      |w y| ≤C*W ∧ |deriv w y| ≤C*W/y ∧ |deriv (deriv w) y| ≤C*W/y^2:=by
  obtain ⟨M,hM,hB⟩:=shortTimeCutoff_bounds
  obtain ⟨D,hD,hDD⟩:=shortScaledAmplitude_second s γ
  let U:=|s|+|γ|
  let C:=M*(1+2*U+D)
  have hU:0≤U:=by unfold U;positivity
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro high N hN y hy
  dsimp only
  let f:=shortTimeCutoff high
  let g:=actualBesselWeight s γ 0 0 N
  let W:=g y
  have hW:0<W:=actualBesselWeight_pos s γ 0 0 N y
  have hf:=shortTimeCutoff_smooth high
  have hg:=actualBesselWeight_smooth s γ 0 0 N
  have HB:=hB high y hy
  have HD:=actualBesselWeight_deriv_bound s γ 0 0 (N:=N) (y:=y) (zero_lt_one.trans_le hN) hy
  have HD':|deriv g y| ≤W*U/y:=by simpa only [g,W,U,abs_zero,add_zero] using HD
  have HDD:=hDD N hN y hy
  change |f y*g y| ≤C*W ∧ |deriv (f*g) y| ≤C*W/y ∧ |deriv (deriv (f*g)) y| ≤C*W/y^2
  have hC₁:M≤C:=by unfold C;nlinarith only [mul_nonneg hM.le hU,mul_nonneg hM.le hD.le]
  constructor
  · rw [abs_mul,abs_of_pos hW]
    exact (mul_le_mul_of_nonneg_right HB.1 hW.le).trans (mul_le_mul_of_nonneg_right hC₁ hW.le)
  constructor
  · rw [actualSmoothMul_deriv f g hf hg]
    change |deriv f y*g y+f y*deriv g y| ≤_
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hW]
    calc
      _≤(M/y)*W+M*(W*U/y):=add_le_add (mul_le_mul_of_nonneg_right HB.2.1 hW.le)
        (mul_le_mul HB.1 HD' (abs_nonneg _) hM.le)
      _=M*(1+U)*W/y:=by ring
      _≤_:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by unfold C;nlinarith only [mul_nonneg hM.le hU,mul_nonneg hM.le hD.le]) hW.le) hy.le
  · rw [actualSmoothMul_second f g hf hg]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos hW,abs_of_nonneg (show 0≤(2:ℝ) by norm_num)]
    calc
      _≤(M/y^2)*W+2*(M/y)*(W*U/y)+M*(D*W/y^2):=by
        refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right HB.2.2 hW.le) ?_) ?_
        · exact mul_le_mul (mul_le_mul_of_nonneg_left HB.2.1 (by norm_num)) HD' (abs_nonneg _) (by positivity)
        · exact mul_le_mul HB.1 HDD (abs_nonneg _) hM.le
      _=_:=by unfold C;ring

end
end R532
