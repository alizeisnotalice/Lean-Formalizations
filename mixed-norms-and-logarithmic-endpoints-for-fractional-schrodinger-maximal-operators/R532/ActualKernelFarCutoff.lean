module
public import R532.ActualKernelAmplitudeSecond

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualFarBump:ContDiffBump (0:ℝ):=⟨2,3,by norm_num,by norm_num⟩

def actualFarLow (s γ κ τ x:ℝ):ℝ:=actualFarBump x*actualPhysicalAmplitude s γ κ τ x
def actualFarHigh (s γ κ τ x:ℝ):ℝ:=(1-actualFarBump x)*actualPhysicalAmplitude s γ κ τ x

theorem actualFarLow_smooth (s γ κ τ:ℝ):ContDiff ℝ ∞ (actualFarLow s γ κ τ):=
  actualFarBump.contDiff.mul (actualBesselWeight_smooth s γ κ τ 1)

theorem actualFarHigh_smooth (s γ κ τ:ℝ):ContDiff ℝ ∞ (actualFarHigh s γ κ τ):=
  (contDiff_const.sub actualFarBump.contDiff).mul (actualBesselWeight_smooth s γ κ τ 1)

theorem actualFar_split (s γ κ τ x:ℝ):
    actualFarLow s γ κ τ x+actualFarHigh s γ κ τ x=actualPhysicalAmplitude s γ κ τ x:=by
  unfold actualFarLow actualFarHigh
  ring

theorem actualFarHigh_vanish (s γ κ τ:ℝ):
    actualFarHigh s γ κ τ=ᶠ[𝓝 (1:ℝ)] (fun _=>0):=by
  have h: (1:ℝ)∈Metric.ball 0 actualFarBump.rIn:=by change dist (1:ℝ) 0<2;norm_num [Real.dist_eq]
  filter_upwards [actualFarBump.eventuallyEq_one_of_mem_ball h] with y hy
  have hy':actualFarBump y=1:=hy
  simp [actualFarHigh,hy']

theorem actualFarHigh_zero_jet (s γ κ τ:ℝ):
    actualFarHigh s γ κ τ 1=0∧deriv (actualFarHigh s γ κ τ) 1=0:=by
  have H:=actualFarHigh_vanish s γ κ τ
  exact ⟨H.eq_of_nhds,by rw [H.deriv_eq,deriv_const]⟩

theorem actualFarLow_zero_jet {s γ κ τ x:ℝ}(hx:3<x):
    actualFarLow s γ κ τ x=0∧deriv (actualFarLow s γ κ τ) x=0:=by
  have H:actualFarLow s γ κ τ=ᶠ[𝓝 x] (fun _=>0):=by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hB:actualFarBump y=0:=by
      apply actualFarBump.zero_of_le_dist
      change (3:ℝ)≤dist y 0
      rw [Real.dist_eq,sub_zero,abs_of_pos (show 0<y from zero_lt_three.trans hy)]
      exact hy.le
    simp [actualFarLow,hB]
  exact ⟨H.eq_of_nhds,by rw [H.deriv_eq,deriv_const]⟩

theorem actualFarHigh_eq_amplitude {s γ κ τ x:ℝ}(hx:3<x):
    actualFarHigh s γ κ τ=ᶠ[𝓝 x] actualPhysicalAmplitude s γ κ τ:=by
  filter_upwards [Ioi_mem_nhds hx] with y hy
  have hB:actualFarBump y=0:=by
    apply actualFarBump.zero_of_le_dist
    change (3:ℝ)≤dist y 0
    rw [Real.dist_eq,sub_zero,abs_of_pos (show 0<y from zero_lt_three.trans hy)]
    exact hy.le
  simp [actualFarHigh,hB]

theorem actualFarLow_compact_bounds (s γ κ τ:ℝ):
    ∃M:ℝ,0<M∧∀x∈Icc (0:ℝ) 4,|actualFarLow s γ κ τ x|≤M∧
      |deriv (actualFarLow s γ κ τ) x|≤M∧|deriv (deriv (actualFarLow s γ κ τ)) x|≤M:=by
  let w:=actualFarLow s γ κ τ
  have hw:ContDiff ℝ ∞ w:=actualFarLow_smooth s γ κ τ
  have hd:ContDiff ℝ ∞ (deriv w):=(contDiff_infty_iff_deriv.mp hw).2
  have hdd:Continuous (deriv (deriv w)):=(contDiff_infty_iff_deriv.mp hd).2.continuous
  obtain ⟨z₀,hz₀,hM₀⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (show (0:ℝ)≤4 by norm_num)) hw.continuous.abs.continuousOn
  obtain ⟨z₁,hz₁,hM₁⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (show (0:ℝ)≤4 by norm_num)) hd.continuous.abs.continuousOn
  obtain ⟨z₂,hz₂,hM₂⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (show (0:ℝ)≤4 by norm_num)) hdd.abs.continuousOn
  let M:=1+|w z₀|+|deriv w z₁|+|deriv (deriv w) z₂|
  refine ⟨M,by dsimp[M];positivity,fun x hx=>?_⟩
  have H₀:|w x|≤|w z₀|:=hM₀ hx
  have H₁:|deriv w x|≤|deriv w z₁|:=hM₁ hx
  have H₂:|deriv (deriv w) x|≤|deriv (deriv w) z₂|:=hM₂ hx
  change |w x|≤M∧|deriv w x|≤M∧|deriv (deriv w) x|≤M
  dsimp[M]
  exact ⟨by linarith [abs_nonneg (deriv w z₁),abs_nonneg (deriv (deriv w) z₂)],
    by linarith [abs_nonneg (w z₀),abs_nonneg (deriv (deriv w) z₂)],
    by linarith [abs_nonneg (w z₀),abs_nonneg (deriv w z₁)]⟩

theorem actualFarHigh_decay_bounds {s:ℝ}(hs:0<s)(γ κ τ:ℝ):
    ∃M:ℝ,0<M∧∀x≥1,|actualFarHigh s γ κ τ x|≤M*x^(-s/2)∧
      |deriv (actualFarHigh s γ κ τ) x|≤M*x^(-s/2-1)∧
      |deriv (deriv (actualFarHigh s γ κ τ)) x|≤M*x^(-s/2-2):=by
  let w:=actualFarHigh s γ κ τ
  let v:=actualPhysicalAmplitude s γ κ τ
  let D:=|s|+|γ|+|κ|+|τ|
  let E:=2*|s|+4*|γ|+6*|κ|+8*|τ|
  have hD:0≤D:=by dsimp[D];positivity
  have hE:0≤E:=by dsimp[E];positivity
  have hw:ContDiff ℝ ∞ w:=actualFarHigh_smooth s γ κ τ
  have hd:ContDiff ℝ ∞ (deriv w):=(contDiff_infty_iff_deriv.mp hw).2
  have hdd:Continuous (deriv (deriv w)):=(contDiff_infty_iff_deriv.mp hd).2.continuous
  obtain ⟨z₀,hz₀,hM₀⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (show (1:ℝ)≤4 by norm_num)) hw.continuous.abs.continuousOn
  obtain ⟨z₁,hz₁,hM₁⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (show (1:ℝ)≤4 by norm_num)) hd.continuous.abs.continuousOn
  obtain ⟨z₂,hz₂,hM₂⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (show (1:ℝ)≤4 by norm_num)) hdd.abs.continuousOn
  obtain ⟨P,hP,hEnv⟩:=actualBesselWeight_envelope hs (show 0<s/2 by positivity) γ κ τ
  let C:=1+|w z₀|+|deriv w z₁|+|deriv (deriv w) z₂|
  let M:=C*(4:ℝ)^(s/2+2)+P*(1+D+D^2+E)
  have hC:0<C:=by dsimp[C];positivity
  have hM:0<M:=by dsimp[M];positivity
  refine ⟨M,hM,fun x hx=>?_⟩
  have hx0:0<x:=zero_lt_one.trans_le hx
  by_cases h4:x≤4
  · have H₀:|w x|≤C:=(hM₀ ⟨hx,h4⟩).trans (by dsimp[C];linarith [abs_nonneg (deriv w z₁),abs_nonneg (deriv (deriv w) z₂)])
    have H₁:|deriv w x|≤C:=(hM₁ ⟨hx,h4⟩).trans (by dsimp[C];linarith [abs_nonneg (w z₀),abs_nonneg (deriv (deriv w) z₂)])
    have H₂:|deriv (deriv w) x|≤C:=(hM₂ ⟨hx,h4⟩).trans (by dsimp[C];linarith [abs_nonneg (w z₀),abs_nonneg (deriv w z₁)])
    have H(j:ℝ)(hj:0≤j)(hj2:j≤2):C≤M*x^(-s/2-j):=by
      have hP':x^(s/2+j)≤(4:ℝ)^(s/2+2):=
        (Real.rpow_le_rpow hx0.le h4 (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      have hX:0<x^(s/2+j):=Real.rpow_pos_of_pos hx0 _
      rw [show -s/2-j= -(s/2+j) by ring,Real.rpow_neg hx0.le]
      rw [←div_eq_mul_inv]
      apply (le_div_iff₀ hX).2
      exact (mul_le_mul_of_nonneg_left hP' hC.le).trans (by dsimp only [M];exact le_add_of_nonneg_right (by positivity))
    change |w x|≤M*x^(-s/2)∧|deriv w x|≤M*x^(-s/2-1)∧|deriv (deriv w) x|≤M*x^(-s/2-2)
    exact ⟨H₀.trans (by simpa using H 0 le_rfl (by norm_num)),H₁.trans (H 1 (by norm_num) (by norm_num)),
      H₂.trans (H 2 (by norm_num) le_rfl)⟩
  · have hEq:=actualFarHigh_eq_amplitude (s:=s) (γ:=γ) (κ:=κ) (τ:=τ) (show 3<x by linarith)
    have hV:0<v x:=actualBesselWeight_pos s γ κ τ 1 x
    have hV0:v x≤P*x^(-s/2):=by
      change actualBesselWeight s γ κ τ 1 x≤_
      simpa only [show -s+s/2= -s/2 by ring] using (hEnv 1 le_rfl x hx0).2 hx
    have hV1:|deriv v x|≤v x*D/x:=actualBesselWeight_deriv_bound s γ κ τ zero_lt_one hx0
    have hV2:|deriv (deriv v) x|≤v x*(D^2+E)/x^2:=by
      have he:D^2+E=(|s|+|γ|+|κ|+|τ|)^2+2*|s|+4*|γ|+6*|κ|+8*|τ|:=by dsimp [D,E];ring
      rw [he]
      exact actualPhysicalAmplitude_second_bound s γ κ τ hx
    change |w x|≤M*x^(-s/2)∧|deriv w x|≤M*x^(-s/2-1)∧|deriv (deriv w) x|≤M*x^(-s/2-2)
    change w=ᶠ[𝓝 x] v at hEq
    rw [hEq.eq_of_nhds,hEq.deriv_eq,hEq.deriv.deriv_eq,abs_of_pos hV]
    have hM1:P≤M:=by dsimp only [M];nlinarith only [mul_nonneg hP.le hD,mul_nonneg hP.le (sq_nonneg D),mul_nonneg hP.le hE,mul_nonneg hC.le (Real.rpow_nonneg (by norm_num : (0:ℝ)≤4) (s/2+2))]
    have hM2:P*D≤M:=by dsimp only [M];nlinarith only [mul_nonneg hP.le (sq_nonneg D),mul_nonneg hP.le hE,mul_nonneg hC.le (Real.rpow_nonneg (by norm_num : (0:ℝ)≤4) (s/2+2)),hP.le]
    have hM3:P*(D^2+E)≤M:=by dsimp only [M];nlinarith only [mul_nonneg hP.le hD,mul_nonneg hC.le (Real.rpow_nonneg (by norm_num : (0:ℝ)≤4) (s/2+2)),hP.le]
    refine ⟨hV0.trans (mul_le_mul_of_nonneg_right hM1 (Real.rpow_nonneg hx0.le _)),?_,?_⟩
    · calc
        _ ≤ v x*D/x:=hV1
        _ ≤ P*x^(-s/2)*D/x:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hV0 hD) hx0.le
        _ = P*D*x^(-s/2-1):=by
          have H:x^(-s/2-1)=x^(-s/2)/x:=by rw [Real.rpow_sub hx0,Real.rpow_one]
          rw [H]
          ring
        _ ≤ _:=mul_le_mul_of_nonneg_right hM2 (Real.rpow_nonneg hx0.le _)
    · calc
        _ ≤ v x*(D^2+E)/x^2:=hV2
        _ ≤ P*x^(-s/2)*(D^2+E)/x^2:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hV0 (by positivity)) (sq_nonneg _)
        _ = P*(D^2+E)*x^(-s/2-2):=by
          have H:x^(-s/2-2)=x^(-s/2)/x^2:=by rw [Real.rpow_sub hx0,Real.rpow_two]
          rw [H]
          ring
        _ ≤ _:=mul_le_mul_of_nonneg_right hM3 (Real.rpow_nonneg hx0.le _)

end
end R532
