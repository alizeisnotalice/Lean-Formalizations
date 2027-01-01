module
public import R604.ActualPlaneFrameComparison

@[expose] public section
namespace R604
open Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1000000

/-- Ordinary Euclidean volume dilation on the exact unit ball.
Used to average over directions without relying on a special
polar-coordinate integration theorem. -/
theorem actual_plane_ball_dilation {d:ℕ}{u:ℝ}(hu:0<u)
    (g:Ambient d→ℝ≥0∞)(hg:Measurable g):
    (∫⁻z in ball (0:Ambient d) 1,g (u • z) ∂volume)=
      ((ENNReal.ofReal u)^d)⁻¹*(∫⁻t in ball (0:Ambient d) u,g t ∂volume):=by
  let e:=groupDilation (fun _:Fin d=>u) (fun _=>hu)
  have he:Measurable e:=e.toContinuousLinearEquiv.continuous.measurable
  have hs:∀z:Ambient d,e z=u • z:=by
    intro z;ext i;simp [e,groupDilation_eval]
  have hPre:e ⁻¹' ball (0:Ambient d) u=ball (0:Ambient d) 1:=by
    ext z
    change dist (e z) 0<u↔dist z 0<1
    rw [hs,dist_zero_right,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hu]
    exact (mul_lt_iff_lt_one_right hu)
  have hMap:volume.map e=((ENNReal.ofReal u)^d)⁻¹ • (volume:Measure (Ambient d)):=by
    rw [show volume.map e=(((2:ℝ≥0∞)^d)/groupRadiusVolume (fun _:Fin d=>u)) • volume from groupDilation_map_volume _ _,
      groupRadiusVolume_const u hu]
    congr 1
    rw [div_eq_mul_inv,ENNReal.mul_inv (Or.inl (by positivity:(2:ℝ≥0∞)^d≠0)) (Or.inl (ENNReal.pow_ne_top (by norm_num)))]
    rw [←mul_assoc,ENNReal.mul_inv_cancel (by positivity:(2:ℝ≥0∞)^d≠0) (ENNReal.pow_ne_top (by norm_num)),one_mul]
  simp_rw [←hs]
  rw [←hPre,←lintegral_indicator (measurableSet_ball.preimage he)]
  have hEq:(e ⁻¹' ball (0:Ambient d) u).indicator (fun z=>g (e z))=(ball (0:Ambient d) u).indicator g∘e:=by
    funext z
    by_cases hz:e z∈ball (0:Ambient d) u
    · rw [indicator_of_mem (show z∈e ⁻¹' ball (0:Ambient d) u from hz)]
      change g (e z)=(ball (0:Ambient d) u).indicator g (e z)
      rw [indicator_of_mem hz]
    · rw [indicator_of_notMem (show z∉e ⁻¹' ball (0:Ambient d) u from hz)]
      change 0=(ball (0:Ambient d) u).indicator g (e z)
      rw [indicator_of_notMem hz]
  rw [hEq]
  change (∫⁻z,(ball (0:Ambient d) u).indicator g (e z) ∂volume)=_
  rw [←lintegral_map (hg.indicator measurableSet_ball) he,hMap,lintegral_smul_measure,
    lintegral_indicator measurableSet_ball,smul_eq_mul]

/-- Enlarging the radial dilation by a factor in [1,2] gives
a scale-independent positive lower bound on the dilated ball
integral. It is the exact analytic substitute for polar radial
weights in the original codimension argument. -/
theorem actual_plane_ball_dilation_compare {d:ℕ}{R u:ℝ}(hR:0<R)(hu:1≤u)(hu2:u≤2)
    (g:Ambient d→ℝ≥0∞)(hg:Measurable g):
    ((ENNReal.ofReal R)^d)⁻¹*(∫⁻t in ball (0:Ambient d) R,g t ∂volume)≤
      (2:ℝ≥0∞)^d*(∫⁻z in ball (0:Ambient d) 1,g ((u*R) • z) ∂volume):=by
  have hU:0<u*R:=mul_pos (by linarith) hR
  rw [actual_plane_ball_dilation hU g hg]
  have hRu:R≤u*R:=by nlinarith
  have hSub:(∫⁻t in ball (0:Ambient d) R,g t)≤∫⁻t in ball (0:Ambient d) (u*R),g t:=
    lintegral_mono_set (ball_subset_ball hRu)
  have hCoeff:((ENNReal.ofReal R)^d)⁻¹≤(2:ℝ≥0∞)^d*((ENNReal.ofReal (u*R))^d)⁻¹:=by
    have H:ENNReal.ofReal (u*R)≤(2:ℝ≥0∞)*ENNReal.ofReal R:=by
      rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hu2 hR.le)
    have H':((2:ℝ≥0∞)^d*(ENNReal.ofReal R)^d)⁻¹≤((ENNReal.ofReal (u*R))^d)⁻¹:=by
      rw [←mul_pow]
      exact ENNReal.inv_le_inv.mpr (pow_le_pow_left' H _)
    have HH:=mul_le_mul' (le_refl ((2:ℝ≥0∞)^d)) H'
    rw [ENNReal.mul_inv (Or.inl (by positivity:(2:ℝ≥0∞)^d≠0)) (Or.inl (ENNReal.pow_ne_top (by norm_num))),←mul_assoc,
      ENNReal.mul_inv_cancel (by positivity:(2:ℝ≥0∞)^d≠0) (ENNReal.pow_ne_top (by norm_num)),one_mul] at HH
    exact HH
  exact (mul_le_mul' hCoeff hSub).trans_eq (mul_assoc _ _ _)

end
end R604
