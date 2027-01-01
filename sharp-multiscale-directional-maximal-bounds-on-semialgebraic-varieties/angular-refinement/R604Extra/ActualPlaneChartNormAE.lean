module
public import R604.ActualPlaneChartNorm
public import R604Extra.ActualPlaneMeanSquareAE

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1500000

/-- Uniform line L² bounds on every fixed graph-direction family
imply the true original chart plane L² norm, by the actual joint
ball-dilation integral and Cauchy--Schwarz/Tonelli. -/
theorem actual_plane_chart_norm_from_lines_ae {n d:ℕ}(hd:0<d)
    (E:Finset (PlaneMatrix (n+1)))(e:Fin d↪Fin (n+1))
    (J:PlaneMatrix (n+1)→Matrix (Fin (n+1)) (Fin d) ℝ)
    (hP:∀P∈E,IsPlaneProjection d P)(hJ:∀P∈E,ActualPlaneGraphChart P e (J P))
    (K:ℝ≥0∞)(hK:∀ᵐ z:Ambient d ∂volume.restrict (ball (0:Ambient d) 1),strongOperatorNorm 2
      (groupMaximal E (fun P (_:Fin 1)=>actualGraphLinear (J P) z))≤K):
    strongOperatorNorm 2 (planeMaximal d E)≤actualPlaneChartNormFactor (n+1) d*K:=by
  unfold strongOperatorNorm
  refine iSup_le fun f=>iSup_le fun hf=>iSup_le fun h0=>?_
  let g:=hf.aestronglyMeasurable.mk f
  have hg:Measurable g:=hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg:f=ᵐ[volume]g:=hf.aestronglyMeasurable.ae_eq_mk
  have hgLp:MemLp g 2 volume:=hf.ae_eq hfg
  have hFin:=memLp_two_power_finite hf
  have hgFin:=memLp_two_power_finite hgLp
  have hN:eLpNorm g 2 volume=eLpNorm f 2 volume:=(eLpNorm_congr_ae hfg).symm
  have hg0:eLpNorm g 2 volume≠0:=hN ▸ h0
  let M:=planeGraphRatMax E J g
  have hM:=planeGraphRatMax_joint_measurable E J g hg
  let B:ℝ≥0∞:=K^2*(∫⁻x,ENNReal.ofReal (‖g x‖^2)∂volume)
  have hB:∀ᵐ z:Ambient d ∂volume.restrict (ball (0:Ambient d) 1),∫⁻x:Ambient (n+1),(M z x)^2≤B:=by
    filter_upwards [hK] with z hz
    let v:=fun P (_:Fin 1)=>actualGraphLinear (J P) z
    have hEq:M z=ᵐ[volume]groupMaximal E v g:=planeGraphRatMax_ae_eq E J g hg hgFin z
    have hRatio: eLpNorm (groupMaximal E v g) 2 volume/eLpNorm g 2 volume≤strongOperatorNorm 2 (groupMaximal E v):=
      le_iSup_of_le g (le_iSup_of_le hgLp (le_iSup_of_le hg0 le_rfl))
    have hBound: eLpNorm (groupMaximal E v g) 2 volume≤K*eLpNorm g 2 volume:=
      (ENNReal.div_le_iff_le_mul (Or.inl hg0) (Or.inl hgLp.eLpNorm_lt_top.ne)).mp (hRatio.trans hz)
    have hMeas:=groupMaximal_aemeasurable_measurable E v g hg hgFin
    have hs (a:ℝ≥0∞):(a^(1/2:ℝ))^2=a:=by
      rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (1/2:ℝ)*(2:ℕ)=1 by norm_num,ENNReal.rpow_one]
    have Hsq:=pow_le_pow_left' hBound 2
    rw [mul_pow,eLpNorm_ENN_two_power hMeas,eLpNorm_two_power hgLp.aestronglyMeasurable,hs,hs] at Hsq
    rw [lintegral_congr_ae (hEq.mono (fun x hx=>congrArg (fun t:ℝ≥0∞=>t^2) hx))]
    exact Hsq
  let V:ℝ≥0∞:=(volume:Measure (Ambient d)) (ball 0 1)
  let L:Ambient (n+1)→ℝ≥0∞:=fun x=>∫⁻z in ball (0:Ambient d) 1,M z x
  have hMean:=actual_plane_mean_square_ae M hM B hB
  have hMean':ennL2Size volume L≤V*K*eLpNorm g 2 volume:=by
    have H:=ENNReal.rpow_le_rpow hMean (by norm_num:0≤(1/2:ℝ))
    unfold B at H
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(1/2:ℝ)),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(1/2:ℝ)),ennreal_half_square,ennreal_half_square,
      ←eLpNorm_two_power hgLp.aestronglyMeasurable] at H
    simpa only [ennL2Size,L,V,mul_assoc] using H
  let C:=actualPlaneGraphFactor (n+1) d*(2:ℝ≥0∞)^d*4
  have hPoint:planeMaximal d E g≤ fun x=>C*L x:=actual_plane_graph_family_dilation E e J hP hJ g hg
  have hPfg:=actual_plane_finite_ae_eq E hP hfg
  have hA:planeMaximal d E f≤ᵐ[volume]fun x=>C*L x:=by
    filter_upwards [hPfg] with x hx
    rw [hx];exact hPoint x
  have hL:AEMeasurable L volume:=hM.lintegral_prod_left'.aemeasurable
  have hMplane:= (plane_finite_strong_two hd E hP f hf.aestronglyMeasurable hFin).1
  have hNorm:=ennL2Size_mono_ae hA
  rw [ennL2Size_const_mul _ _ _ hL] at hNorm
  have H:=hNorm.trans (mul_le_mul' (le_refl C) hMean')
  unfold ennL2Size at H
  rw [←eLpNorm_ENN_two_power hMplane,hN] at H
  have HH:eLpNorm (planeMaximal d E f) 2 volume≤(actualPlaneChartNormFactor (n+1) d*K)*eLpNorm f 2 volume:=by
    simpa only [actualPlaneChartNormFactor,C,V,mul_assoc] using H
  exact (ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl hf.eLpNorm_lt_top.ne)).mpr HH

end
end R604
