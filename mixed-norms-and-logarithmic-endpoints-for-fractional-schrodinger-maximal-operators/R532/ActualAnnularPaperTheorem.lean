module
public import R532.ActualAnnularPaperBridge

@[expose] public section
namespace R532
open MeasureTheory Set Filter Function Metric FourierTransform
open R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 4000000

/-- The literal strong norm of the original physical input, using
angular Fourier support only for the forward operator. -/
def paperAnnularPNorm (p:ℝ)(g:LinePacket):ℝ:=(∫x,‖g x‖^p)^(1/p)

theorem paperAnnularPNorm_nonneg (p:ℝ)(g:LinePacket):0≤paperAnnularPNorm p g:=
  Real.rpow_nonneg (integral_nonneg (μ:=volume) (fun x=>Real.rpow_nonneg (norm_nonneg (g x)) _)) _

theorem paperAnnularInput_pNorm (g:LinePacket){p:ℝ}(hp:0<p):
    physicalPNorm p (paperAnnularInput g)=(2*Real.pi)^((p-1)/p)*paperAnnularPNorm p g:=by
  unfold physicalPNorm paperAnnularPNorm
  rw [paperAnnularInput_mass,Real.mul_rpow (Real.rpow_nonneg Real.two_pi_pos.le _)
    (integral_nonneg (μ:=volume) (fun x=>Real.rpow_nonneg (norm_nonneg (g x)) _)),←Real.rpow_mul Real.two_pi_pos.le]
  congr 2
  ring

theorem paperAnnularInput_cubicNorm (g:LinePacket):
    (cubicInputMass (paperAnnularInput g))^(1/3:ℝ)=(2*Real.pi)^((3-1)/(3:ℝ))*paperAnnularPNorm 3 g:=
  by
    have H:=paperAnnularInput_pNorm g (p:=3) (by norm_num)
    unfold physicalPNorm physicalPMass at H
    unfold cubicInputMass
    have he:∀x:ℝ, ‖paperAnnularInput g x‖^(3:ℝ)=‖paperAnnularInput g x‖^(3:ℕ):=fun x=>Real.rpow_natCast _ 3
    simp_rw [he] at H
    exact H

/-- Width W bounds both the graph coefficients and the actual phase
compatibility. Constants depend only on W and the stipulated phase
derivative/curvature bounds, not graph, phase, g, E or R. -/
theorem paperAnnular_mixed_mass (C:ℕ→ℝ)(c W p:ℝ)(hc:0<c)(hW:1≤W)(hp:2≤p)(hp3:p<3)
    (hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1):
    ∃A>0,∀{E:Set ℝ},MeasurableSet E→volume E≠⊤→∀G:AnnularGraph E,G.W≤W→
      ∀{φ:ℝ→ℝ},ActualCFJLZPhaseClass C c φ→G.phaseCompatible φ→∀g:LinePacket,paperAnnularSupport g→
      (∫x in E,‖paperAnnularEvolution φ g (G.planeMap x)‖)≤
      A*G.R^(1/2-1/p)*(volume.real E)^((1+1/p)/2)*paperAnnularPNorm p g:=by
  obtain ⟨J,hJ,H⟩:=annular_actual_mixed C c W p hc hW hp hp3 hC hC₀ hC₁
    paperAnnularCutoff paperAnnularCutoff_smooth (fun ξ hξ=>paperAnnularCutoff_zero (by simpa only [neg_div] using hξ))
  let K:ℝ:=(2*Real.pi)^((p-1)/p)
  have hK:0<K:=Real.rpow_pos_of_pos Real.two_pi_pos _
  refine ⟨(J+1)*K,by positivity,?_⟩
  intro E hE hVol G hGW φ hφ hComp g hg
  have H':=H E hE hVol G hGW (paperAnnularPhase φ)
    (paperAnnularPhase_class hφ) (paperAnnularPhase_measurable hφ.smooth) (paperAnnularPhase_compatible G hComp)
    (paperAnnularInput g) (paperAnnularInput_memLp g (by linarith:0<p))
  simp_rw [paperAnnularForward_eq G φ hg,paperAnnularInput_pNorm g (by linarith:0<p)] at H'
  refine H'.trans ?_
  change J*G.R^(1/2-1/p)*(volume.real E)^((1+1/p)/2)*(K*paperAnnularPNorm p g)≤_
  have hF:0≤G.R^(1/2-1/p)*(volume.real E)^((1+1/p)/2)*paperAnnularPNorm p g:=by
    positivity [show 0≤G.R from zero_le_one.trans G.hR,measureReal_nonneg (μ:=volume) (s:=E),paperAnnularPNorm_nonneg p g]
  have W':J*K≤(J+1)*K:=mul_le_mul_of_nonneg_right (by linarith) hK.le
  calc
    _=J*K*(G.R^(1/2-1/p)*(volume.real E)^((1+1/p)/2)*paperAnnularPNorm p g):=by ring
    _≤(J+1)*K*(G.R^(1/2-1/p)*(volume.real E)^((1+1/p)/2)*paperAnnularPNorm p g):=mul_le_mul_of_nonneg_right W' hF
    _=_:=by ring

theorem paperAnnular_cubic_mass (C:ℕ→ℝ)(c W q:ℝ)(hc:0<c)(hW:1≤W)(hq:3<q)
    (hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1):
    ∃A>0,∀{E:Set ℝ},MeasurableSet E→volume E≠⊤→∀G:AnnularGraph E,G.W≤W→
      ∀{φ:ℝ→ℝ},ActualCFJLZPhaseClass C c φ→G.phaseCompatible φ→∀g:LinePacket,paperAnnularSupport g→
      (∫x in E,‖paperAnnularEvolution φ g (G.planeMap x)‖)≤
      A*G.R^(1/6:ℝ)*(volume.real E)^(1-1/q)*paperAnnularPNorm 3 g:=by
  obtain ⟨J,hJ,H⟩:=annular_actual_cubic C c W q hc hW hq hC hC₀ hC₁
    paperAnnularCutoff paperAnnularCutoff_smooth (fun ξ hξ=>paperAnnularCutoff_zero (by simpa only [neg_div] using hξ))
  let K:ℝ:=(2*Real.pi)^((3-1)/(3:ℝ))
  have hK:0<K:=Real.rpow_pos_of_pos Real.two_pi_pos _
  refine ⟨(J+1)*K,by positivity,?_⟩
  intro E hE hVol G hGW φ hφ hComp g hg
  have H':=H E hE hVol G hGW (paperAnnularPhase φ)
    (paperAnnularPhase_class hφ) (paperAnnularPhase_measurable hφ.smooth) (paperAnnularPhase_compatible G hComp)
    (paperAnnularInput g) (by simpa using paperAnnularInput_memLp g (by norm_num:0<(3:ℝ)))
  simp_rw [paperAnnularForward_eq G φ hg,paperAnnularInput_cubicNorm] at H'
  refine H'.trans ?_
  change J*G.R^(1/6:ℝ)*(volume.real E)^(1-1/q)*(K*paperAnnularPNorm 3 g)≤_
  have hF:0≤G.R^(1/6:ℝ)*(volume.real E)^(1-1/q)*paperAnnularPNorm 3 g:=by
    positivity [show 0≤G.R from zero_le_one.trans G.hR,measureReal_nonneg (μ:=volume) (s:=E),paperAnnularPNorm_nonneg 3 g]
  calc
    _=J*K*(G.R^(1/6:ℝ)*(volume.real E)^(1-1/q)*paperAnnularPNorm 3 g):=by ring
    _≤(J+1)*K*(G.R^(1/6:ℝ)*(volume.real E)^(1-1/q)*paperAnnularPNorm 3 g):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hK.le) hF
    _=_:=by ring

theorem paperAnnularGraph_integrableOn {E U:Set ℝ}(hVol:volume U≠⊤)(G:AnnularGraph E)
    {φ:ℝ→ℝ}(hφ:ContDiffOn ℝ ∞ φ phaseDomain){g:LinePacket}(hg:paperAnnularSupport g):
    IntegrableOn (fun x=>‖paperAnnularEvolution φ g (G.planeMap x)‖) U:=by
  haveI:IsFiniteMeasure (volume.restrict U):=⟨by rw [Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
  have hM:Measurable (fun x=>‖paperAnnularEvolution φ g (G.planeMap x)‖):=
    ((paperAnnularEvolution_measurable hφ hg).comp G.planeMap_measurable).norm
  let K:=∫ξ,‖angularFourier g ξ‖/(2*Real.pi)
  have hI:Integrable (fun ξ=>‖angularFourier g ξ‖/(2*Real.pi)):=by
    simp_rw [angularFourier_endpoint_eq]
    exact (actualEndpointFourier_integrable g).norm.div_const _
  apply (integrable_const K).mono' hM.aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  unfold paperAnnularEvolution angularEvolution actualPhaseEvolution
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  exact ae_of_all _ (fun ξ=>by dsimp only;rw [one_mul,physicalPhaseDensity_norm])

theorem paperAnnular_restrictGraph_compatible {E U:Set ℝ}(G:AnnularGraph E)(hU:U⊆E)
    {φ:ℝ→ℝ}(h:G.phaseCompatible φ):(G.restrictGraph hU).phaseCompatible φ:=h

/-- Literal Proposition 3.1 first bound in genuine pushed-forward
measure, for arbitrary measurable graph domain (not just finite measure). -/
theorem actual_paper_prop31_mixed (C:ℕ→ℝ)(c W p:ℝ)(hc:0<c)(hW:1≤W)(hp:2≤p)(hp3:p<3)
    (hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1):
    ∃A>0,∀{E:Set ℝ},MeasurableSet E→∀G:AnnularGraph E,G.W≤W→
      ∀{φ:ℝ→ℝ},ActualCFJLZPhaseClass C c φ→G.phaseCompatible φ→∀g:LinePacket,paperAnnularSupport g→∀t>0,
      paperAnnularMeasure G {z|t<‖paperAnnularEvolution φ g z‖}≤
        ENNReal.ofReal ((A*G.R^(1/2-1/p)*paperAnnularPNorm p g/t)^(2*p/(p-1))):=by
  obtain ⟨A,hA,H⟩:=paperAnnular_mixed_mass C c W p hc hW hp hp3 hC hC₀ hC₁
  refine ⟨A,hA,?_⟩
  intro E hE G hGW φ hφ hComp g hg t ht
  let F:=fun u=>paperAnnularEvolution φ g (G.planeMap u)
  let q:=2*p/(p-1)
  let K:=A*G.R^(1/2-1/p)*paperAnnularPNorm p g
  have hp0:0<p:=by linarith
  have hp1:1<p:=by linarith
  have hq:1<q:=by unfold q;apply (lt_div_iff₀ (sub_pos.mpr hp1)).2;linarith
  have hK:0≤K:=by dsimp [K];positivity [show 0≤G.R from zero_le_one.trans G.hR,paperAnnularPNorm_nonneg p g]
  have hFm:Measurable F:=(paperAnnularEvolution_measurable hφ.smooth hg).comp G.planeMap_measurable
  have hFI:∀S⊆E,MeasurableSet S→volume S≠⊤→IntegrableOn (fun u=>‖F u‖) S:=
    fun S _ _ hV=>paperAnnularGraph_integrableOn hV G hφ.smooth hg
  have hMass:∀S⊆E,MeasurableSet S→volume S≠⊤→(∫u in S,‖F u‖)≤K*(volume.real S)^(1-1/q):=by
    intro S hS hSm hSv
    have HS:=H hSm hSv (G.restrictGraph hS) hGW hφ (paperAnnular_restrictGraph_compatible G hS hComp) g hg
    have hExp:1-1/q=(1+1/p)/2:=by unfold q;field_simp [hp0.ne',sub_ne_zero.mpr (Ne.symm hp1.ne)];ring
    rw [hExp]
    change (∫u in S,‖F u‖)≤_
    refine HS.trans_eq ?_
    change _=_
    unfold K
    change A*G.R^_*(volume.real S)^_*paperAnnularPNorm _ g=_
    ring
  rw [paperAnnularMeasure_superlevel G hφ.smooth hg]
  exact annular_weak_of_mass hE F hFm hFI q K hq hK hMass t ht

/-- Literal Proposition 3.1 second bound, p=3 and arbitrary finite q>3. -/
theorem actual_paper_prop31_cubic (C:ℕ→ℝ)(c W q:ℝ)(hc:0<c)(hW:1≤W)(hq:3<q)
    (hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1):
    ∃A>0,∀{E:Set ℝ},MeasurableSet E→∀G:AnnularGraph E,G.W≤W→
      ∀{φ:ℝ→ℝ},ActualCFJLZPhaseClass C c φ→G.phaseCompatible φ→∀g:LinePacket,paperAnnularSupport g→∀t>0,
      paperAnnularMeasure G {z|t<‖paperAnnularEvolution φ g z‖}≤
        ENNReal.ofReal ((A*G.R^(1/6:ℝ)*paperAnnularPNorm 3 g/t)^q):=by
  obtain ⟨A,hA,H⟩:=paperAnnular_cubic_mass C c W q hc hW hq hC hC₀ hC₁
  refine ⟨A,hA,?_⟩
  intro E hE G hGW φ hφ hComp g hg t ht
  let F:=fun u=>paperAnnularEvolution φ g (G.planeMap u)
  let K:=A*G.R^(1/6:ℝ)*paperAnnularPNorm 3 g
  have hK:0≤K:=by dsimp [K];positivity [show 0≤G.R from zero_le_one.trans G.hR,paperAnnularPNorm_nonneg 3 g]
  have hFm:Measurable F:=(paperAnnularEvolution_measurable hφ.smooth hg).comp G.planeMap_measurable
  have hFI:∀S⊆E,MeasurableSet S→volume S≠⊤→IntegrableOn (fun u=>‖F u‖) S:=
    fun S _ _ hV=>paperAnnularGraph_integrableOn hV G hφ.smooth hg
  have hMass:∀S⊆E,MeasurableSet S→volume S≠⊤→(∫u in S,‖F u‖)≤K*(volume.real S)^(1-1/q):=by
    intro S hS hSm hSv
    have HS:=H hSm hSv (G.restrictGraph hS) hGW hφ (paperAnnular_restrictGraph_compatible G hS hComp) g hg
    refine HS.trans_eq ?_
    unfold K
    change A*G.R^_*(volume.real S)^_*paperAnnularPNorm _ g=_
    ring
  rw [paperAnnularMeasure_superlevel G hφ.smooth hg]
  exact annular_weak_of_mass hE F hFm hFI q K (by linarith) hK hMass t ht

end
end R532
