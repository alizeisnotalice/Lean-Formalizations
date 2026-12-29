module
public import R532.ActualAnnularCubicWidthReceiver

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal FourierTransform BigOperators Classical ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem cubic_broad_uniform (C:ℕ→ℝ)(c W D B d b Cb ζ ε:ℝ)
    (hc:0<c)(hW:0<W)(hD:0<D)(hB:0≤B)(hd:0≤d)(hdε:d≤ε/4)(hCb:0<Cb)
    (hζ:0<ζ)(hζε:ζ≤ε/10000)(hε:0<ε)(hε1:ε<1/20):
    ∃A≥0,∀(E:Set ℝ)(hE:MeasurableSet E)(hVol:volume E≠⊤)(hm:1≤volume.real E)
      (G:AnnularGraph E)(hGW:G.W≤W)(φ:ℝ→ℝ)(hφ:ActualCFJLZPhaseClass C c φ)(hφM:Measurable φ)
      (H:ℝ)(χ:CubicCutoff D B H)(f:LineL2)
      (hAt:AnnularGraph.SharpBroadAt C d b Cb c ζ ((volume.real E)^4)),
      let P:=annularPhaseOfClass C c φ hc hφ
  have hG0:0≤G.W:=by linarith[G.hW]
      ∃S:Finset ℕ,(∀j∈S,((volume.real E)^4)^(-100:ℝ)≤annularFreqWidth j∧annularFreqWidth j≤((volume.real E)^4)^(-(b/2)))∧
      (∫u in E,‖physicalForward φ G χ.χ f u‖)≤A*(volume.real E)^(2/3+ε/2)*‖f‖+
        ∑j∈S,(annularFreqWidth j)^(-ζ)*(∫u in E,P.dyadicMax G χ.χ (annularPhysicalInput f) j u/(2*Real.pi)):=by
  let A0:=2*Real.pi*(2*W*(Cb^(3/2:ℝ)+8))^(1/3:ℝ)*D
  let C0:=((16+10*Real.sqrt ((2*max 1 (C 1)+1)/c))*5*B)
  let A:=9*A0*Real.sqrt (4+C0)+18*(1+C0)
  have hC0:0≤C0:=by unfold C0;positivity
  have hA:0≤A:=by unfold A A0;positivity
  refine ⟨A,hA,?_⟩
  intro E hE hVol hm G hGW φ hφ hφM H χ f hAt
  let P:=annularPhaseOfClass C c φ hc hφ
  have hG0:0≤G.W:=by linarith[G.hW]
  let g:=annularPhysicalInput f
  have hSq:=cubic_cutoffSquare_smooth χ.χ χ.smooth
  obtain ⟨N,hN⟩:=P.local_broad_mass_homogeneous G hE hVol χ.χ (deriv (cutoffSquare χ.χ))
    χ.smooth.continuous.measurable hφM hSq.continuous.continuousOn
    (hSq.continuous_deriv (by simp)).continuousOn
    (fun x _=>(hSq.differentiable (by simp) x).hasDerivAt)
    B D hB hD χ.normBound χ.derivBound χ.band g C d b Cb c ζ ε hd hdε hCb hζ hζε hε hε1 hφ hm hAt
  let S:Finset ℕ:=(Finset.range N).filter (fun j=>((volume.real E)^4)^(-100:ℝ)≤annularFreqWidth j∧annularFreqWidth j≤((volume.real E)^4)^(-(b/2)))
  refine ⟨S,fun j hj=>(Finset.mem_filter.mp hj).2,?_⟩
  have hA0:(2*Real.pi*(2*G.W*(Cb^(3/2:ℝ)+8))^(1/3:ℝ)*D)≤A0:=by
    unfold A0
    apply mul_le_mul_of_nonneg_right _ hD.le
    apply mul_le_mul_of_nonneg_left _ Real.two_pi_pos.le
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGW (by norm_num)) (by positivity)
  change (∫u in E,‖P.fullForward G χ.χ g u‖)≤
    (9*(2*Real.pi*(2*G.W*(Cb^(3/2:ℝ)+8))^(1/3:ℝ)*D)*Real.sqrt (4+C0)+18*(1+C0))*(volume.real E)^(2/3+ε/2)*‖g‖+
      ∫u in E,P.broadNarrowSum G χ.χ g ((volume.real E)^4) (b/2) ζ N u at hN
  have hcoeff:9*(2*Real.pi*(2*G.W*(Cb^(3/2:ℝ)+8))^(1/3:ℝ)*D)*Real.sqrt (4+C0)+18*(1+C0)≤A:=by
    unfold A
    gcongr
  have hmain:=mul_le_mul (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (show 0≤volume.real E from measureReal_nonneg) (2/3+ε/2))) (annularPhysicalInput_norm f) (norm_nonneg _) (by positivity)
  have hN':(∫u in E,‖P.fullForward G χ.χ g u‖)≤A*(volume.real E)^(2/3+ε/2)*‖f‖+
    ∫u in E,P.broadNarrowSum G χ.χ g ((volume.real E)^4) (b/2) ζ N u:=hN.trans (add_le_add_left hmain _)
  haveI:IsFiniteMeasure (volume.restrict E):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
  have hI:∀j:ℕ,IntegrableOn (P.dyadicMax G χ.χ g j) E:=by
    intro j
    apply (integrable_const (D*(∫ξ in Ioc (-2:ℝ) 2,‖g ξ‖))).mono'
    · exact (P.dyadicMax_measurable G χ.χ χ.smooth.continuous.measurable hφM g j).aestronglyMeasurable
    · filter_upwards [] with u
      rw[Real.norm_eq_abs,abs_of_nonneg (P.dyadicMax_nonneg G χ.χ g j u)]
      exact P.dyadicMax_bound G χ.χ χ.smooth.continuous.measurable hφM D hD.le χ.normBound g j u
  change (∫u in E,‖physicalForward P.phi G χ.χ f u‖)≤_
  simp_rw[physicalForward_full P G χ.χ f χ.band,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,integral_div]
  change (∫u in E,‖P.fullForward G χ.χ g u‖)/(2*Real.pi)≤_
  have HH:=div_le_div_of_nonneg_right hN' Real.two_pi_pos.le
  rw[add_div] at HH
  apply HH.trans
  have hMain':A*(volume.real E)^(2/3+ε/2)*‖f‖/(2*Real.pi)≤A*(volume.real E)^(2/3+ε/2)*‖f‖:=by
    apply div_le_self (by positivity)
    linarith[Real.two_le_pi]
  apply add_le_add hMain'
  unfold broadNarrowSum
  change (∫u in E,∑j∈S,(annularFreqWidth j)^(-ζ)*P.dyadicMax G χ.χ g j u)/(2*Real.pi)≤_
  rw[integral_finsetSum _ (fun j _=>(hI j).const_mul _),Finset.sum_div]
  apply Finset.sum_le_sum
  intro j hj
  rw[integral_const_mul]
  change _≤(annularFreqWidth j)^(-ζ)*((∫u in E,P.dyadicMax G χ.χ g j u)/(2*Real.pi))
  ring_nf
  exact le_rfl

end
end R532
