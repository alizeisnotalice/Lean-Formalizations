module
public import R532.ActualCFJLZBandGrowth

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform Filter
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology
noncomputable section
set_option maxHeartbeats 2500000

def treeGlobalBandRadius (M R:ℝ):ℝ:=8+R+32*cycleDerivativeBound M 2+4+7*M

theorem treeGlobalBandRadius_pos {M R:ℝ}(hM:0≤M)(hR:0≤R):0<treeGlobalBandRadius M R:=by
  unfold treeGlobalBandRadius
  linarith [cycleDerivativeBound_nonneg hM 2]

theorem CFJLZPhysicalData.Y_global_band {ι:Type*}{D:CFJLZTreeData ι}{φ:ℝ→ℝ}{K M Nbound R:ℝ}{N:ℕ}
    (P:CFJLZPhysicalData D φ K M Nbound R N){r k:ℕ}(hr:r≤D.T.depth)(hk:k<D.T.nodeCount r):
    ForwardSupport (D.Y r k) (freqBox (treeGlobalBandRadius Nbound R)):=by
  let a:=D.T.center r k/twoPi
  let A:=D.T.scale r
  let Y:=R+32*cycleDerivativeBound Nbound 2+4
  have hM:=P.Nbound_nonneg
  have hY:0≤Y:=by dsimp [Y]; positivity [cycleDerivativeBound_nonneg hM 2,P.hR]
  have hA:1≤A:=D.T.scale_one_le r
  have hAp:0<A:=D.T.scale_pos r
  have ha:|a|≤2:=twoPi_center_bound D.T hk
  have ha':D.T.center r k∈phaseDomain:=abs_lt.mp ((D.T.center_bound hk).trans_lt (by norm_num))
  have hφ:|cyclePhase φ a|≤Nbound:=by
    dsimp [a]
    rw [cyclePhase_center_value φ (D.T.center_bound hk),abs_div,abs_of_pos twoPi_pos]
    have hh:|φ (D.T.center r k)|≤Nbound:=by simpa using P.hφ _ ha' 0 (by omega)
    exact (div_le_div_of_nonneg_right hh twoPi_pos.le).trans (div_le_self hM twoPi_one_le)
  have hd:|deriv (cyclePhase φ) a|≤Nbound:=by
    dsimp [a]
    rw [cyclePhase_center_deriv φ P.hf (D.T.center_bound hk)]
    simpa [iteratedDeriv_one] using P.hφ _ ha' 1 (by omega)
  intro ξ hξ
  obtain ⟨hx,hy⟩:=P.Y_support hr hk hξ
  have hx':|ξ 0-a|≤6:=hx.trans (div_le_self (by norm_num) hA)
  have hY':|ξ 1-cyclePhase φ a-deriv (cyclePhase φ) a*(ξ 0-a)|≤Y:=
    hy.trans (div_le_self hY (one_le_pow₀ hA))
  have h0:|ξ 0|≤8:=by
    rw [show ξ 0=(ξ 0-a)+a by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have h1:|ξ 1|≤Y+7*Nbound:=by
    have he:ξ 1=(ξ 1-cyclePhase φ a-deriv (cyclePhase φ) a*(ξ 0-a))+
      (cyclePhase φ a+deriv (cyclePhase φ) a*(ξ 0-a)):=by ring
    rw [he]
    have hh:=mul_le_mul hd hx' (abs_nonneg _) hM
    have hh':|deriv (cyclePhase φ) a*(ξ 0-a)|≤Nbound*6:=by rw [abs_mul]; exact hh
    exact (abs_add_le _ _).trans ((add_le_add hY' ((abs_add_le _ _).trans (add_le_add hφ hh'))).trans (by ring_nf; rfl))
  unfold freqBox treeGlobalBandRadius
  exact ⟨h0.trans (by linarith),h1.trans (by dsimp [Y]; linarith)⟩

def treeMeasureConstant (R:ℝ)(hR:0<R)(C:ℝ≥0∞):ℝ≥0∞:=
    (packetAbsMass (bandKernel R hR))^5*ENNReal.ofReal (kernelGrowthConstant (bandKernel R hR))*C*kernelGeomConstant

theorem treeMeasureConstant_lt_top (R:ℝ)(hR:0<R){C:ℝ≥0∞}(hC:C<⊤):
    treeMeasureConstant R hR C<⊤:=by
  unfold treeMeasureConstant
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.pow_lt_top (packetAbsMass_lt_top _)) ENNReal.ofReal_lt_top) hC) kernelGeomConstant_lt_top

theorem weight_energy_to_unweighted {f:Plane→ℂ}{P:Plane→ℝ}{Λ:ℝ}(hΛ:0<Λ)
    (hf:Measurable f)(hP:Measurable P)(hp:∀x,0<P x)(hcap:∀x,P x≤Λ):
    (∫⁻x,sixthDensity f x)≤ENNReal.ofReal (Λ^2)*weightedSix f P:=by
  unfold weightedSix
  have hm:Measurable (fun x=>sixthDensity f x*weightInv P x):=(sixthDensity_measurable hf).mul (weightInv_measurable hP)
  rw [←lintegral_const_mul _ hm]
  apply lintegral_mono
  intro x
  have h:1≤Λ^2*(1/(P x)^2):=by
    have hmul:=pow_le_pow_left₀ (hp x).le (hcap x) 2
    rw [mul_one_div]
    exact (le_div_iff₀ (sq_pos_of_pos (hp x))).2 (by simpa using hmul)
  have hh:1≤ENNReal.ofReal (Λ^2)*weightInv P x:=by
    unfold weightInv
    rw [←ENNReal.ofReal_mul (sq_nonneg Λ),←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h
  calc
    _ ≤ (ENNReal.ofReal (Λ^2)*weightInv P x)*sixthDensity f x:=by simpa only [one_mul] using mul_le_mul_left hh (sixthDensity f x)
    _ = _:=by ac_rfl

theorem CFJLZPhysicalData.Y_measure_bound {ι:Type*}{D:CFJLZTreeData ι}{φ:ℝ→ℝ}{K M Nbound R:ℝ}{N:ℕ}
    (P:CFJLZPhysicalData D φ K M Nbound R N)(μ:Measure Plane)[IsFiniteMeasure μ]{C:ℝ≥0∞}(hC:C<⊤)
    (hμ:∀y:Plane,∀r:ℝ,1≤r→μ (Metric.closedBall y r)≤C*ENNReal.ofReal r){r k:ℕ}
    (hr:r≤D.T.depth)(hk:k<D.T.nodeCount r):
    (∫⁻x,sixthDensity (D.Y r k) x ∂μ)≤
      treeMeasureConstant (treeGlobalBandRadius Nbound R) (treeGlobalBandRadius_pos P.Nbound_nonneg P.hR) C*
        ENNReal.ofReal (D.Λ^2)*D.energy r k:=by
  by_cases hact:(D.active r k).Nonempty
  · have he:∀x,D.weight r k x≤D.Λ:=by
      intro x
      rw [D.weight_eq_min]
      apply (min_le_right _ _).trans
      unfold CFJLZTreeData.cap treeCap
      have hh:(D.T.scale r)^(-1/2:ℝ)≤1:=Real.rpow_le_one_of_one_le_of_nonpos (D.T.scale_one_le _) (by norm_num)
      exact mul_le_of_le_one_right P.hΛ.le hh
    have hle:=weight_energy_to_unweighted P.hΛ (D.Y r k).continuous.measurable (P.node_mass_measurable r k).2
      (fun x=>(P.node_mass_pos r k hact x).2) he
    have hbd:=band_measure_sixth (treeGlobalBandRadius_pos P.Nbound_nonneg P.hR) μ hC hμ _ (P.Y_global_band hr hk)
    apply hbd.trans
    change treeMeasureConstant _ _ C*(∫⁻x,sixthDensity (D.Y r k) x)≤_
    rw [mul_assoc]
    exact mul_le_mul_right hle _
  · rw [D.Y_inactive r k (Finset.not_nonempty_iff_eq_empty.mp hact)]
    simp [sixthDensity]

end
end R532.Decoupling
