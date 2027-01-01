module

public import Gap.Recovery.AnnulusResidualWeighted
public import Gap.Recovery.AnnulusScoreTime

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint Metric InnerProductSpace TensorProduct Moving
open scoped ENNReal ContDiff Interval InnerProductSpace TensorProduct

variable {n : ℕ}

/-- The second block of the positive scalar primitive obeys the same
dimension-independent bound as the first block. -/
theorem actual_round_primitive_twice_ae (hn : 0 < n) {l B : ℝ} (hl : 0 < l)
    {f : Amb n → ℝ} (hf : Continuous f)
    (hJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l f x ≤ B) :
    ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n (2*l) f x ≤ 2*B := by
  let F := memLp_roundSupport (round_support n) hf
  let z := F.toLp f
  let K := Heat.kernel n
  let hK := actual_heat_kernel hn
  let hLap := joint_laplacian hn
  let hC := actual_roundHeat_jointContinuous hn
  have hz : (z : Amb n → ℝ) =ᵐ[round n] f := F.coeFn_toLp
  obtain ⟨M,hM⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn hf.continuousOn
  let M₀ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hb : ∀ᵐ x ∂round n, |z x| ≤ M₀ := by
    filter_upwards [hz,round_support n] with x hx hxS
    rw [hx]
    exact (by simpa only [Real.norm_eq_abs] using hM x (mem_sphere_zero_iff_norm.mpr hxS) :
      |f x| ≤ M).trans (le_max_left _ _)
  have hRep (t : ℝ) (ht : 0 ≤ t) :
      (roundHeatPrimitive hK t z : Amb n → ℝ) =ᵐ[round n] Endpoint.roundHeatPrimitive n t f := by
    refine (roundHeatOperator_intervalIntegrable_ae hn hK hC z hM₀ hb le_rfl ht).trans (ae_of_all _ ?_)
    intro x
    unfold Endpoint.roundHeatPrimitive
    simp only [intervalIntegral.integral_of_le ht]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume) (s := Ioc (0:ℝ) t)] with r hr
    exact congrFun (heatApply_congr_ae_of_ne_zero K hr.1.ne' hz) x
  have h₀ : ∀ᵐ x ∂round n, roundHeatPrimitive hK l z x ≤ B := by
    filter_upwards [hRep l hl.le,hJ] with _ he hh
    exact he.trans_le hh
  have hNew := roundHeatPrimitive_twice_le hn hK hLap z hl h₀
  filter_upwards [hRep (2*l) (by positivity),hNew] with _ he hh
  exact he.symm.trans_le hh

/-- The total normal score on the physical heat annulus is controlled by
the small first primitive and the actual signed divergence response. -/
theorem actual_annulus_normalScore_small :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 0 < n)
      {ρ e : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
      (he : ContDiff ℝ ∞ e) {l s d : ℝ} (hl : 0 < l) (hs : 0 < s) (hd : 0 ≤ d)
      (hJ : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (fun y => ρ y*e y^2) x ≤ d*s),
      ∀ᵐ x ∂round n,
        (∫ t in l/2..l,∫ y, normalScoreEnergy n A x t y*e y^2 ∂weighted ρ) ≤
          C*d*s/l + |weightedAnnulusHeat n (l/4) (2*l) (annulusTimeWeight l)
            (divS (chargeCurrent ρ A (fun y => e y^2))) x| := by
  obtain ⟨C,hC,hScore⟩ := actual_annulus_normalScore_time
  refine ⟨2*C,by positivity,?_⟩
  intro n hn ρ e A h he l s d hl hs hd hJ
  have h₂ := actual_round_primitive_twice_ae hn hl (h.1.continuous.mul (he.continuous.pow 2)) hJ
  filter_upwards [round_support n,h₂] with x hx hxJ
  have hi := hScore n hn h he hl hx
  change _ ≤ C/l*(Endpoint.roundHeatPrimitive n (2*l) (fun y => ρ y*e y^2) x) + _ at hi
  have heq : C/l*(2*(d*s)) = (2*C)*d*s/l := by ring
  exact hi.trans (add_le_add ((mul_le_mul_of_nonneg_left hxJ (div_nonneg hC hl.le)).trans_eq heq) le_rfl)

end YauGap.Recovery
