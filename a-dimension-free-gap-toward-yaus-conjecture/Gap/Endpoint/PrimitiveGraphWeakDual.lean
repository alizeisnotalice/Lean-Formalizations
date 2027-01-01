module

public import Gap.Endpoint.RoundHeatSmoothingBudget
public import Gap.Core.Components.Dual

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter InnerProductSpace Geometry Moving Selection Components Recovery YauGap.Limit
open scoped ContDiff Topology InnerProductSpace Interval ENNReal

variable {n : ℕ}

private theorem primitive_test_dual (f : RoundL2 n) {t N : ℝ} (hDual : DualBound t f N)
    (u : RoundDomain n) :
    |⟪f,roundH2Value u⟫_ℝ| ≤
      N*Real.sqrt (t⁻¹*‖roundH2Value u‖^2+‖roundH2Gradient u‖^2) := by
  let P := {u : RoundDomain n | |⟪f,roundH2Value u⟫_ℝ| ≤
    N*Real.sqrt (t⁻¹*‖roundH2Value u‖^2+‖roundH2Gradient u‖^2)}
  have hClosed : IsClosed P := isClosed_le
    (continuous_const.inner roundH2Value.continuous).abs
    (continuous_const.mul (((roundH2Value.continuous.norm.pow 2).const_mul t⁻¹).add
      (roundH2Gradient.continuous.norm.pow 2)).sqrt)
  change u ∈ P
  apply closure_minimal _ hClosed (smoothRoundH2_denseRange (round_support n) u)
  rintro _ ⟨q,rfl⟩
  let v := smoothRoundH2 (round n) (round_support n) q.val (SmoothSphereTests.smooth q)
  have hQ := SmoothSphereTests.smooth q
  have hf : MemLp q.val 2 (round n) := memLp_roundSupport (round_support n) hQ.continuous
  have hg : MemLp (gradS q.val) 2 (round n) :=
    memLp_roundSupport (round_support n) (contDiff_gradS hQ).continuous
  have hv : roundH2Value v =ᵐ[round n] q.val := hf.coeFn_toLp
  have hG : roundH2Gradient v =ᵐ[round n] gradS q.val := hg.coeFn_toLp
  have hEq : ⟪f, roundH2Value v⟫_ℝ = ∫ x, f x*q.val x ∂round n := by
    rw [L2.inner_def]
    exact integral_congr_ae (hv.mono fun x hx => by
      change roundH2Value v x * f x = _
      rw [hx,mul_comm])
  have hEnergy : scalarFirstEnergy t q.val =
      t⁻¹*‖roundH2Value v‖^2+‖roundH2Gradient v‖^2 := by
    unfold scalarFirstEnergy
    rw [integral_add (hf.integrable_sq.const_mul t⁻¹)
      (hg.integrable_norm_pow (p := 2) (by norm_num)),integral_const_mul,
      lp_norm_sq_eq_of_ae _ _ hv, lp_norm_sq_eq_of_ae _ _ hG]
    simp only [Real.norm_eq_abs,sq_abs]
  change |⟪f,roundH2Value v⟫_ℝ| ≤ _
  rw [hEq,← hEnergy]
  exact hDual q.val hQ

private theorem primitive_inner_nonneg (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (f : RoundL2 n) :
    0 ≤ ⟪roundHeatL2Primitive hn ht f,roundHeatL2At hn t f⟫_ℝ := by
  rw [real_inner_comm,inner_roundHeatL2Primitive hn ht]
  apply intervalIntegral.integral_nonneg ht
  intro r hr
  rw [roundHeatOperator_symmetric (Heat.actual_heat_kernel hn) t,← roundHeatL2At_comp_apply hn ht hr.1]
  have hpos : 0 ≤ (t+r)/2 := by linarith only [ht,hr.1]
  rw [show t+r = 2*((t+r)/2) by ring,roundHeatL2At_inner_double hn hpos,real_inner_self_eq_norm_sq]
  exact sq_nonneg _

private theorem primitive_lTwo_budget (hn : 0 < n) {t : ℝ} (ht : 0 < t) (f : RoundL2 n) :
    t⁻¹*‖roundHeatL2Primitive hn ht.le f‖^2 ≤ ⟪f,roundHeatL2Primitive hn ht.le f⟫_ℝ := by
  let P := roundHeatL2At hn
  let J := roundHeatL2Primitive hn ht.le
  let I := Ioc (0:ℝ) t
  let μ := volume.restrict I
  let _ : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Ioc _ _
  let X := fun r => ‖P r f‖
  let H := fun r => ⟪f,P r f⟫_ℝ
  have hPt (r : ℝ) (hr : r ∈ I) : (X r)^2 ≤ H r := by
    have h₀ : 0 ≤ r/2 := by linarith only [hr.1]
    have hDouble : 2*(r/2)=r := by ring
    change ‖P r f‖^2 ≤ ⟪f,P r f⟫_ℝ
    calc
      _ ≤ ‖P (r/2) f‖^2 := by
        apply pow_le_pow_left₀ (norm_nonneg _) _
        calc
          ‖P r f‖ = ‖P (r/2+r/2) f‖ := congrArg (fun u => ‖P u f‖) (by ring)
          _ = ‖P (r/2) (P (r/2) f)‖ := congrArg norm (roundHeatL2At_comp_apply hn h₀ h₀ f)
          _ ≤ _ := roundHeatOperator_norm_apply_le (Heat.actual_heat_kernel hn) _ _
      _ = _ := by
        calc
          _ = ⟪f,P (2*(r/2)) f⟫_ℝ := by
            rw [roundHeatL2At_inner_double hn h₀,real_inner_self_eq_norm_sq]
          _ = _ := by rw [hDouble]
  have hTime : ∀ᵐ r ∂μ, r ∈ I := ae_restrict_mem measurableSet_Ioc
  have hPc : ContinuousOn (fun r => P r f) (Icc 0 t) :=
    (roundHeatOperator_continuousOn hn (Heat.actual_heat_kernel hn) f).mono Icc_subset_Ici_self
  have hH : Integrable H μ :=
    ((continuousOn_const.inner hPc).intervalIntegrable_of_Icc ht.le).1
  have hX : MemLp X 2 μ := by
    have hBound := roundHeatOperator_norm_apply_le (Heat.actual_heat_kernel hn)
    exact MemLp.of_bound (hPc.norm.aestronglyMeasurable measurableSet_Icc |>.mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) ‖f‖ (Eventually.of_forall fun r => by
        change ‖‖P r f‖‖ ≤ _
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hBound r f)
  have hInt : (∫ r,(X r)^2 ∂μ) ≤ ∫ r,H r ∂μ :=
    integral_mono_ae hX.integrable_sq hH (hTime.mono hPt)
  have hCs := integral_abs_mul_le_sqrt_mul_sqrt hX
    (memLp_const (μ := μ) (p := 2) (1 : ℝ))
  have htμ : μ.real univ = t := by simp [μ,I,Measure.real,ht.le]
  have hCs' : (∫ r,X r ∂μ) ≤ Real.sqrt (∫ r,X r^2 ∂μ)*Real.sqrt t := by
    simpa only [X,abs_of_nonneg (norm_nonneg _),abs_one,mul_one,one_pow,integral_const,
      smul_eq_mul,htμ] using hCs
  have hJ : ‖J f‖ ≤ ∫ r,X r ∂μ := by
    change ‖∫ r in 0..t,P r f‖ ≤ _
    rw [intervalIntegral.integral_of_le ht.le]
    exact norm_integral_le_integral_norm _
  have hJ' := pow_le_pow_left₀ (norm_nonneg _) (hJ.trans hCs') 2
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),Real.sq_sqrt ht.le] at hJ'
  have hT : ‖J f‖^2 ≤ t*⟪f,J f⟫_ℝ := by
    rw [inner_roundHeatL2Primitive hn ht.le,intervalIntegral.integral_of_le ht.le]
    exact hJ'.trans ((mul_le_mul_of_nonneg_right hInt ht.le).trans_eq (by ring))
  change t⁻¹*‖J f‖^2 ≤ _
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ ht).2
  exact hT.trans_eq (by ring)

/-- The actual scalar primitive takes weak volume-dual input. Both
the value and gradient estimates use the input time in the dual norm. -/
theorem weak_scalar_round_primitive_energy (hn : 0 < n) {t N : ℝ} (ht : 0 < t)
    (f : RoundL2 n) (hDual : DualBound t f N) :
    ∃ u : RoundDomain n,
      roundH2Value u = roundHeatL2Primitive hn ht.le f ∧
      roundH2D n u = f-roundHeatL2At hn t f ∧
      t⁻¹*‖roundH2Value u‖^2+‖roundH2Gradient u‖^2 ≤ 4*N^2 := by
  obtain ⟨u,hV,hD⟩ := exists_roundHeatL2Primitive_graph hn ht.le f
  let J := roundHeatL2Primitive hn ht.le
  let C := t⁻¹*‖roundH2Value u‖^2+‖roundH2Gradient u‖^2
  let Z := ⟪f,J f⟫_ℝ
  have h₂ : t⁻¹*‖roundH2Value u‖^2 ≤ Z := by rw [hV]; exact primitive_lTwo_budget hn ht f
  have hG : ‖roundH2Gradient u‖^2 ≤ Z := by
    rw [← real_inner_self_eq_norm_sq,← round_graph_green hn u u,hV,hD,inner_sub_right]
    have hI := primitive_inner_nonneg hn ht.le f
    have hSymm : ⟪J f,f⟫_ℝ = Z := real_inner_comm _ _
    change ⟪J f,f⟫_ℝ-⟪J f,roundHeatL2At hn t f⟫_ℝ ≤ Z
    rw [hSymm]
    linarith only [hI]
  have hZ : Z ≤ N*Real.sqrt C := by
    have hh := primitive_test_dual f hDual u
    have hz : |Z| = |⟪f,roundH2Value u⟫_ℝ| := by rw [hV]
    exact (le_abs_self Z).trans (hz ▸ hh)
  have hC : 0 ≤ C := by unfold C; positivity
  have hB : C ≤ 2*N*Real.sqrt C := by unfold C at *; linarith only [h₂,hG,hZ]
  refine ⟨u,hV,hD,?_⟩
  change C ≤ 4*N^2
  by_cases hC₀ : C = 0
  · rw [hC₀]; positivity
  have hr := Real.sqrt_pos.2 (lt_of_le_of_ne hC (Ne.symm hC₀))
  have hh : Real.sqrt C ≤ 2*N := le_of_mul_le_mul_right (by
    rw [← pow_two,Real.sq_sqrt hC]
    exact hB) hr
  have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg C) hh 2
  rw [Real.sq_sqrt hC,mul_pow] at hSq
  norm_num at hSq
  exact hSq

end YauGap.Endpoint
