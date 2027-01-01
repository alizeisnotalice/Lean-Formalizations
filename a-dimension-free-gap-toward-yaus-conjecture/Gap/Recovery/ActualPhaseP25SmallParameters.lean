module
public import Gap.Recovery.ActualPhaseP25Coefficients

@[expose] public noncomputable section
namespace YauGap.Recovery
open Filter Set Geometry Endpoint Moving Selection Heat Comparison
open scoped Topology
set_option maxHeartbeats 1500000

theorem phase_select_small_product {A q : ℝ} (hA : 0≤A) (hq : 0<q) :
    ∃ x>0,A*x<q := by
  let x := q/(2*(A+1))
  have hx : 0<x := div_pos hq (by positivity)
  refine ⟨x,hx,?_⟩
  have h : A*x≤(A+1)*x := mul_le_mul_of_nonneg_right (by linarith) hx.le
  have he : (A+1)*x=q/2 := by unfold x;field_simp
  rw [he] at h
  exact h.trans_lt (by linarith)

/-- Auxiliary parameters are chosen in the mathematical order
ε first, then η, then δ. The ε-dependent residual coefficient
is not claimed uniformly bounded as ε goes to zero. -/
theorem phaseP25_small_parameters (c : ℕ→ℝ) (j : ℕ) (hc : 0<c j)
    {a M H E q : ℝ} (ha : 0<a) (hM : 0≤M) (hH : 0≤H) (hE : 0≤E) (hq : 0<q) :
    ∃ ε∈Ioc (0:ℝ) (1/2),∃ η>0,∃ δ>0,
      (5*phaseP25SmallCoefficient c j a M H ε η δ)*E<q := by
  let A := 5*E*(60*Components.traceConstant 16*phaseP25EnergyCoefficient c j M)
  let B := 5*E*phaseP25EnergyCoefficient c j M
  let D ε := 5*E*(2*M/a)^2*(H/(1-Real.exp (-1)))*(1+ε⁻¹)
  have hEc : 0≤phaseP25EnergyCoefficient c j M := div_nonneg (sq_nonneg _) (mul_nonneg hc.le (by norm_num))
  have hTr : 0≤Components.traceConstant 16 := Components.traceConstant_nonneg (by norm_num)
  have hA : 0≤A := by unfold A;positivity
  have hB : 0≤B := by unfold B;positivity
  let z (n : ℕ) : ℝ := 1/((n:ℝ)+2)
  have hz : Tendsto z atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0)).comp
      (tendsto_add_atTop_nat 1)
    convert h using 1
    funext n
    change 1/((n:ℝ)+2)=1/(((n+1:ℕ):ℝ)+1)
    push_cast
    congr 1
    ring
  have hL : Tendsto (fun n=>A*z n^(49/100:ℝ)) atTop (𝓝 0) := by
    have hr := (Real.continuousAt_rpow_const 0 (49/100:ℝ) (Or.inr (by norm_num))).tendsto.comp hz
    rw [Real.zero_rpow (by norm_num : (49/100:ℝ)≠0)] at hr
    simpa only [Function.comp_def,mul_zero] using tendsto_const_nhds.mul hr
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hL.eventually_lt_const (show 0<q/3 by positivity))
  let ε := z n
  have hε : ε∈Ioc (0:ℝ) (1/2) := ⟨by unfold ε z;positivity,
    (div_le_div_of_nonneg_left zero_le_one (by norm_num : (0:ℝ)<2) (by linarith only [Nat.cast_nonneg (α:=ℝ) n]))⟩
  have hεA : A*ε^(49/100:ℝ)<q/3 := hn n le_rfl
  have hD : 0≤D ε := by
    have hExp : 0<1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    unfold D
    positivity
  obtain ⟨η,hη,hηB⟩ := phase_select_small_product hB (show 0<q/3 by positivity)
  obtain ⟨δ,hδ,hδD⟩ := phase_select_small_product hD (show 0<q/3 by positivity)
  refine ⟨ε,hε,η,hη,δ,hδ,?_⟩
  have he : (5*phaseP25SmallCoefficient c j a M H ε η δ)*E=
      A*ε^(49/100:ℝ)+B*η+D ε*δ := by
    unfold phaseP25SmallCoefficient A B D
    ring
  rw [he]
  linarith only [hεA,hηB,hδD]

end YauGap.Recovery
