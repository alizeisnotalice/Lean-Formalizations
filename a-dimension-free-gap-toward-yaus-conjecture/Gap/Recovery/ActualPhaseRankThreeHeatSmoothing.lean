module
public import Gap.Recovery.ActualPhaseRankThreeHeatDifference

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff Topology
set_option maxHeartbeats 2500000
variable {n : ℕ}

/-- Actual volume-to-H1 bound on a rank-three rotation heat test,
with no initial derivative requirement in the right-hand side. -/
theorem phase_rankThree_heat_smoothing_hOne (hn : 0<n)
    {Y : Amb n→RankThree n} (hY : ContDiff ℝ ∞ Y)
    {t l : ℝ} (ht : 0<t) (hl : 0<l) :
    l*rankThreeRoundH1 t (rankThreeRotationHeat hn l.toNNReal Y)^2≤
      (1/2+l/t)*(∫ x,‖Y x‖^2 ∂round n) := by
  let Q (a : ℝ) := rankThreeRotationHeat hn a.toNNReal Y
  let M (a : ℝ) := ∫ x,‖Q a x‖^2 ∂round n
  let J (a : ℝ) := ∫ x,rankThreeLieEnergy (Q a) x ∂round n
  let E := rankThreeRoundH1 t (Q l)^2
  have hQ (a : ℝ) : ContDiff ℝ ∞ (Q a) := rankThreeRotationHeat_contDiff hn _ hY
  have h0 : Q 0=Y := by simp [Q,Real.toNNReal_zero,rankThreeRotationHeat_zero]
  have hMc : Continuous M := by
    apply (Smoothing.round_param n).continuous_integral
    exact (rankThreeRotationHeat_joint_continuous hn hY).norm.pow 2
  have hJc : Continuous J := by
    apply (Smoothing.round_param n).continuous_integral
    change Continuous (fun z : ℝ×Amb n=>rankThreeLieEnergy (Q z.1) z.2)
    unfold rankThreeLieEnergy
    exact (continuous_finsetSum _ fun i _=>continuous_finsetSum _ fun j _=>
      ((rankThreeLieDerivative_heat_joint_continuous hn (coordinateKilling (i,j)) hY).norm.pow 2)).const_mul _
  have hAnt (a : ℝ) (ha : a∈Icc 0 l) : E≤J a+t⁻¹*M a := by
    have he : Q l=rankThreeRotationHeat hn (Real.toNNReal (l-a)) (Q a) := by
      funext x
      unfold Q
      rw [← rankThreeRotationHeat_semigroup hn _ _ hY,← Real.toNNReal_add ha.1 (sub_nonneg.mpr ha.2)]
      rw [show a+(l-a)=l by ring]
    have hh := pow_le_pow_left₀ (rankThreeRoundH1_nonneg t _)
      (rankThreeRoundH1_heat_contract hn (hQ a) ht.le (sub_nonneg.mpr ha.2)) 2
    rw [← he] at hh
    change E≤rankThreeRoundH1 t (Q a)^2 at hh
    rw [phase_rankThreeRoundH1_sq ht] at hh
    simpa only [J,M,rankThreeJet_normSq] using hh
  have hInt := intervalIntegral.integral_mono_on hl.le (intervalIntegrable_const (μ:=volume))
    ((hJc.add (hMc.const_mul t⁻¹)).intervalIntegrable 0 l) hAnt
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hInt
  change l*E≤∫ a in 0..l,J a+t⁻¹*M a at hInt
  rw [intervalIntegral.integral_add (hJc.intervalIntegrable 0 l)
    ((hMc.const_mul t⁻¹).intervalIntegrable 0 l),intervalIntegral.integral_const_mul] at hInt
  have hD : M 0-M l=2*(∫ a in 0..l,J a) := by
    have hM0 : M 0=∫ x,‖Y x‖^2 ∂round n := by unfold M;rw [h0]
    rw [hM0]
    exact rankThreeHeat_energy_dissipation hn hY hl.le
  have hMb := intervalIntegral.integral_mono_on hl.le (hMc.intervalIntegrable 0 l)
    (intervalIntegrable_const (μ:=volume)) (fun a ha=>rankThreeHeat_normSq_mono hn hY
      (s:=0) (t:=a) (by norm_num) ha.1)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hMb
  change (∫ a in 0..l,M a)≤l*M 0 at hMb
  have hMl : 0≤M l := integral_nonneg fun _=>sq_nonneg _
  have hM0 : M 0=∫ x,‖Y x‖^2 ∂round n := by unfold M;rw [h0]
  have hh := mul_le_mul_of_nonneg_left hMb (inv_nonneg.mpr ht.le)
  change l*E≤_
  rw [← hM0]
  calc
    _ ≤ (∫ a in 0..l,J a)+t⁻¹*(∫ a in 0..l,M a) := hInt
    _ ≤ M 0/2+t⁻¹*(l*M 0) := add_le_add (by linarith only [hD,hMl]) hh
    _ = _ := by ring

end YauGap.Recovery
