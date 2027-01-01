module
public import Gap.Geometry.CurlAdjointVolume
public import Gap.Selection.RankThreeContract
public import Gap.Selection.RankThreeScaledJetSpace
public import Gap.Selection.WeakHeatDifference
public import Gap.Geometry.CommonRankThreeTrace

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff Topology
set_option maxHeartbeats 2500000
variable {n : ℕ}

theorem phase_rankThreeRoundH1_sq {t : ℝ} (ht : 0<t) (Y : Amb n→RankThree n) :
    rankThreeRoundH1 t Y^2=(∫ x,‖rankThreeJet Y x‖^2 ∂round n)+
      t⁻¹*(∫ x,‖Y x‖^2 ∂round n) := by
  unfold rankThreeRoundH1
  exact Real.sq_sqrt (add_nonneg (integral_nonneg (fun _=>sq_nonneg _))
    (mul_nonneg (inv_nonneg.mpr ht.le) (integral_nonneg fun _=>sq_nonneg _)))

theorem phase_rankThreeJet_sub {U V : Amb n→RankThree n} (hU : ContDiff ℝ ∞ U)
    (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    rankThreeJet (U-V) x=rankThreeJet U x-rankThreeJet V x := by
  apply (WithLp.equiv 2 _).injective
  funext p
  change Real.sqrt (1/(2*(n:ℝ))) • rankThreeLieDerivative (coordinateKilling p) (U-V) x=_
  have hneg : ContDiff ℝ ∞ ((-1:ℝ) • V) := by
    change ContDiff ℝ ∞ (fun x=> (-1:ℝ) • V x)
    exact hV.const_smul _
  rw [sub_eq_add_neg,← neg_one_smul ℝ V,
    rankThreeLieDerivative_add_fields (coordinateKilling p) (V:=U) (W:=(-1:ℝ)•V) hU hneg x,
    rankThreeLieDerivative_smul_field _ _ hV]
  change _ = Real.sqrt (1/(2*(n:ℝ))) • rankThreeLieDerivative (coordinateKilling p) U x -
    Real.sqrt (1/(2*(n:ℝ))) • rankThreeLieDerivative (coordinateKilling p) V x
  rw [neg_one_smul,← sub_eq_add_neg,smul_sub]

/-- The actual rotation-heat displacement of a full rank-three test.
The scaled derivative norm at εt is controlled by its original t-norm
with one absolute constant, as required in P25. -/
theorem phase_rankThree_heat_difference_hOne (hn : 0<n)
    {Y : Amb n→RankThree n} (hY : ContDiff ℝ ∞ Y)
    {t l : ℝ} (ht : 0<t) (hl : 0<l) :
    rankThreeRoundH1 l (Y-rankThreeRotationHeat hn l.toNNReal Y)^2≤6*rankThreeRoundH1 t Y^2 := by
  let Q (a : ℝ) := rankThreeRotationHeat hn a.toNNReal Y
  let M (a : ℝ) := ∫ x,‖Q a x‖^2 ∂round n
  let E := rankThreeRoundH1 t Y^2
  have hQ (a : ℝ) : ContDiff ℝ ∞ (Q a) := rankThreeRotationHeat_contDiff hn _ hY
  have h0 : Q 0=Y := by simp [Q,Real.toNNReal_zero,rankThreeRotationHeat_zero]
  have hJet (a : ℝ) (ha : 0≤a) : (∫ x,‖rankThreeJet (Q a) x‖^2 ∂round n)≤E := by
    have hh := pow_le_pow_left₀ (rankThreeRoundH1_nonneg t _)
      (rankThreeRoundH1_heat_contract hn hY ht.le ha) 2
    rw [phase_rankThreeRoundH1_sq ht] at hh
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr ht.le)
      (integral_nonneg fun _=>sq_nonneg _))) hh
  have hPair : roundRankThreePair n Y (Q l)=M (l/2) := by
    have he : Q l = rankThreeRotationHeat hn (Real.toNNReal (l/2)) (Q (l/2)) := by
      funext x
      unfold Q
      rw [← rankThreeRotationHeat_semigroup hn _ _ hY,← Real.toNNReal_add (half_pos hl).le (half_pos hl).le]
      rw [show l/2+l/2=l by ring]
    rw [he,roundRankThreePair_heat_selfAdjoint hn _ hY (hQ _)]
    unfold M roundRankThreePair
    change (∫ x,⟪Q (l/2) x,Q (l/2) x⟫_ℝ ∂round n)=_
    simp only [real_inner_self_eq_norm_sq]
  have hMq := rankThreeHeat_normSq_mono hn hY (s:=l/2) (t:=l) (by positivity) (by linarith only [hl])
  have hMq0 := rankThreeHeat_normSq_mono hn hY (s:=0) (t:=l/2) (by norm_num) (by positivity)
  change M l≤M (l/2) at hMq
  change M (l/2)≤M 0 at hMq0
  have hD : M 0-M (l/2)=2*(∫ a in 0..(l/2),∫ x,rankThreeLieEnergy (Q a) x ∂round n) := by
    have hz : M 0=∫ x,‖Y x‖^2 ∂round n := by unfold M; rw [h0]
    rw [hz]
    exact rankThreeHeat_energy_dissipation hn hY (t:=l/2) (by positivity)
  have hB : (∫ a in 0..(l/2),∫ x,rankThreeLieEnergy (Q a) x ∂round n)≤(l/2)*E := by
    have hc : Continuous (fun a : ℝ=>∫ x,rankThreeLieEnergy (Q a) x ∂round n) := by
      apply (Smoothing.round_param n).continuous_integral
      change Continuous (fun z : ℝ×Amb n=>rankThreeLieEnergy (Q z.1) z.2)
      unfold rankThreeLieEnergy
      exact (continuous_finsetSum _ fun i _=>continuous_finsetSum _ fun j _=>
        ((rankThreeLieDerivative_heat_joint_continuous hn (coordinateKilling (i,j)) hY).norm.pow 2)).const_mul _
    have hm := intervalIntegral.integral_mono_on (by positivity : 0≤l/2)
      (hc.intervalIntegrable 0 (l/2)) (intervalIntegrable_const (μ:=volume))
      (fun a ha=>by simpa only [← rankThreeJet_normSq] using hJet a ha.1)
    rwa [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hm
  have hM : (∫ x,‖(Y-Q l) x‖^2 ∂round n)≤2*l*E := by
    have hYI : Integrable (fun x=>‖Y x‖^2) (round n) := round_integrable_of_continuous (hY.continuous.norm.pow 2)
    have hQI : Integrable (fun x=>‖Q l x‖^2) (round n) := round_integrable_of_continuous ((hQ l).continuous.norm.pow 2)
    have hPairI : Integrable (fun x=>⟪Y x,Q l x⟫_ℝ) (round n) :=
      round_integrable_of_continuous (hY.continuous.inner (hQ l).continuous)
    have hEq : (∫ x,‖(Y-Q l) x‖^2 ∂round n)=M 0+M l-2*M (l/2) := by
      simp only [Pi.sub_apply,norm_sub_sq_real]
      have he (x : Amb n) : ‖Y x‖^2-2*⟪Y x,Q l x⟫_ℝ+‖Q l x‖^2=
        (‖Y x‖^2+‖Q l x‖^2)-2*⟪Y x,Q l x⟫_ℝ := by ring
      simp only [he]
      change (∫ x,((fun x=>‖Y x‖^2)+(fun x=>‖Q l x‖^2)) x-2*⟪Y x,Q l x⟫_ℝ ∂round n)=_
      rw [integral_sub (hYI.add hQI) (hPairI.const_mul 2)]
      change (∫ x,‖Y x‖^2+‖Q l x‖^2 ∂round n)-
        (∫ x,2*⟪Y x,Q l x⟫_ℝ ∂round n)=_
      rw [integral_add hYI hQI,integral_const_mul]
      change (∫ x,‖Y x‖^2 ∂round n)+M l-2*roundRankThreePair n Y (Q l)=_
      rw [hPair]
      unfold M
      rw [h0]
    rw [hEq]
    linarith only [hMq,hD,hB,mul_nonneg hl.le (sq_nonneg (rankThreeRoundH1 t Y))]
  have hJ : (∫ x,‖rankThreeJet (Y-Q l) x‖^2 ∂round n)≤4*E := by
    have hYJ : Integrable (fun x=>‖rankThreeJet Y x‖^2) (round n) := round_integrable_of_continuous ((rankThreeJet_continuous hY).norm.pow 2)
    have hQJ : Integrable (fun x=>‖rankThreeJet (Q l) x‖^2) (round n) := round_integrable_of_continuous ((rankThreeJet_continuous (hQ l)).norm.pow 2)
    have hDJ : Integrable (fun x=>‖rankThreeJet (Y-Q l) x‖^2) (round n) := round_integrable_of_continuous ((rankThreeJet_continuous (hY.sub (hQ l))).norm.pow 2)
    have hBound := integral_mono hDJ ((hYJ.add hQJ).const_mul 2) fun x=>by
      change ‖rankThreeJet (Y-Q l) x‖^2≤2*(‖rankThreeJet Y x‖^2+‖rankThreeJet (Q l) x‖^2)
      rw [phase_rankThreeJet_sub hY (hQ l)]
      exact norm_sub_sq_le_two _ _
    change (∫ x,‖rankThreeJet (Y-Q l) x‖^2 ∂round n)≤
      (∫ x,2*(‖rankThreeJet Y x‖^2+‖rankThreeJet (Q l) x‖^2) ∂round n) at hBound
    rw [integral_const_mul,integral_add hYJ hQJ] at hBound
    have hYb := hJet 0 (by norm_num)
    rw [h0] at hYb
    have hQb := hJet l hl.le
    linarith only [hBound,hYb,hQb]
  rw [phase_rankThreeRoundH1_sq hl]
  have hMass := mul_le_mul_of_nonneg_left hM (inv_nonneg.mpr hl.le)
  rw [show l⁻¹*(2*l*E)=2*E by field_simp [hl.ne']] at hMass
  linarith only [hMass,hJ]

end YauGap.Recovery
