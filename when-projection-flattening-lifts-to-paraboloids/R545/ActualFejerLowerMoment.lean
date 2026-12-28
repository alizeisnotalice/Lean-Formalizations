module
public import R545.ActualFejerMixturePeaks
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 8000000

def actualOpenRealMoment {d:ℕ}(μ:Measure (EVec d))(p R:ℝ):ℝ:=
  ∫ξ in ball 0 R,‖fourierMeasure μ ξ‖^p

theorem actual_realMoment_integrable {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    {p:ℝ}(hp:0≤p)(c:EVec d)(r:ℝ):
    IntegrableOn (fun ξ=>‖fourierMeasure μ ξ‖^p) (closedBall c r):=by
  letI:IsFiniteMeasure (volume.restrict (closedBall c r)):=⟨by
    rw[Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact measure_closedBall_lt_top⟩
  apply (integrable_const (1:ℝ)).mono
  · have hf:Continuous (fourierMeasure μ):=continuous_charFun.comp (by fun_prop)
    exact (hf.norm.rpow_const (fun _=>Or.inr hp)).aestronglyMeasurable
  · filter_upwards with ξ
    rw[Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),norm_one]
    exact Real.rpow_le_one (norm_nonneg _) ((norm_charFun_le _).trans_eq (by simp)) hp

theorem actual_vertical_norm {d:ℕ}(t:ℝ):‖graphAppend (0:EVec d) t‖=|t|:=by
  apply le_antisymm
  · apply (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw[graphAppend_norm_sq,norm_zero,zero_pow (by norm_num:2≠0),zero_add,sq_abs]
  · exact graphAppend_height_le _ _

def actualUnitBallVolume (d:ℕ):ℝ:= Real.sqrt Real.pi ^ d / Real.Gamma ((d:ℝ)/2+1)

theorem actualUnitBallVolume_pos (d:ℕ):0<actualUnitBallVolume d:=by
  unfold actualUnitBallVolume
  exact div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) _) (Real.Gamma_pos_of_pos (by positivity))

theorem actual_closedBall_volume_real {d:ℕ}(c:EVec (d+1)){r:ℝ}(hr:0≤r):
    (volume (closedBall c r)).toReal=actualUnitBallVolume (d+1)*r^(d+1):=by
  rw[EuclideanSpace.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr]
  simp only[Fintype.card_fin]
  have hh:0≤Real.sqrt Real.pi ^ (d+1) / Real.Gamma (((d+1:ℕ):ℝ)/2+1) :=
    (actualUnitBallVolume_pos (d+1)).le
  rw[ENNReal.toReal_ofReal hh]
  unfold actualUnitBallVolume
  ring

/-- A finite family of separated genuine vertical Fourier peaks of a compact
law forces a lower bound on the full-dimensional open-ball moment. -/
theorem actual_separated_vertical_peak_moment {d:ℕ}(μ:Measure (EVec (d+1)))[IsProbabilityMeasure μ]
    (hSupp:∀ᵐx∂μ,‖x‖≤6){M:ℕ}(hM:4≤M){N w:ℝ}(hN:1≤N)(hw:0<w)(hw1:w≤1)
    (hPeak:∀l:ℕ,1≤l→2*l≤M→w/16≤(fourierMeasure μ (graphAppend 0 (N*l))).re)
    {p:ℝ}(hp:0<p):
    (actualUnitBallVolume (d+1)/4)*((768*Real.pi)⁻¹)^(d+1)*(1/32:ℝ)^p*
      (M:ℝ)*w^((d+1:ℝ)+p)≤actualOpenRealMoment μ p (2*N*M):=by
  let r:ℝ:=w/(768*Real.pi)
  let k:ℕ:=M/2
  let c(i:Fin k):EVec (d+1):=graphAppend 0 (N*(i.val+1:ℕ))
  let S(i:Fin k):Set (EVec (d+1)):=closedBall (c i) r
  have hr:0<r:=by dsimp[r];positivity
  have hr4:r<1/4:=by
    dsimp[r]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [Real.pi_gt_three]
  have hk:0<k:=by dsimp[k];omega
  have hiM(i:Fin k):2*(i.val+1)≤M:=by have h:=i.isLt;dsimp[k] at h;omega
  have hsep:Pairwise (fun i j=>Disjoint (S i) (S j)):=by
    intro i j hij
    apply closedBall_disjoint_closedBall
    change r+r<dist (c i) (c j)
    have hdist:dist (c i) (c j)=N*|(i.val:ℝ)-(j.val:ℝ)|:=by
      rw[dist_eq_norm]
      dsimp only[c]
      rw[graphAppend_sub,sub_self,actual_vertical_norm,
        show N*(i.val+1:ℕ)-N*(j.val+1:ℕ)=N*((i.val:ℝ)-(j.val:ℝ)) by push_cast;ring,
        abs_mul,abs_of_nonneg (by linarith:N≥0)]
    rw[hdist]
    have hnat:i.val≠j.val:=fun h=>hij (Fin.ext h)
    have h1:1≤|(i.val:ℝ)-(j.val:ℝ)|:=by
      rcases lt_or_gt_of_ne hnat with h|h
      · rw[abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h.le))]
        have h':(i.val:ℝ)+1≤(j.val:ℝ):=by exact_mod_cast Nat.succ_le_of_lt h
        linarith
      · rw[abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))]
        have h':(j.val:ℝ)+1≤(i.val:ℝ):=by exact_mod_cast Nat.succ_le_of_lt h
        linarith
    nlinarith [mul_le_mul hN h1 (by norm_num) (by linarith)]
  have hSub:⋃i,S i⊆ball 0 (2*N*M):=by
    intro ξ hξ
    obtain ⟨i,hi⟩:=mem_iUnion.mp hξ
    change dist ξ (c i)≤r at hi
    have hc:‖c i‖≤N*M:=by
      dsimp only[c]
      rw[actual_vertical_norm,abs_of_nonneg (by positivity)]
      gcongr
      exact_mod_cast (show i.val+1≤M from by have h:=hiM i;omega)
    have hnorm:‖ξ‖≤r+‖c i‖:=by
      have hh:=dist_triangle ξ (c i) 0
      rw[dist_zero_right,dist_zero_right] at hh
      exact hh.trans (add_le_add hi le_rfl)
    have hNM:4≤N*(M:ℝ):=by
      have hM':4≤(M:ℝ):=by exact_mod_cast hM
      nlinarith [mul_le_mul hN hM' (by norm_num) (by linarith)]
    rw[mem_ball,dist_zero_right]
    linarith
  have hEach(i:Fin k)(ξ:EVec (d+1))(hξ:ξ∈S i):w/32≤‖fourierMeasure μ ξ‖:=by
    have ha:=hPeak (i.val+1) (by omega) (hiM i)
    have hb:=actual_fourierMeasure_compact_lipschitz μ (B:=6) (by norm_num) hSupp (c i) ξ
    have hd:‖c i-ξ‖≤r:=by rw[←dist_eq_norm,dist_comm];exact hξ
    have hc0:w/16≤‖fourierMeasure μ (c i)‖:=ha.trans (Complex.re_le_norm _)
    have htri:=norm_sub_le (fourierMeasure μ (c i)-fourierMeasure μ ξ) (-fourierMeasure μ ξ)
    rw[sub_neg_eq_add,sub_add_cancel,norm_neg] at htri
    have hh:4*Real.pi*6*‖c i-ξ‖≤w/32:=by
      calc
        _≤4*Real.pi*6*r:=by gcongr
        _=w/32:=by dsimp[r];field_simp [Real.pi_ne_zero];ring
    linarith
  let f:=fun ξ:EVec (d+1)=>‖fourierMeasure μ ξ‖^p
  have hI:IntegrableOn f (ball 0 (2*N*M)) :=
    (actual_realMoment_integrable μ hp.le 0 _).mono_set ball_subset_closedBall
  have hLower(i:Fin k):actualUnitBallVolume (d+1)*r^(d+1)*(w/32)^p≤∫ξ in S i,f ξ:=by
    have hS:MeasurableSet (S i):=measurableSet_closedBall
    have hFin:IsFiniteMeasure (volume.restrict (S i)):=⟨by
      rw[Measure.restrict_apply MeasurableSet.univ,univ_inter];exact measure_closedBall_lt_top⟩
    have hmono:∫ξ in S i,(w/32)^p≤∫ξ in S i,f ξ:=by
      letI:=hFin
      apply integral_mono_ae (integrable_const _) (actual_realMoment_integrable μ hp.le (c i) r)
      filter_upwards[ae_restrict_mem (μ:=volume) hS] with ξ hξ
      exact Real.rpow_le_rpow (by positivity) (hEach i ξ hξ) hp.le
    rw[setIntegral_const,smul_eq_mul,Measure.real,actual_closedBall_volume_real (c i) hr.le] at hmono
    exact hmono
  have hUnion:∫ξ in ⋃i,S i,f ξ=∑i:Fin k,∫ξ in S i,f ξ:=
    integral_iUnion_fintype (fun i=>measurableSet_closedBall) hsep
      (fun i=>actual_realMoment_integrable μ hp.le (c i) r)
  have hSum:(k:ℝ)*(actualUnitBallVolume (d+1)*r^(d+1)*(w/32)^p)≤actualOpenRealMoment μ p (2*N*M):=by
    calc
      _=∑_:Fin k,actualUnitBallVolume (d+1)*r^(d+1)*(w/32)^p:=by simp
      _≤∑i:Fin k,∫ξ in S i,f ξ:=Finset.sum_le_sum fun i _=>hLower i
      _=∫ξ in ⋃i,S i,f ξ:=hUnion.symm
      _≤_:=setIntegral_mono_set hI (Eventually.of_forall fun ξ=>Real.rpow_nonneg (norm_nonneg _) _) (Eventually.of_forall hSub)
  have hk4:(M:ℝ)/4≤k:=by
    have h: M≤4*k:=by dsimp[k];omega
    exact (div_le_iff₀ (by norm_num)).2 (by exact_mod_cast (show M≤k*4 from by omega))
  refine le_trans ?_ hSum
  calc
    _=(M:ℝ)/4*(actualUnitBallVolume (d+1)*r^(d+1)*(w/32)^p):=by
      dsimp[r]
      rw[div_pow,inv_pow,Real.div_rpow hw.le (by norm_num),Real.rpow_add hw,
        show (d:ℝ)+1=((d+1:ℕ):ℝ) by push_cast;ring,Real.rpow_natCast,
        Real.div_rpow (by norm_num:0≤(1:ℝ)) (by norm_num:0≤(32:ℝ)),Real.one_rpow]
      ring
    _≤_:=mul_le_mul_of_nonneg_right hk4 (by have hV:=actualUnitBallVolume_pos (d+1);positivity)

end
end R545.Actual
