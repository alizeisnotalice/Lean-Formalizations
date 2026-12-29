module
public import R532.ActualOtherEdgeTimeSplit
public import R532.ActualOtherEdgeScale
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def otherEdgeLevel (h:ℝ→ℂ)(k:ℤ):Set ℝ:={x|(2:ℝ)^((k:ℝ)-1)≤‖h x‖ ∧ ‖h x‖<(2:ℝ)^(k:ℝ)}
def otherEdgeLevelPiece (h:ℝ→ℂ)(k:ℤ):ℝ→ℂ:=
  (otherEdgeLevel h k).indicator (fun x=>(((2:ℝ)^(k:ℝ))⁻¹:ℝ)•h x)
def otherEdgeLevelTruncation (h:ℝ→ℂ)(K:Finset ℤ)(x:ℝ):ℂ:=
  ∑k∈K,((2:ℝ)^(k:ℝ):ℝ)•otherEdgeLevelPiece h k x

theorem otherEdgeLevel_measurable {h:ℝ→ℂ}(hh:Measurable h)(k:ℤ):MeasurableSet (otherEdgeLevel h k):=
  (measurableSet_le measurable_const hh.norm).inter (measurableSet_lt hh.norm measurable_const)

theorem otherEdgeLevel_disjoint (h:ℝ→ℂ)(K:Finset ℤ):((K:Set ℤ).PairwiseDisjoint (otherEdgeLevel h)):=by
  intro i hi j hj hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hx':(2:ℝ)^((i:ℝ)-1)≤‖h x‖∧‖h x‖<(2:ℝ)^(i:ℝ):=hx
  have hy':(2:ℝ)^((j:ℝ)-1)≤‖h x‖∧‖h x‖<(2:ℝ)^(j:ℝ):=hy
  rcases lt_or_gt_of_ne hne with hij|hji
  · have H:(2:ℝ)^(i:ℝ)≤2^((j:ℝ)-1):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast (show i ≤ j-1 by omega))
    linarith
  · have H:(2:ℝ)^(j:ℝ)≤2^((i:ℝ)-1):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast (show j ≤ i-1 by omega))
    linarith

theorem otherEdgeLevelPiece_measurable {h:ℝ→ℂ}(hh:Measurable h)(k:ℤ):Measurable (otherEdgeLevelPiece h k):=
  by
    unfold otherEdgeLevelPiece
    simp_rw[Complex.real_smul]
    exact (hh.const_mul _).indicator (otherEdgeLevel_measurable hh k)

theorem otherEdgeLevelPiece_integrable {h:ℝ→ℂ}(hh:Measurable h)(hI:Integrable h)(k:ℤ):Integrable (otherEdgeLevelPiece h k):=
  by
    unfold otherEdgeLevelPiece
    simp_rw[Complex.real_smul]
    exact (hI.const_mul _).indicator (otherEdgeLevel_measurable hh k)

theorem otherEdgeLevelPiece_bound (h:ℝ→ℂ)(k:ℤ)(x:ℝ):‖otherEdgeLevelPiece h k x‖≤1:=by
  unfold otherEdgeLevelPiece
  by_cases hx:x∈otherEdgeLevel h k
  · rw[indicator_of_mem hx,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hx.2.le (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  · rw[indicator_of_notMem hx,norm_zero];norm_num

theorem otherEdgeLevelPiece_exact (h:ℝ→ℂ)(k:ℤ)(x:ℝ):((2:ℝ)^(k:ℝ):ℝ)•otherEdgeLevelPiece h k x=(otherEdgeLevel h k).indicator h x:=by
  unfold otherEdgeLevelPiece
  by_cases hx:x∈otherEdgeLevel h k
  · rw[indicator_of_mem hx,indicator_of_mem hx,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
  · rw[indicator_of_notMem hx,indicator_of_notMem hx,smul_zero]

theorem otherEdgeLevel_finite {h:ℝ→ℂ}(hh:Measurable h)(hI:Integrable h)(k:ℤ):volume (otherEdgeLevel h k)≠⊤:=by
  let A:=otherEdgeLevel h k
  have hA:MeasurableSet A:=otherEdgeLevel_measurable hh k
  have hB:∀x∈A,(2:ℝ)^((k:ℝ)-1)≤‖h x‖:=fun x hx=>hx.1
  have H:(ENNReal.ofReal ((2:ℝ)^((k:ℝ)-1)))*volume A≤∫⁻x,‖h x‖ₑ:=by
    calc
      _=∫⁻x in A,ENNReal.ofReal ((2:ℝ)^((k:ℝ)-1)):=by rw[lintegral_const];simp[Measure.restrict_apply_univ]
      _≤∫⁻x in A,‖h x‖ₑ:=setLIntegral_mono' hA (fun x hx=>by rw[←ofReal_norm];exact ENNReal.ofReal_le_ofReal (hB x hx))
      _≤_:=setLIntegral_le_lintegral _ _
  intro hz
  change volume A=⊤ at hz
  rw[hz,ENNReal.mul_top (by positivity)] at H
  exact hI.hasFiniteIntegral.ne (top_le_iff.mp H)

theorem otherEdgeLevel_mass_budget {q:ℝ}(hq:0<q)(h:ℝ→ℂ)(hh:Measurable h)(hI:Integrable (fun x=>‖h x‖^q))(K:Finset ℤ):
    (∑k∈K,((2:ℝ)^(k:ℝ))^q*volume.real (otherEdgeLevel h k))≤2^q*(∫x,‖h x‖^q):=by
  have hA(k:ℤ):MeasurableSet (otherEdgeLevel h k):=otherEdgeLevel_measurable hh k
  have hB(k:ℤ):∀x∈otherEdgeLevel h k,((2:ℝ)^(k:ℝ))^q≤2^q*‖h x‖^q:=by
    intro x hx
    have H:(2:ℝ)^(k:ℝ)≤2*‖h x‖:=by
      have H':(2:ℝ)^((k:ℝ)-1)≤‖h x‖:=hx.1
      rw[Real.rpow_sub (by norm_num),Real.rpow_one] at H'
      linarith
    exact (Real.rpow_le_rpow (by positivity) H hq.le).trans_eq (Real.mul_rpow (by norm_num) (norm_nonneg _))
  have hM(k:ℤ):volume (otherEdgeLevel h k)≠⊤:=by
    -- integrable q-power and strictly positive level provide finite measure
    let E:=otherEdgeLevel h k
    have hl:∀x∈E,0<(2:ℝ)^((k:ℝ)-1):=fun _ _=>by positivity
    have H:(ENNReal.ofReal (((2:ℝ)^((k:ℝ)-1))^q))*volume E≤∫⁻x,ENNReal.ofReal (‖h x‖^q):=by
      calc
        _=∫⁻x in E,ENNReal.ofReal (((2:ℝ)^((k:ℝ)-1))^q):=by rw[lintegral_const];simp[Measure.restrict_apply_univ]
        _≤∫⁻x in E,ENNReal.ofReal (‖h x‖^q):=setLIntegral_mono' (hA k) (fun x hx=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hx.1 hq.le))
        _≤_:=setLIntegral_le_lintegral _ _
    intro hz
    change volume E=⊤ at hz
    rw[hz,ENNReal.mul_top (by positivity)] at H
    have hFin:(∫⁻x,ENNReal.ofReal (‖h x‖^q))<⊤:=by
      rw[←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x=>Real.rpow_nonneg (norm_nonneg _) _)]
      exact ENNReal.ofReal_lt_top
    exact hFin.ne (top_le_iff.mp H)
  calc
    _=∑k∈K,∫x in otherEdgeLevel h k,((2:ℝ)^(k:ℝ))^q:=by
      apply Finset.sum_congr rfl
      intro k hk
      rw[integral_const];simp[Measure.restrict_apply_univ,measureReal_def,mul_comm]
    _≤∑k∈K,∫x in otherEdgeLevel h k,2^q*‖h x‖^q:=Finset.sum_le_sum fun k _=>
      setIntegral_mono_on (integrableOn_const (hM k)) (hI.const_mul _).integrableOn (hA k) (hB k)
    _=∫x in ⋃k∈K,otherEdgeLevel h k,2^q*‖h x‖^q:=by
      rw[integral_biUnion_finset K (fun k _=>hA k) (otherEdgeLevel_disjoint h K) (fun k _=>(hI.const_mul _).integrableOn)]
    _≤_:=by rw[←integral_const_mul];exact setIntegral_le_integral (hI.const_mul _) (ae_of_all _ fun _=>by positivity)
end
end R532
