module
public import R532.ActualTimeFamily
public import R532.ActualUniformDistribution
public import R532.ActualDyadicCriticalCount

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def actualTimeThreshold (k:ℕ):ℝ:=(1/2:ℝ)^(k+3)

def actualTimeDelta (e:ℝ)(k:ℕ):ℝ:=(actualTimeThreshold k)^e⁻¹

theorem actualTimeThreshold_pos (k:ℕ):0<actualTimeThreshold k:=by unfold actualTimeThreshold;positivity

theorem actualTimeThreshold_le (k:ℕ):actualTimeThreshold k≤1/8:=by
  unfold actualTimeThreshold
  rw [pow_add,show (1/2:ℝ)^3=1/8 by norm_num]
  exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

theorem actualTimeDelta_pos (e:ℝ)(k:ℕ):0<actualTimeDelta e k:=
  Real.rpow_pos_of_pos (actualTimeThreshold_pos k) _

theorem actualTimeDelta_lt {e:ℝ}(he:0<e)(he1:e<1)(k:ℕ):actualTimeDelta e k<1/8:=by
  refine lt_of_lt_of_le (Real.rpow_lt_self_of_lt_one (actualTimeThreshold_pos k) ?_ ?_) (actualTimeThreshold_le k)
  · exact (actualTimeThreshold_le k).trans_lt (by norm_num)
  · exact (one_lt_inv₀ he).2 he1

theorem actualTimeDelta_pow {e:ℝ}(he:0<e)(k:ℕ):(actualTimeDelta e k)^e=actualTimeThreshold k:=by
  unfold actualTimeDelta
  exact Real.rpow_inv_rpow (actualTimeThreshold_pos k).le he.ne'

theorem actualTimeThreshold_log (k:ℕ):Real.log (actualTimeThreshold k)=-((k:ℝ)+3)*Real.log 2:=by
  unfold actualTimeThreshold
  rw [Real.log_pow,Real.log_div (by norm_num) (by norm_num),Real.log_one]
  push_cast
  ring

theorem actualTimeDelta_log {e:ℝ}(he:0<e)(k:ℕ):
    1+Real.log (1/actualTimeDelta e k)=1+((k:ℝ)+3)*Real.log 2/e:=by
  unfold actualTimeDelta
  rw [Real.log_div one_ne_zero (Real.rpow_pos_of_pos (actualTimeThreshold_pos k) _).ne',
    Real.log_one,Real.log_rpow (actualTimeThreshold_pos k),actualTimeThreshold_log]
  ring

theorem actualTimeDelta_log_bound {e:ℝ}(he:0<e)(k:ℕ):
    (1+Real.log (1/actualTimeDelta e k))^2 ≤
      (1+3*Real.log 2/e)^2*((k:ℝ)+1)^2:=by
  rw [actualTimeDelta_log he]
  have hR:0≤Real.log 2/e:=div_nonneg (Real.log_nonneg (by norm_num)) he.le
  rw [←mul_pow]
  apply pow_le_pow_left₀
  · positivity
  · have hk:0≤(k:ℝ):=Nat.cast_nonneg _
    have ha:0≤(k:ℝ)*(Real.log 2/e):=mul_nonneg hk hR
    calc
      1+((k:ℝ)+3)*Real.log 2/e=1+((k:ℝ)+3)*(Real.log 2/e):=by ring
      _≤(1+3*(Real.log 2/e))*((k:ℝ)+1):=by nlinarith
      _=_:=by ring

namespace ActualTimeFamily

def badConstant (F:ActualTimeFamily):ℝ:=6/F.e+1

def deletionConstant (F:ActualTimeFamily):ℝ:=
  actualDeletionBudget F.c F.C F.lam*(1+3*Real.log 2/F.e)^2

theorem badConstant_nonneg (F:ActualTimeFamily):0≤F.badConstant:=by unfold badConstant;have h:=F.e_pos; positivity

theorem deletionConstant_nonneg (F:ActualTimeFamily):0≤F.deletionConstant:=
  mul_nonneg (actualDeletionBudget_nonneg F.hc F.hC F.hLam) (sq_nonneg _)

theorem actual_bad_family (F:ActualTimeFamily){L:ℝ}(hL:0<L):
    ∃bad:ℕ→Finset ℕ,
      (∀k j,j∉bad k→(actualCriticalScale L j)^F.e≤actualTimeThreshold k)∧
      ∀k,((bad k).card:ℝ)≤F.badConstant*((k:ℝ)+1):=by
  have h(k:ℕ):=actualCriticalScale_count hL F.e_pos (actualTimeThreshold_pos k)
    ((actualTimeThreshold_le k).trans (by norm_num))
  choose bad hbad hcard using h
  refine ⟨bad,fun k j hj=>le_of_not_gt fun H=>hj ((hbad k j).2 H),?_⟩
  intro k
  refine (hcard k).trans ?_
  rw [actualTimeThreshold_log]
  have h2:Real.log 2≠0:=(Real.log_pos (by norm_num)).ne'
  have he:=F.e_pos
  have hEq:2*(-(-((k:ℝ)+3)*Real.log 2))/(F.e*Real.log 2)+1=2*((k:ℝ)+3)/F.e+1:=by
    field_simp [he.ne',h2]
  rw [hEq,badConstant]
  apply (mul_le_mul_iff_right₀ he).mp
  have hk:0≤(k:ℝ):=Nat.cast_nonneg _
  field_simp [he.ne']
  nlinarith

theorem actual_weight_family (F:ActualTimeFamily) (E:Set ℝ)(hE:MeasurableSet E)
    (hV0:volume E≠0)(hV:volume E≠⊤)(h:ℝ→ℂ)(hh:ActualSupportedTest E h):
    let L:ℝ:=(volume E).toReal
    let u:ActualL2:=(actualSupportedTest_memLp hh hE hV).toLp h
    ∃w:ℕ→ℕ→ℝ,(∀k j,0≤w k j)∧
      (∀s:Finset ℕ,∀k,(∑j∈s,w k j)≤F.deletionConstant*((k:ℝ)+1)^2)∧
      ∀k j,F.normalized u L j≤actualTimeThreshold k+(actualCriticalScale L j)^F.e+(w k j)^F.v:=by
  intro L u
  have hL:0<L:=ENNReal.toReal_pos hV0 hV
  have hδ(k):=actualTimeDelta_pos F.e k
  have hδ1(k):=actualTimeDelta_lt F.e_pos F.e_lt_one k
  have hExist(k):=actual_lemma4_1_fixed F.hc F.hC F.hLam E hE hV0 hV F.T F.hT F.a F.ha
    F.hStep (actualTimeDelta F.e k) (hδ k) (hδ1 k)
  choose S hS hSE hMass hRow using hExist
  let w:ℕ→ℕ→ℝ:=fun k j=>(volume (S k j)).toReal/L
  refine ⟨w,fun k j=>div_nonneg ENNReal.toReal_nonneg hL.le,?_,?_⟩
  · intro s k
    have hFin(j):volume (S k j)≠⊤:=ne_top_of_le_ne_top hV (measure_mono (hSE k j))
    have hSum:=le_trans (ENNReal.sum_le_tsum (s:=s) (f:=fun j=>volume (S k j))) (hMass k)
    have hC:0≤actualDeletionBudget F.c F.C F.lam:=actualDeletionBudget_nonneg F.hc F.hC F.hLam
    have hm:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hSum
    rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_sum (fun j _=>hFin j)] at hm
    change (∑ j∈s,(volume (S k j)).toReal/L)≤_
    rw [←Finset.sum_div]
    apply (div_le_iff₀ hL).2
    refine hm.trans ?_
    exact mul_le_mul_of_nonneg_right (by
      unfold deletionConstant
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (actualTimeDelta_log_bound F.e_pos k) hC) hL.le
  · intro k j
    have H:=F.normalized_deletion E hE hV0 hV h hh (hδ k) (hδ1 k) (S k) (hS k) (hSE k) (hRow k) j
    rw [actualTimeDelta_pow F.e_pos] at H
    exact H

def distributionConstant (F:ActualTimeFamily):ℝ:=
  F.badConstant+F.deletionConstant/(1/4:ℝ)^F.v⁻¹

def summationConstant (F:ActualTimeFamily):ℝ:=
  ∑'k:ℕ,F.distributionConstant*((k:ℝ)+1)^2*((1/2:ℝ)^(F.p-F.v⁻¹))^k

theorem distributionConstant_nonneg (F:ActualTimeFamily):0≤F.distributionConstant:=by
  unfold distributionConstant
  exact add_nonneg F.badConstant_nonneg (div_nonneg F.deletionConstant_nonneg (Real.rpow_nonneg (by norm_num) _))

theorem summationConstant_nonneg (F:ActualTimeFamily):0≤F.summationConstant:=by
  unfold summationConstant
  exact tsum_nonneg fun k=>mul_nonneg (mul_nonneg F.distributionConstant_nonneg (sq_nonneg _)) (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)

theorem actual_normalized_summation (F:ActualTimeFamily)(hpq:F.v⁻¹<F.p)
    (E:Set ℝ)(hE:MeasurableSet E)(hV0:volume E≠0)(hV:volume E≠⊤)(h:ℝ→ℂ)(hh:ActualSupportedTest E h):
    let L:ℝ:=(volume E).toReal
    let u:ActualL2:=(actualSupportedTest_memLp hh hE hV).toLp h
    Summable (fun j=>(F.normalized u L j)^F.p)∧
    (∑'j,(F.normalized u L j)^F.p)≤F.summationConstant:=by
  intro L u
  have hL:0<L:=ENNReal.toReal_pos hV0 hV
  obtain ⟨bad,hbad,hCard⟩:=F.actual_bad_family hL
  obtain ⟨w,hw,hmass,hW⟩:=F.actual_weight_family E hE hV0 hV h hh
  have hoff(k j)(hj:j∉bad k):F.normalized u L j≤(1/2:ℝ)^(k+1)/2+(w k j)^(F.v⁻¹)⁻¹:=by
    rw [inv_inv]
    refine (hW k j).trans ?_
    have hb:=hbad k j hj
    have hz:actualTimeThreshold k+actualTimeThreshold k=(1/2:ℝ)^(k+1)/2:=by
      unfold actualTimeThreshold
      rw [show k+3=(k+1)+2 by omega,pow_add]
      ring
    linarith only [hz,hb]
  have hd:=critical_distribution_exact (show 0<(1/2:ℝ) by norm_num) (by norm_num)
    (inv_pos.mpr F.v_pos) F.deletionConstant_nonneg F.badConstant_nonneg hCard hw hmass hoff
  have hD:∀(s:Finset ℕ) (k:ℕ),((s.filter fun j=>(1/2:ℝ)^(k+1)<F.normalized u L j).card:ℝ)
      ≤F.distributionConstant*((k:ℝ)+1)^2*((1/2:ℝ)^(-F.v⁻¹))^k:=by
    intro s k
    simpa only [distributionConstant,show (1/2:ℝ)/2=1/4 by norm_num] using hd s k
  obtain ⟨hz,hfin⟩:=F.normalized_full E hE hV0 hV h hh
  exact ⟨critical_summation_of_distribution (r:=1/2) (by norm_num) (by norm_num) (inv_pos.mpr F.v_pos) hpq
      F.distributionConstant_nonneg (fun j=>(hz j).1) (fun j=>(hz j).2) hD,
    critical_summation_uniform_bound (r:=1/2) (by norm_num) (by norm_num) (inv_pos.mpr F.v_pos) hpq
      F.distributionConstant_nonneg (fun j=>(hz j).1) (fun j=>(hz j).2) hD⟩

end ActualTimeFamily
end
end R532
