module
public import R533.ActualLPRationalRows
public import R533.ActualAccumulationClassification

@[expose] public section
namespace R533.Actual
open Real Set Finset Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

def rationalLPLower (A B H N:ℕ):ℝ:=
  max 1 ((1-((H:ℝ)+1)^2/(N:ℝ)^2)*rationalLPV (fourTuple A B H) N)

def rationalLPUpper (A B H N:ℕ):ℝ:=
  min 2 (rationalLPV (fourTuple A B H) N/(1-1/(2*(N:ℝ)^2)))

theorem actual_LP_interval {A B H N:ℕ}(hn:normalizedTuple A B H)(hN:H+1<N):
    1≤rationalLPLower A B H N∧rationalLPLower A B H N≤sidonConstant (fourTuple A B H)∧
    sidonConstant (fourTuple A B H)≤rationalLPUpper A B H N∧rationalLPUpper A B H N≤2:=by
  let n:=fourTuple A B H
  have hnI:=fourTuple_injective hn.1 hn.2.1 hn.2.2.1
  have hS:1≤sidonConstant n:=sidonBound_one_le (by decide) n (sidonConstant_isLeast (by decide) n hnI).1
  have hS2:=actual_four_sidon_le_two n hnI
  obtain ⟨hL,hU⟩:=rationalLPV_bounds hn hN
  have hN':(2:ℝ)≤N:=by exact_mod_cast (show 2≤N by omega)
  have hq:0<1-1/(2*(N:ℝ)^2):=by
    apply sub_pos.mpr
    exact (div_lt_one (by positivity)).2 (by nlinarith)
  have hU':sidonConstant n≤rationalLPV n N/(1-1/(2*(N:ℝ)^2)):=
    (le_div_iff₀ hq).2 (by linarith)
  exact ⟨le_max_left _ _,max_le hS hL,le_min hS2 hU',min_le_left _ _⟩

theorem actual_LP_interval_error {A B H N:ℕ}(hn:normalizedTuple A B H)(hN:2*(H+1)≤N):
    let S:=sidonConstant (fourTuple A B H)
    let L:=rationalLPLower A B H N
    let U:=rationalLPUpper A B H N
    S-L≤(2*((H:ℝ)+1)^2+1)/(N:ℝ)^2∧U-S≤(4*((H:ℝ)+1)^2+2)/(N:ℝ)^2:=by
  let n:=fourTuple A B H
  let S:=sidonConstant n
  let V:=rationalLPV n N
  let L:=rationalLPLower A B H N
  let U:=rationalLPUpper A B H N
  let a:=((H:ℝ)+1)^2/(N:ℝ)^2
  let b:=1/(2*(N:ℝ)^2)
  let Q:=1-a
  let q:=1-b
  have hN':0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have ha:0≤a:=by unfold a;positivity
  have hb:0≤b:=by unfold b;positivity
  have hN0:2*((H:ℝ)+1)≤N:=by exact_mod_cast hN
  have hN2:2≤(N:ℝ):=by linarith[show 0≤(H:ℝ) by positivity]
  have ha4:a≤1/4:=by
    unfold a
    apply (div_le_iff₀ (by positivity)).2
    have H:=pow_le_pow_left₀ (by positivity : 0≤2*((H:ℝ)+1)) hN0 2
    nlinarith
  have hb4:b≤1/4:=by
    unfold b
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have hQ:3/4≤Q:=by unfold Q;linarith
  have hq:3/4≤q:=by unfold q;linarith
  have hQp:0<Q:=by linarith
  have hqp:0<q:=by linarith
  have hQq:1/2≤Q*q:=by nlinarith[mul_le_mul hQ hq (by norm_num : (0:ℝ)≤3/4) hQp.le]
  have hQ1:Q≤1:=by unfold Q;linarith
  have hq1:q≤1:=by unfold q;linarith
  have hS:=actual_LP_interval hn (show H+1<N by omega)
  change 1≤L∧L≤S∧S≤U∧U≤2 at hS
  have hS0:0≤S:=by linarith[hS.1,hS.2.1]
  have hS2:S≤2:=hS.2.2.1.trans hS.2.2.2
  have hV:=rationalLPV_bounds hn (show H+1<N by omega)
  change Q*V≤S∧q*S≤V at hV
  have hL:Q*V≤L:=le_max_right _ _
  have hU:U≤V/q:=min_le_right _ _
  have hL':Q*q*S≤L:=by
    calc
      _=Q*(q*S):=by ring
      _≤Q*V:=mul_le_mul_of_nonneg_left hV.2 hQp.le
      _≤L:=hL
  have hQQ:1-Q*q≤a+b:=by unfold Q q;nlinarith[mul_nonneg ha hb]
  have hQq1:Q*q≤1:=by nlinarith[mul_le_mul hQ1 hq1 hqp.le (by norm_num : (0:ℝ)≤1)]
  have hError: S-S*(Q*q)≤2*(a+b):=by
    have H:=mul_le_mul_of_nonneg_right hQQ hS0
    have HH:=mul_le_mul_of_nonneg_right hS2 (show 0≤a+b by positivity)
    nlinarith
  have hU':U≤S/(Q*q):=by
    calc
      _≤V/q:=hU
      _≤(S/Q)/q:=div_le_div_of_nonneg_right ((le_div_iff₀ hQp).2 (by linarith[hV.1])) hqp.le
      _=_:=by rw[div_div]
  constructor
  · change S-L≤_
    have hE:S-L≤2*(a+b):=by nlinarith
    have he:2*(a+b)=(2*((H:ℝ)+1)^2+1)/(N:ℝ)^2:=by unfold a b;ring
    exact hE.trans_eq he
  · change U-S≤_
    have hE:U-S≤4*(a+b):=by
      have H:U*(Q*q)≤S:=(le_div_iff₀ (by positivity)).1 hU'
      have HH:(U-S)*(Q*q)≤S-S*(Q*q):=by linarith
      have hUS:0≤U-S:=sub_nonneg.mpr hS.2.2.1
      have HHH:=mul_le_mul_of_nonneg_left hQq hUS
      nlinarith
    exact hE.trans_eq (by unfold a b;ring)

end
end R533.Actual
