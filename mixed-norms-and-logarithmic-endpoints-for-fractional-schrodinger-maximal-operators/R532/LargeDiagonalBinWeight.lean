module
public import R532.LargeDiagonalStopMass
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def largeDiagonalEpsilon (β:ℝ):ℝ:=β/(4*(1+β))

theorem largeDiagonalEpsilon_bounds {β:ℝ}(hβ:0 < β):
    0 < largeDiagonalEpsilon β ∧ largeDiagonalEpsilon β < 1/4 ∧ largeDiagonalEpsilon β*(1+β)=β/4:=by
  unfold largeDiagonalEpsilon
  refine ⟨by positivity,?_ ,?_⟩
  · apply (div_lt_iff₀ (by positivity:0 < 4*(1+β))).mpr
    ring_nf
    linarith
  · field_simp

theorem largeDiagonal_power_one {β A m X t:ℝ}(hβ:0 < β)(hA:1 ≤ A)(hm:0 < m)(hX:0 ≤ X)
    (hB:X ≤ A*m*min (m^β) (m^(-β)))
    (ht:1-largeDiagonalEpsilon β ≤ t ∧ t ≤ 1+largeDiagonalEpsilon β):
    X^t ≤ A^2*m*min (m^(β/2)) (m^(-β/2)):=by
  let ε:=largeDiagonalEpsilon β
  obtain ⟨hε,hε1,hεβ⟩:=largeDiagonalEpsilon_bounds hβ
  have ht0:0 < t:=by linarith [ht.1]
  have ht2:t ≤ 2:=by linarith [ht.2]
  have hAp:A^t ≤ A^2:=by
    rw [←Real.rpow_natCast A 2]
    exact Real.rpow_le_rpow_of_exponent_le hA (by simpa using ht2)
  have hLarge:(1-β)*t ≤ 1-β/2:=by
    nlinarith [mul_le_mul_of_nonneg_left ht.1 hβ.le,hεβ,ht.2,hβ]
  have hSmall:1+β/2 ≤ (1+β)*t:=by
    nlinarith [mul_le_mul_of_nonneg_left ht.1 hβ.le,hεβ,ht.1,hβ]
  have hMpos(m':ℝ)(h:0 < m'):0 < m'^β:=Real.rpow_pos_of_pos h _
  by_cases h:1 ≤ m
  · have Hmin:min (m^(β/2)) (m^(-β/2))=m^(-β/2):=
      min_eq_right (Real.rpow_le_rpow_of_exponent_le h (by linarith))
    rw [Hmin]
    have H:X ≤ A*m*m^(-β):=hB.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    calc
      _ ≤ (A*m*m^(-β))^t:=Real.rpow_le_rpow hX H ht0.le
      _=A^t*m^((1-β)*t):=by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hm.le _) ,Real.mul_rpow (by linarith :0 ≤ A) hm.le]
        rw [←Real.rpow_mul hm.le]
        have he:m^t*m^(-β*t)=m^((1-β)*t):=by rw [←Real.rpow_add hm];congr 1;ring
        rw [mul_assoc,he]
      _ ≤ A^2*m^(1-β/2):=mul_le_mul hAp (Real.rpow_le_rpow_of_exponent_le h hLarge) (Real.rpow_nonneg hm.le _) (sq_nonneg _)
      _=_:=by rw [show 1-β/2=1+(-β/2) by ring,Real.rpow_add hm,Real.rpow_one];ring
  · have Hm:m ≤ 1:=le_of_not_ge h
    have Hmin:min (m^(β/2)) (m^(-β/2))=m^(β/2):=
      min_eq_left (Real.rpow_le_rpow_of_exponent_ge hm Hm (by linarith))
    rw [Hmin]
    have H:X ≤ A*m*m^β:=hB.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    calc
      _ ≤ (A*m*m^β)^t:=Real.rpow_le_rpow hX H ht0.le
      _=A^t*m^((1+β)*t):=by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hm.le _),Real.mul_rpow (by linarith:0≤A) hm.le,←Real.rpow_mul hm.le]
        have he:m^t*m^(β*t)=m^((1+β)*t):=by rw [←Real.rpow_add hm];congr 1;ring
        rw [mul_assoc,he]
      _ ≤ A^2*m^(1+β/2):=mul_le_mul hAp (Real.rpow_le_rpow_of_exponent_ge hm Hm hSmall) (Real.rpow_nonneg hm.le _) (sq_nonneg _)
      _=_:=by rw [Real.rpow_add hm,Real.rpow_one];ring

def largeDiagonalBin (m:ℝ):ℤ:=⌊Real.log m/Real.log 2⌋

theorem largeDiagonalBin_bounds {m:ℝ}(hm:0 < m):
    (2:ℝ)^(largeDiagonalBin m:ℝ) ≤ m ∧ m < (2:ℝ)^((largeDiagonalBin m:ℝ)+1):=by
  let t:=Real.log m/Real.log 2
  have hlog:0 < Real.log 2:=Real.log_pos (by norm_num)
  have ht:(2:ℝ)^t=m:=by
    rw [Real.rpow_def_of_pos (by norm_num)]
    unfold t
    rw [mul_comm (Real.log 2),div_mul_cancel₀ (Real.log m) hlog.ne',Real.exp_log hm]
  have h1:(largeDiagonalBin m:ℝ) ≤ t:=Int.floor_le t
  have h2:t < (largeDiagonalBin m:ℝ)+1:=Int.lt_floor_add_one t
  exact ⟨(Real.rpow_le_rpow_of_exponent_le (by norm_num) h1).trans_eq ht,ht.symm.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h2)⟩

theorem largeDiagonalBin_min_power {m β:ℝ}(hm:0 < m)(hβ:0 < β){a:ℤ}
    (h1:(2:ℝ)^(a:ℝ) ≤ m)(h2:m < (2:ℝ)^((a:ℝ)+1)):
    min (m^β) (m^(-β)) ≤ (2:ℝ)^β*((2:ℝ)^(-β))^a.natAbs:=by
  by_cases ha:0 ≤ a
  · have haR:0 ≤ (a:ℝ):=by exact_mod_cast ha
    have H:=Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by norm_num) _) h1 (neg_nonpos.mpr hβ.le)
    refine (min_le_right _ _).trans (H.trans ?_)
    have he:(a.natAbs:ℝ)=(a:ℝ):=by
      have H:(a.natAbs:ℤ)=a:=by rw [Int.natCast_natAbs,abs_of_nonneg ha]
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z:ℤ=>(z:ℝ)) H
    rw [←Real.rpow_mul (by norm_num:0 ≤ (2:ℝ)),←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0 ≤ (2:ℝ)),he]
    rw [show (a:ℝ)*(-β)=(-β)*(a:ℝ) by ring]
    exact (le_mul_of_one_le_left (Real.rpow_nonneg (by norm_num) _) (Real.one_le_rpow (by norm_num) hβ.le))
  · have haR:(a:ℝ) ≤ 0:=by exact_mod_cast le_of_not_ge ha
    have H:=Real.rpow_le_rpow hm.le h2.le hβ.le
    refine (min_le_left _ _).trans (H.trans_eq ?_)
    have he:(a.natAbs:ℝ)= -(a:ℝ):=by
      have H:(a.natAbs:ℤ)= -a:=by rw [Int.natCast_natAbs,abs_of_nonpos (le_of_not_ge ha)]
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z:ℤ=>(z:ℝ)) H
    rw [←Real.rpow_mul (by norm_num:0 ≤ (2:ℝ)),←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0 ≤ (2:ℝ)),he,
      ←Real.rpow_add (by norm_num:0 < (2:ℝ))]
    congr 1
    ring

theorem largeDiagonal_int_geometric {ρ:ℝ}(hρ:0 ≤ ρ)(hρ1:ρ < 1)(I:Finset ℤ):
    (∑a∈I,ρ^a.natAbs) ≤ 2*(1-ρ)⁻¹:=by
  let P:=I.filter (fun a=>0 ≤ a)
  let N:=I.filter (fun a=>¬0 ≤ a)
  have hP:(P:Set ℤ).InjOn Int.natAbs:=by
    intro a ha b hb he
    have ha':0 ≤ a:=(Finset.mem_filter.mp ha).2
    have hb':0 ≤ b:=(Finset.mem_filter.mp hb).2
    omega
  have hN:(N:Set ℤ).InjOn Int.natAbs:=by
    intro a ha b hb he
    have ha':¬0 ≤ a:=(Finset.mem_filter.mp ha).2
    have hb':¬0 ≤ b:=(Finset.mem_filter.mp hb).2
    omega
  have hSum:=(Finset.sum_filter_add_sum_filter_not I (fun a:ℤ=>0 ≤ a) (fun a=>ρ^a.natAbs))
  change (∑a∈P,ρ^a.natAbs)+(∑a∈N,ρ^a.natAbs)=_ at hSum
  rw [←hSum,←Finset.sum_image hP,←Finset.sum_image hN,two_mul]
  exact add_le_add
    ((Summable.sum_le_tsum _ (fun _ _=>pow_nonneg hρ _) (summable_geometric_of_lt_one hρ hρ1)).trans_eq (tsum_geometric_of_lt_one hρ hρ1))
    ((Summable.sum_le_tsum _ (fun _ _=>pow_nonneg hρ _) (summable_geometric_of_lt_one hρ hρ1)).trans_eq (tsum_geometric_of_lt_one hρ hρ1))

end
end R532
