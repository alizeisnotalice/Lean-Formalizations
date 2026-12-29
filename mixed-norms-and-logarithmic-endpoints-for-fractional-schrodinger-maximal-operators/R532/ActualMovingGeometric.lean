module
public import R532.ActualMovingPacket
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def actualMovingWeight (a b:ℝ)(k:ℤ):ℝ≥0∞:=
  if 0≤k then ENNReal.ofReal ((2:ℝ)^(-b*(k:ℝ))) else ENNReal.ofReal ((2:ℝ)^(a*(k:ℝ)))

theorem actualMovingWeight_finite {a b:ℝ}(ha:0<a)(hb:0<b):
    (∑'k:ℤ,actualMovingWeight a b k)≠⊤:=by
  let c:=ENNReal.ofReal ((2:ℝ)^(-a))
  let d:=ENNReal.ofReal ((2:ℝ)^(-b))
  have hc:c<1:=ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ha))
  have hd:d<1:=ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hb))
  have H:(∑'k:ℤ,actualMovingWeight a b k)=
      (∑'n:ℕ,d^n)+(∑'n:ℕ,c^(n+1)):=by
    let f:ℤ→ℝ≥0∞:=fun k=>ENNReal.ofReal ((2:ℝ)^(-b*(k:ℝ)))
    let g:ℤ→ℝ≥0∞:=fun k=>ENNReal.ofReal ((2:ℝ)^(a*(k:ℝ)))
    have H₀:(fun k:ℤ=>actualMovingWeight a b k)=(fun k=>({k:ℤ|0≤k}:Set ℤ).indicator f k+({k:ℤ|k<0}:Set ℤ).indicator g k):=by
      funext k
      by_cases h:0≤k
      · simp [actualMovingWeight,h,f,g,not_lt.mpr h]
      · simp [actualMovingWeight,h,f,g,lt_of_not_ge h]
    rw [H₀,ENNReal.tsum_add,←_root_.tsum_subtype,←_root_.tsum_subtype]
    change (∑'k:{k:ℤ//0≤k},f k.val)+(∑'k:{k:ℤ//k<0},g k.val)=_
    rw [←actualNonnegativeRankEquiv.tsum_eq,←actualNegativeRankEquiv.tsum_eq]
    congr 1
    · apply tsum_congr
      intro n
      change ENNReal.ofReal ((2:ℝ)^(-b*(n:ℝ)))=_
      rw [Real.rpow_mul (by norm_num:0≤(2:ℝ)),Real.rpow_natCast,ENNReal.ofReal_pow (by positivity)]
    · apply tsum_congr
      intro n
      change ENNReal.ofReal ((2:ℝ)^(a*((-(n:ℤ)-1:ℤ):ℝ)))=_
      push_cast
      rw [show a*(-(n:ℝ)-1)=(-a)*((n:ℝ)+1) by ring,Real.rpow_mul (by norm_num:0≤(2:ℝ)),←Nat.cast_succ,Real.rpow_natCast,ENNReal.ofReal_pow (by positivity)]
  rw [H]
  refine ENNReal.add_ne_top.mpr ⟨ne_of_lt ((tsum_geometric_lt_top).2 hd),ne_of_lt ?_⟩
  exact lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n=>pow_le_pow_right_of_le_one' hc.le (Nat.le_succ n)) ((tsum_geometric_lt_top).2 hc)

theorem actualMoving_geometric_sum {a b:ℝ}(ha:0<a)(hb:0<b):
    ∃K:ℝ≥0∞,K≠⊤∧∀z:ℝ,∀I:Finset ℕ,
      (∑j∈I,ENNReal.ofReal (min ((2:ℝ)^(a*((j:ℝ)-z))) ((2:ℝ)^(-b*((j:ℝ)-z)))))≤K:=by
  let K:ℝ≥0∞:=ENNReal.ofReal ((2:ℝ)^b)*(∑'k:ℤ,actualMovingWeight a b k)
  refine ⟨K,ENNReal.mul_ne_top ENNReal.ofReal_ne_top (actualMovingWeight_finite ha hb),?_⟩
  intro z I
  let k:ℤ:=⌊z⌋
  have hk: (k:ℝ)≤z:=Int.floor_le z
  have hk':z<(k:ℝ)+1:=Int.lt_floor_add_one z
  have hOne(j:ℕ):ENNReal.ofReal (min ((2:ℝ)^(a*((j:ℝ)-z))) ((2:ℝ)^(-b*((j:ℝ)-z))))≤
      ENNReal.ofReal ((2:ℝ)^b)*actualMovingWeight a b ((j:ℤ)-k):=by
    by_cases h:0≤(j:ℤ)-k
    · rw [actualMovingWeight,if_pos h,←ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      refine (min_le_right _ _).trans ?_
      rw [←Real.rpow_add (by norm_num:0<(2:ℝ))]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hk'.le)]
    · rw [actualMovingWeight,if_neg h,←ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      refine (min_le_left _ _).trans ?_
      rw [←Real.rpow_add (by norm_num:0<(2:ℝ))]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hk)]
  refine (Finset.sum_le_sum fun j _=>hOne j).trans ?_
  rw [←Finset.mul_sum]
  apply mul_le_mul_right
  let e:ℕ→ℤ:=fun j=>(j:ℤ)-k
  have he:Injective e:=by intro i j h;unfold e at h;omega
  calc
    _=∑j∈I.image e,actualMovingWeight a b j:=by
      rw [Finset.sum_image (fun x _ y _ h=>he h)]
    _≤_:=ENNReal.sum_le_tsum _

end
end R532
