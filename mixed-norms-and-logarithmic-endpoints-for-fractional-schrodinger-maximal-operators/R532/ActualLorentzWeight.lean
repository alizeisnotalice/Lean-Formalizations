module
public import R532.ActualLorentzScale

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def actualNonnegativeRankEquiv:ℕ≃{l:ℤ//0≤l} where
  toFun n:=⟨(n:ℤ),by omega⟩
  invFun l:=l.val.toNat
  left_inv n:=by simp
  right_inv l:=by apply Subtype.ext;dsimp;omega

def actualNegativeRankEquiv:ℕ≃{l:ℤ//l<0} where
  toFun n:=⟨-(n:ℤ)-1,by omega⟩
  invFun l:=(-l.val-1).toNat
  left_inv n:=by simp
  right_inv l:=by apply Subtype.ext;dsimp;omega

theorem actualLorentzWeight_nonnegRank (p a:ℝ)(n:ℕ):
    actualLorentzWeight p a (n:ℤ)=(ENNReal.ofReal ((2:ℝ)^(1/a-1/p)))^n:=by
  unfold actualLorentzWeight
  push_cast
  rw [mul_comm,Real.rpow_mul (by norm_num:0≤(2:ℝ)),Real.rpow_natCast,ENNReal.ofReal_pow (by positivity)]

theorem actualLorentzWeight_negativeRank (p a:ℝ)(n:ℕ):
    actualLorentzWeight p a (-(n:ℤ)-1)=(ENNReal.ofReal ((2:ℝ)^(-(1/a-1/p))))^(n+1):=by
  unfold actualLorentzWeight
  push_cast
  rw [show (-(n:ℝ)-1)*(1/a-1/p)=(-(1/a-1/p))*((n:ℝ)+1) by ring,
    Real.rpow_mul (by norm_num:0≤(2:ℝ)),←Nat.cast_succ,Real.rpow_natCast,ENNReal.ofReal_pow (by positivity)]

theorem actualLorentzHighWeight_finite {p a:ℝ}(ha:0<a)(hap:a<p):
    (∑'l:ℤ,actualLorentzHighWeight p a l)≠⊤:=by
  let r:=ENNReal.ofReal ((2:ℝ)^(-(1/a-1/p)))
  have hr:r<1:=ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
    have H:=one_div_lt_one_div_of_lt ha hap
    linarith))
  have h: (∑'l:ℤ,actualLorentzHighWeight p a l)=∑'l:{l:ℤ//l<0},actualLorentzWeight p a l.val:=by
    refine (tsum_congr (fun j=>?_)).trans (_root_.tsum_subtype {l:ℤ|l<0} (actualLorentzWeight p a)).symm
    by_cases hj:j<0 <;> simp [actualLorentzHighWeight,hj]
  rw [h,←actualNegativeRankEquiv.tsum_eq]
  simp only [actualNegativeRankEquiv,Equiv.coe_fn_mk,actualLorentzWeight_negativeRank]
  change (∑'n:ℕ,r^(n+1))≠⊤
  exact (lt_of_le_of_lt (by
    apply ENNReal.tsum_le_tsum
    intro n
    exact pow_le_pow_right_of_le_one' hr.le (Nat.le_succ n)) ((tsum_geometric_lt_top).2 hr)).ne

theorem actualLorentzLowWeight_finite {p a:ℝ}(hp:0<p)(hpa:p<a):
    (∑'l:ℤ,actualLorentzLowWeight p a l)≠⊤:=by
  let r:=ENNReal.ofReal ((2:ℝ)^(1/a-1/p))
  have hr:r<1:=ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (sub_neg.mpr (one_div_lt_one_div_of_lt hp hpa)))
  have h: (∑'l:ℤ,actualLorentzLowWeight p a l)=∑'l:{l:ℤ//0≤l},actualLorentzWeight p a l.val:=by
    refine (tsum_congr (fun j=>?_)).trans (_root_.tsum_subtype {l:ℤ|0≤l} (actualLorentzWeight p a)).symm
    by_cases hj:0≤j <;> simp [actualLorentzLowWeight,hj]
  rw [h,←actualNonnegativeRankEquiv.tsum_eq]
  simp only [actualNonnegativeRankEquiv,Equiv.coe_fn_mk,actualLorentzWeight_nonnegRank]
  exact ((tsum_geometric_lt_top).2 hr).ne

theorem actualLorentzScale_pos (p a:ℝ)(k:ℤ):0<actualLorentzScale p a k:=
  ENNReal.ofReal_pos.mpr (by positivity)

theorem actualLorentzScale_finite (p a:ℝ)(k:ℤ):actualLorentzScale p a k≠⊤:=ENNReal.ofReal_ne_top

theorem actualLorentzConvolution_finite (w z:ℤ→ℝ≥0∞){p:ℝ}(hp:1<p)
    (hw:(∑'j,w j)≠⊤)(hz:(∑'j,(z j)^p)≠⊤)(k:ℤ):
    (∑'j:ℤ,w (j-k)*z j)≠⊤:=by
  have hB:=actual_rankConvolution_power w z hp
  have H:((∑'j:ℤ,w j)^p)*(∑'j:ℤ,(z j)^p)≠⊤:=ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
    (zero_lt_one.trans hp).le hw) hz
  have hZ:((∑'j:ℤ,w (j-k)*z j)^p)≠⊤:=ne_top_of_le_ne_top H ((le_tsum
    (fun k:ℤ=>(∑'j:ℤ,w (j-k)*z j)^p) k).trans hB)
  exact (ENNReal.rpow_lt_top_iff_of_pos (zero_lt_one.trans hp)).mp hZ.lt_top |>.ne

theorem actualLorentz_atom_sum_finite {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    {p:ℝ}(hp:0<p)(hf:MemLp f (ENNReal.ofReal p) μ)(hm:Measurable f):
    (∑'j:ℤ,(actualLorentzAtom μ f p j)^p)≠⊤:=by
  have hB:=actualLorentzAtom_power hm (actualTailVanishing_of_memLp μ hp hf) hp
  have hI:(∫⁻x,‖f x‖ₑ^p∂μ)≠⊤:=by
    have H:=lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top hf.eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hp.le] at H
    exact H.ne
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hI) hB

end
end R532
