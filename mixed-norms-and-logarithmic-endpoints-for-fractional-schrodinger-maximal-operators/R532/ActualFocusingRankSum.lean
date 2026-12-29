module
public import R532.ActualFocusingRankQuantile

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def actualFocusingWeight (q q₁:ℝ)(l:ℤ):ℝ≥0∞:=
  actualLorentzHighWeight q (q/2) l+actualLorentzLowWeight q₁ q l

theorem actualFocusingWeight_finite {q q₁:ℝ}(hq₁:0<q₁)(h:q₁<q):
    (∑'l:ℤ,actualFocusingWeight q q₁ l)≠⊤:=by
  have hq:=hq₁.trans h
  unfold actualFocusingWeight
  rw [ENNReal.tsum_add]
  exact ENNReal.add_ne_top.mpr ⟨actualLorentzHighWeight_finite (by positivity) (by linarith),actualLorentzLowWeight_finite hq₁ h⟩

theorem actualFocusingWeight_left {q q₁:ℝ}(hq:0<q){l:ℤ}(hl:l≤0):
    actualFocusingWeight q q₁ l=ENNReal.ofReal ((2:ℝ)^((l:ℝ)/q)):=by
  unfold actualFocusingWeight actualLorentzHighWeight actualLorentzLowWeight actualLorentzWeight
  by_cases h:l=0
  · subst l;simp
  · have h':l<0:=lt_of_le_of_ne hl h
    rw [if_pos h',if_neg (not_le_of_gt h'),add_zero]
    congr 2
    field_simp [hq.ne']
    ring

theorem actualFocusingWeight_right (q q₁:ℝ){l:ℤ}(hl:0<l):
    actualFocusingWeight q q₁ l=ENNReal.ofReal ((2:ℝ)^((l:ℝ)*(1/q-1/q₁))) :=by
  unfold actualFocusingWeight actualLorentzHighWeight actualLorentzLowWeight actualLorentzWeight
  rw [if_neg (not_lt_of_ge hl.le),if_pos hl.le,zero_add]

/-- The genuine quantile bounds of the finite physical sums at all ranks
are controlled by a summable convolution on the entire integer index. -/
theorem actualFocusing_rank_atom {q q₁:ℝ}(hq₁:1<q₁)(hqq:q₁<q)
    (I:Finset ℕ)(F:ℕ→ℝ→ℂ)(hf:∀j,Measurable (F j))
    (b:ℕ→ℝ)(hb:∀j,0≤b j)(hSup:∀j x,‖F j x‖≤(2:ℝ)^((j:ℝ)/q)*b j)
    (hMass:∀j(E:Set ℝ),MeasurableSet E→volume E≠⊤→(∫x in E,‖F j x‖)≤
      ((2:ℝ)^((j:ℝ)*(1/q-1/q₁))*b j)*(volume.real E)^(1-1/q₁))
    (k:ℤ):
    ENNReal.ofReal ((2:ℝ)^(-(k:ℝ)/q)*actualQuantile volume (fun x=>∑j∈I,F j x) ((2:ℝ)^(-k)))≤
      ∑'j:ℤ,actualFocusingWeight q q₁ (j-k)*(if 0≤j∧j.toNat∈I then ENNReal.ofReal (b j.toNat) else 0):=by
  have hq:0<q:=by linarith
  let U:ℕ→ℝ:=fun j=>(2:ℝ)^((j:ℝ)/q)*b j
  let V:ℕ→ℝ:=fun j=>(2:ℝ)^((j:ℝ)*(1/q-1/q₁))*b j
  let a:ℝ:=(2:ℝ)^(-k)
  have ha:0<a:=by unfold a;positivity
  let B:ℤ→ℝ≥0∞:=fun j=>if 0≤j∧j.toNat∈I then ENNReal.ofReal (b j.toNat) else 0
  have H:=actualFocusing_finite_sum_quantile I F hf U V (fun j=>mul_nonneg (by positivity) (hb j))
    (fun j=>mul_nonneg (by positivity) (hb j)) hSup hq₁ hMass k ha
  have hS:(2:ℝ)^(-(k:ℝ)/q)*actualQuantile volume (fun x=>∑j∈I,F j x) a≤
    ∑j∈I,(if (j:ℤ)≤k then (2:ℝ)^(((j:ℝ)-(k:ℝ))/q) else (2:ℝ)^(((j:ℝ)-(k:ℝ))*(1/q-1/q₁)))*b j:=by
    refine (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq ?_
    rw [mul_add,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
    -- combine the two disjoint finite sums at the split
    have hL(j:ℕ):(2:ℝ)^(-(k:ℝ)/q)*U j=(2:ℝ)^(((j:ℝ)-(k:ℝ))/q)*b j:=by
      unfold U
      rw [←mul_assoc,←Real.rpow_add (by norm_num:0<(2:ℝ))]
      congr 2
      ring
    have hHi(j:ℕ):(2:ℝ)^(-(k:ℝ)/q)*(V j*a^(-1/q₁))=(2:ℝ)^(((j:ℝ)-(k:ℝ))*(1/q-1/q₁))*b j:=by
      unfold V a
      rw [←Real.rpow_intCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
      push_cast
      rw [show (2:ℝ)^(-(k:ℝ)/q)*((2:ℝ)^((j:ℝ)*(1/q-1/q₁))*b j*(2:ℝ)^(-(k:ℝ)*(-1/q₁)))=
        (((2:ℝ)^(-(k:ℝ)/q)*(2:ℝ)^((j:ℝ)*(1/q-1/q₁)))*(2:ℝ)^(-(k:ℝ)*(-1/q₁)))*b j by ring,
        ←Real.rpow_add (by norm_num:0<(2:ℝ)),←Real.rpow_add (by norm_num:0<(2:ℝ))]
      congr 2
      ring
    simp_rw [hL,hHi]
    rw [←Finset.sum_filter_add_sum_filter_not (s:=I) (p:=fun j:ℕ=>(j:ℤ)≤k) (f:=fun j=>
      (if (j:ℤ)≤k then (2:ℝ)^(((j:ℝ)-(k:ℝ))/q) else (2:ℝ)^(((j:ℝ)-(k:ℝ))*(1/q-1/q₁)))*b j)]
    congr 1
    all_goals
      apply Finset.sum_congr
      · ext j;simp
      · intro j hj;simp_all
  refine (ENNReal.ofReal_le_ofReal hS).trans ?_
  have he(j:ℕ)(hj:j∈I):
      ENNReal.ofReal ((if (j:ℤ)≤k then (2:ℝ)^(((j:ℝ)-(k:ℝ))/q) else (2:ℝ)^(((j:ℝ)-(k:ℝ))*(1/q-1/q₁)))*b j)
      =actualFocusingWeight q q₁ ((j:ℤ)-k)*B j:=by
    unfold B
    simp only [Int.natCast_nonneg,Int.toNat_natCast,hj,and_self,if_true]
    rw [ENNReal.ofReal_mul (by split_ifs <;> positivity)]
    by_cases h:(j:ℤ)≤k
    · rw [if_pos h,actualFocusingWeight_left hq (sub_nonpos.mpr h)]
      push_cast;ring_nf
    · rw [if_neg h,actualFocusingWeight_right q q₁ (sub_pos.mpr (lt_of_not_ge h))]
      push_cast;ring_nf
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg (by split_ifs <;> positivity) (hb j))]
  let J:Finset ℤ:=I.image (fun j:ℕ=>(j:ℤ))
  calc
    _=∑j∈I,actualFocusingWeight q q₁ ((j:ℤ)-k)*B j:=Finset.sum_congr rfl he
    _=∑j∈J,actualFocusingWeight q q₁ (j-k)*B j:=by
      unfold J
      rw [Finset.sum_image (fun x hx y hy hxy=>by exact_mod_cast hxy)]
    _≤_:=ENNReal.sum_le_tsum _

end
end R532
