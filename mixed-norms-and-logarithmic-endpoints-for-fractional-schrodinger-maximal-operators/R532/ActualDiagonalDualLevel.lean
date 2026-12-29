module
public import R532.ActualDiagonalFinitePair
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function Finset
open scoped Classical ENNReal NNReal Topology BigOperators ComplexConjugate
noncomputable section

def diagonalDualLevel (F:ℝ→ℂ)(p:ℝ)(K:ℕ)(i:ℤ):Set ℝ:=
  Ico (-(K:ℝ)) K ∩ {x|2^((i:ℝ)-1)≤‖F x‖^(p-1)∧‖F x‖^(p-1)<2^(i:ℝ)}

def diagonalDualTest (F:ℝ→ℂ)(p:ℝ)(K:ℕ)(i:ℤ):ℝ→ℂ:=
  (diagonalDualLevel F p K i).indicator (fun x=>(‖F x‖^(p-2)/(2^(i:ℝ)):ℝ)•F x)

theorem diagonalDualLevel_measurable (F:ℝ→ℂ)(hF:Measurable F)(p:ℝ)(K:ℕ)(i:ℤ):
    MeasurableSet (diagonalDualLevel F p K i):=by
  unfold diagonalDualLevel
  exact measurableSet_Ico.inter ((measurableSet_le measurable_const (hF.norm.pow_const _)).inter (measurableSet_lt (hF.norm.pow_const _) measurable_const))

theorem diagonalDualLevel_disjoint (F:ℝ→ℂ)(p:ℝ)(K:ℕ)(I:Finset ℤ):
    (I:Set ℤ).PairwiseDisjoint (diagonalDualLevel F p K):=by
  intro i hi j hj hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hne with hij|hij
  · have H:2^(i:ℝ)≤(2:ℝ)^((j:ℝ)-1):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have HH:(i:ℤ) ≤ j-1:=by omega
      exact_mod_cast HH)
    exact not_lt_of_ge (H.trans hy.2.1) hx.2.2
  · have H:2^(j:ℝ)≤(2:ℝ)^((i:ℝ)-1):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have HH:(j:ℤ) ≤ i-1:=by omega
      exact_mod_cast HH)
    exact not_lt_of_ge (H.trans hx.2.1) hy.2.2

theorem diagonalDualTest_measurable (F:ℝ→ℂ)(hF:Measurable F)(p:ℝ)(K:ℕ)(i:ℤ):
    Measurable (diagonalDualTest F p K i):=by
  unfold diagonalDualTest
  exact ((hF.norm.pow_const _).div_const (2^(i:ℝ):ℝ) |>.smul hF).indicator (diagonalDualLevel_measurable F hF p K i)

theorem diagonalDualLevel_pos {F:ℝ→ℂ}{p:ℝ}(hp:1<p){K:ℕ}{i:ℤ}{x:ℝ}(hx:x∈diagonalDualLevel F p K i):
    0<‖F x‖:=by
  by_contra hn
  have H:‖F x‖=0:=le_antisymm (le_of_not_gt hn) (norm_nonneg _)
  have H' :=hx.2.1
  rw[H,Real.zero_rpow (by linarith:p-1≠0)] at H'
  exact (not_lt_of_ge H') (Real.rpow_pos_of_pos (by norm_num) _)

theorem diagonalDualTest_norm (F:ℝ→ℂ){p:ℝ}(hp:1<p)(K:ℕ)(i:ℤ)(x:ℝ):
    ‖diagonalDualTest F p K i x‖≤1:=by
  unfold diagonalDualTest
  by_cases hx:x∈diagonalDualLevel F p K i
  · have hF:=diagonalDualLevel_pos hp hx
    rw[indicator_of_mem hx,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_mul_eq_mul_div]
    apply (div_le_one (by positivity)).2
    have he:‖F x‖^(p-2)*‖F x‖=‖F x‖^(p-1):=by
      conv_lhs => arg 2;rw[←Real.rpow_one ‖F x‖]
      rw[←Real.rpow_add hF,show p-2+1=p-1 by ring]
    rw[he]
    exact hx.2.2.le
  · simp[hx]

theorem diagonalDualTest_pair (F:ℝ→ℂ){p:ℝ}(hp:1<p)(K:ℕ)(i:ℤ)(x:ℝ)(hx:x∈diagonalDualLevel F p K i):
    (2^(i:ℝ):ℝ)•(conj (diagonalDualTest F p K i x)*F x)=(‖F x‖^p:ℝ):=by
  have hF:=diagonalDualLevel_pos hp hx
  unfold diagonalDualTest
  rw[indicator_of_mem hx]
  simp_rw[Complex.real_smul]
  rw[map_mul,Complex.conj_ofReal]
  rw[mul_assoc, mul_comm (conj (F x)) (F x),Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw[←mul_assoc,←Complex.ofReal_mul,show (2^(i:ℝ):ℝ)*(‖F x‖^(p-2)/(2^(i:ℝ)))=‖F x‖^(p-2) by field_simp]
  rw[←Complex.ofReal_mul,←Real.rpow_natCast,←Real.rpow_add hF]
  congr 2
  norm_num

theorem diagonalDualLevel_input {F:ℝ→ℂ}{p r:ℝ}(hpr:p.HolderConjugate r){K:ℕ}{i:ℤ}{x:ℝ}(hx:x∈diagonalDualLevel F p K i):
    (2^(i:ℝ):ℝ)^r≤2^r*‖F x‖^p:=by
  have hp:=hpr.pos
  have hr:=hpr.symm.pos
  have hF:=diagonalDualLevel_pos hpr.lt hx
  have H: (2^(i:ℝ):ℝ)≤2*‖F x‖^(p-1):=by
    have h:=mul_le_mul_of_nonneg_left hx.2.1 (by norm_num:0≤(2:ℝ))
    have he:(2:ℝ)*2^((i:ℝ)-1)=2^(i:ℝ):=by
      conv_lhs=>arg 1;rw[←Real.rpow_one (2:ℝ)]
      rw[←Real.rpow_add (by norm_num:0<(2:ℝ)),show 1+((i:ℝ)-1)=(i:ℝ) by ring]
    rw[he] at h
    exact h
  refine (Real.rpow_le_rpow (by positivity) H hr.le).trans_eq ?_
  rw[Real.mul_rpow (by norm_num) (Real.rpow_nonneg hF.le _),←Real.rpow_mul hF.le]
  have hEq:(p-1)*r=p:=by
    have H:=hpr.inv_add_inv_eq_one
    field_simp at H
    nlinarith only[H]
  rw[hEq]

end
end R532
