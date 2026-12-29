module
public import R532.ActualAnnularDyadicEnergy

@[expose] public section
namespace R532
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators Classical
noncomputable section

/-- Actual dyadic range tail estimate, uniform in the arbitrary
finite roster length and all its discarded widths. -/
theorem annular_width_power_sum (S:Finset ℕ)(R a:ℝ)(hR:0<R)(ha:0<a)
    (hW:∀j∈S,annularFreqWidth j≤R):
    ∑j∈S,(annularFreqWidth j)^a≤R^a/(1-(2:ℝ)^(-a)):=by
  let q:ℝ:=(2:ℝ)^(-a)
  have hq:0<q:=Real.rpow_pos_of_pos (by norm_num) _
  have hq1:q<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hDen:0<1-q:=by linarith
  by_cases hS:S.Nonempty
  · let m:=S.min' hS
    have hm:m∈S:=Finset.min'_mem _ _
    let N:=S.max' hS+1
    have hSub:S⊆Finset.Ico m N:=by
      intro j hj
      exact Finset.mem_Ico.mpr ⟨Finset.min'_le _ _ hj,by dsimp[N];have H:=Finset.le_max' _ _ hj;omega⟩
    have hR0:0≤R^a:=Real.rpow_nonneg hR.le _
    have hGeom:∀n:ℕ,∑j∈Finset.range n,q^j≤(1-q)⁻¹:=by
      intro n
      have HE:(∑j∈Finset.range n,q^j)*(1-q)=1-q^n:=by
        induction n with
        | zero=>simp
        | succ n ih=>rw[Finset.sum_range_succ,add_mul,ih,pow_succ];ring
      rw[←one_div]
      exact (le_div_iff₀ hDen).mpr (by rw[HE];linarith[pow_nonneg hq.le n])
    calc
      _≤∑j∈Finset.Ico m N,(annularFreqWidth j)^a:=Finset.sum_le_sum_of_subset_of_nonneg hSub
        (fun j _ _=>Real.rpow_nonneg (annularFreqWidth_pos _).le _)
      _=∑j∈Finset.range (N-m),(annularFreqWidth (m+j))^a:=by rw[Finset.sum_Ico_eq_sum_range]
      _≤∑j∈Finset.range (N-m),R^a*q^j:=by
        apply Finset.sum_le_sum
        intro j hj
        have HE:annularFreqWidth (m+j)=annularFreqWidth m/(2:ℝ)^j:=by
          unfold annularFreqWidth
          rw[pow_add,div_div]
        rw[HE,Real.div_rpow (annularFreqWidth_pos _).le (by positivity)]
        rw[←Real.rpow_natCast_mul (by norm_num:0≤(2:ℝ)),mul_comm (j:ℝ) a,Real.rpow_mul_natCast (by norm_num:0≤(2:ℝ))]
        have HQ:q^j=(((2:ℝ)^a)^j)⁻¹:=by
          dsimp[q];rw[Real.rpow_neg (by norm_num:0≤(2:ℝ)),inv_pow]
        rw[HQ,div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (annularFreqWidth_pos _).le (hW m hm) ha.le) (by positivity)
      _=R^a*(∑j∈Finset.range (N-m),q^j):=(Finset.mul_sum ..).symm
      _≤_:=by rw[div_eq_mul_inv];exact mul_le_mul_of_nonneg_left (hGeom _) hR0
  · have he:S=∅:=Finset.not_nonempty_iff_eq_empty.mp hS
    rw[he,Finset.sum_empty]
    exact div_nonneg (Real.rpow_nonneg hR.le _) hDen.le
end
end R532
