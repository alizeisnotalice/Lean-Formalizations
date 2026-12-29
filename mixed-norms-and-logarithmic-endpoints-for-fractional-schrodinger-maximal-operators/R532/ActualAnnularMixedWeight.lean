module
public import R532.ActualAnnularMixedDyadicTerminal
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section

theorem mixedScale_weight (p η m S:ℝ)(hS:0<S)(hm:0<m):
    min (S^(1+1/p-2*1)*m^(1:ℝ)) (S^(1+1/p-2*((1+1/p)/2-η))*m^((1+1/p)/2-η))=
      m^((1+1/p)/2)*annularMassWeight (1-(1+1/p)/2) η (m/S^2):=by
  let A:ℝ:=(1+1/p)/2
  change min (S^(1+1/p-2*1)*m^(1:ℝ)) (S^(1+1/p-2*(A-η))*m^(A-η))=_
  have H1:S^(1+1/p-2*1)*m^(1:ℝ)=m^A*(m/S^2)^(1-A):=by
    rw[Real.div_rpow hm.le (sq_nonneg _),←Real.rpow_natCast_mul hS.le]
    norm_num only[Nat.cast_ofNat]
    simp only[div_eq_mul_inv,←Real.rpow_neg hS.le]
    rw[show -(2*(1-A))=1+1/p-2*1 by dsimp[A];ring]
    calc
      _=S^(1+1/p-2*1)*(m^A*m^(1-A)):=by rw[←Real.rpow_add hm,show A+(1-A)=1 by ring]; congr 1;ring
      _=_:=by ring
  have H2:S^(1+1/p-2*(A-η))*m^(A-η)=m^A*(m/S^2)^(-η):=by
    rw[Real.div_rpow hm.le (sq_nonneg _),←Real.rpow_natCast_mul hS.le]
    norm_num only[Nat.cast_ofNat]
    simp only[div_eq_mul_inv,←Real.rpow_neg hS.le]
    rw[show -(2*(-η))=1+1/p-2*(A-η) by dsimp[A];ring]
    calc
      _=S^(1+1/p-2*(A-η))*(m^A*m^(-η)):=by rw[←Real.rpow_add hm,←sub_eq_add_neg];congr 1 <;> ring
      _=_:=by ring
  rw[H1,H2]
  unfold annularMassWeight
  change min (m^A*(m/S^2)^(1-A)) (m^A*(m/S^2)^(-η))=m^A*min ((m/S^2)^(1-A)) ((m/S^2)^(-η))
  rcases le_total ((m/S^2)^(1-A)) ((m/S^2)^(-η)) with h|h
  · rw[min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hm.le A))]
  · rw[min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hm.le A))]

theorem mixedScale_sq (j:ℕ): (mixedScale (6+j))^2=64*(4:ℝ)^j:=by
  unfold mixedScale
  rw[pow_add]
  norm_num
  have H:(4:ℝ)^j=((2:ℝ)^j)^2:=by rw[←pow_mul,show j*2=2*j by omega,pow_mul];norm_num
  rw[H]
  ring

theorem mixedScale_exists (R:ℝ)(hR:64≤R):
    ∃n:ℕ,1≤R/(mixedScale (6+n))^2∧R/(mixedScale (6+n))^2<4:=by
  obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt (R/64) (by norm_num:1<(4:ℝ))
  have hex:∃k:ℕ,R/64<(4:ℝ)^k:=⟨k,hk⟩
  let n:=Nat.find hex
  have hn:R/64<(4:ℝ)^n:=Nat.find_spec hex
  have hn0:0<n:=by
    by_contra! h
    have he:n=0:=by omega
    rw[he,pow_zero] at hn
    linarith
  let l:=n-1
  have hl:l+1=n:=by dsimp[l];omega
  have hLower:(4:ℝ)^l≤R/64:=by
    apply le_of_not_gt
    intro h
    have H:=Nat.find_min' hex h
    change n≤l at H
    omega
  refine ⟨l,?_,?_⟩
  rw[mixedScale_sq]
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith
  · rw[mixedScale_sq]
    apply (div_lt_iff₀ (by positivity)).mpr
    rw[←hl,pow_succ] at hn
    linarith
end
end R532
