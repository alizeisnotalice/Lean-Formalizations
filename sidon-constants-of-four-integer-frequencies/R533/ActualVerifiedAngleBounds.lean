module
public import R533.ActualDualOrbitCover
public import R533.ActualCells0237
public import R533.ActualCells0138
public import R533.ActualCells0125
public import R533.ActualCells0135
public import R533.ActualCells0235
public import R533.ActualCells0126
public import R533.ActualCells0136
public import R533.ActualCells0236

@[expose] public section
namespace R533.Actual
noncomputable section

theorem actual_sidon_upper_0237:sidonConstant (fourTuple 2 3 7)≤(7/5:ℝ):=by
  have hn:normalizedTuple 2 3 7:=by decide
  apply (sidonConstant_isLeast (by decide:0<4) _ (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)).2
  apply normalDual_cover_implies_sidon hn
  intro s hs t v ht0 ht1 hv0 hv1
  have H:=actual_dual_cover_0237 s hs t v ht0 ht1 hv0 hv1
  convert H using 1 <;> first | (funext i; fin_cases i <;> rfl) | norm_num

theorem actual_sidon_upper_0138:sidonConstant (fourTuple 1 3 8)≤(7/5:ℝ):=by
  have hn:normalizedTuple 1 3 8:=by decide
  apply (sidonConstant_isLeast (by decide:0<4) _ (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)).2
  apply normalDual_cover_implies_sidon hn
  intro s hs t v ht0 ht1 hv0 hv1
  have H:=actual_dual_cover_0138 s hs t v ht0 ht1 hv0 hv1
  convert H using 1 <;> first | (funext i; fin_cases i <;> rfl) | norm_num

theorem actual_sidon_upper_0125:sidonConstant (fourTuple 1 2 5)≤(1617/1000:ℝ):=by
  have hn:normalizedTuple 1 2 5:=by decide
  apply (sidonConstant_isLeast (by decide:0<4) _ (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)).2
  apply normalDual_cover_implies_sidon hn
  intro s hs t v ht0 ht1 hv0 hv1
  have H:=actual_dual_cover_0125 s hs t v ht0 ht1 hv0 hv1
  convert H using 1 <;> first | (funext i; fin_cases i <;> rfl) | norm_num

theorem actual_sidon_upper_0135:sidonConstant (fourTuple 1 3 5)≤(1617/1000:ℝ):=by
  have hn:normalizedTuple 1 3 5:=by decide
  apply (sidonConstant_isLeast (by decide:0<4) _ (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)).2
  apply normalDual_cover_implies_sidon hn
  intro s hs t v ht0 ht1 hv0 hv1
  have H:=actual_dual_cover_0135 s hs t v ht0 ht1 hv0 hv1
  convert H using 1 <;> first | (funext i; fin_cases i <;> rfl) | norm_num

theorem actual_sidon_upper_0235:sidonConstant (fourTuple 2 3 5)≤(1617/1000:ℝ):=by
  have hn:normalizedTuple 2 3 5:=by decide
  apply (sidonConstant_isLeast (by decide:0<4) _ (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)).2
  apply normalDual_cover_implies_sidon hn
  intro s hs t v ht0 ht1 hv0 hv1
  have H:=actual_dual_cover_0235 s hs t v ht0 ht1 hv0 hv1
  convert H using 1 <;> first | (funext i; fin_cases i <;> rfl) | norm_num

theorem actual_sidon_upper_0126:sidonConstant (fourTuple 1 2 6)≤(1617/1000:ℝ):=by
  have hn:normalizedTuple 1 2 6:=by decide
  apply (sidonConstant_isLeast (by decide:0<4) _ (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)).2
  apply normalDual_cover_implies_sidon hn
  intro s hs t v ht0 ht1 hv0 hv1
  have H:=actual_dual_cover_0126 s hs t v ht0 ht1 hv0 hv1
  convert H using 1 <;> first | (funext i; fin_cases i <;> rfl) | norm_num

theorem actual_sidon_upper_0136:sidonConstant (fourTuple 1 3 6)≤(1617/1000:ℝ):=by
  have hn:normalizedTuple 1 3 6:=by decide
  apply (sidonConstant_isLeast (by decide:0<4) _ (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)).2
  apply normalDual_cover_implies_sidon hn
  intro s hs t v ht0 ht1 hv0 hv1
  have H:=actual_dual_cover_0136 s hs t v ht0 ht1 hv0 hv1
  convert H using 1 <;> first | (funext i; fin_cases i <;> rfl) | norm_num

theorem actual_sidon_upper_0236:sidonConstant (fourTuple 2 3 6)≤(1617/1000:ℝ):=by
  have hn:normalizedTuple 2 3 6:=by decide
  apply (sidonConstant_isLeast (by decide:0<4) _ (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)).2
  apply normalDual_cover_implies_sidon hn
  intro s hs t v ht0 ht1 hv0 hv1
  have H:=actual_dual_cover_0236 s hs t v ht0 ht1 hv0 hv1
  convert H using 1 <;> first | (funext i; fin_cases i <;> rfl) | norm_num

theorem actual_distinct_strict {A B H:ℕ}(hn:normalizedTuple A B H)
    (hd:¬repeatedDifference (fourTuple A B H)):
    sidonConstant (fourTuple A B H)<Real.sqrt 2:=by
  by_contra! h
  rcases actual_distinct_finite_reduction hn hd h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · nlinarith[actual_sidon_upper_0237,Real.sq_sqrt (by norm_num:0≤(2:ℝ)),Real.sqrt_nonneg 2]
  · nlinarith[actual_sidon_upper_0138,Real.sq_sqrt (by norm_num:0≤(2:ℝ)),Real.sqrt_nonneg 2]
end
end R533.Actual
