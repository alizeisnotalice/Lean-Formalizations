module
public import R533.ActualSecondNeighborhood
public import R533.ActualRepeatedUpper

@[expose] public section
namespace R533.Actual
noncomputable section

theorem actual_top_three_classification:
    sidonConstant (fourTuple 1 2 3)=5/3∧
    sidonConstant (fourTuple 1 2 4)=secondValue∧
    sidonConstant (fourTuple 1 3 4)=(1+Real.sqrt 5)/2∧
    (1+Real.sqrt 5)/2<secondValue∧secondValue<5/3∧
    (165409/100000:ℝ)<secondValue∧secondValue<1655/1000∧
    secondSextic secondValue=0∧
    (∀s:ℝ,(165409/100000:ℝ)<s→ s<1655/1000→ secondSextic s=0→s=secondValue)∧
    (∀ A B H:ℕ,normalizedTuple A B H→
      ¬(A=1∧B=2∧H=3)→¬(A=1∧B=2∧H=4)→¬(A=1∧B=3∧H=4)→
      sidonConstant (fourTuple A B H)<(1+Real.sqrt 5)/2):=by
  refine ⟨actual_consecutive_sidon,actual_second_sidon,actual_golden_sidon,?_,?_,
    secondValue_bounds.1,secondValue_bounds.2,secondValue_sextic,?_,?_⟩
  · have H:Real.sqrt 5<9/4:=by
      apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
      rw[Real.sq_sqrt (by norm_num:0≤(5:ℝ))]
      norm_num
    linarith[secondValue_bounds.1]
  · linarith[secondValue_bounds.2]
  · intro s h1 h2 h3
    exact secondValue_unique ⟨h1,h2⟩ h3
  · intro A B H hn h1 h2 h3
    exact actual_other_sidon_below_golden hn h1 h2 h3

theorem actual_threshold_classification_partial {A B H:ℕ}(hn:normalizedTuple A B H):
    (¬repeatedDifference (fourTuple A B H)→ sidonConstant (fourTuple A B H)<Real.sqrt 2)∧
    (repeatedDifference (fourTuple A B H)→ Real.sqrt 2≤sidonConstant (fourTuple A B H)):=
  ⟨actual_distinct_strict hn,actual_repeated_sidon_lower hn⟩

end
end R533.Actual
