module
public import R533.ActualAPSmall
public import R533.ActualClassificationTop

@[expose] public section
namespace R533.Actual
open Real Finset
noncomputable section

theorem actual_ap_cL_large_equal {A B H:ℕ}(hn:normalizedTuple A B H)(j:Fin 4)
    (hAP:affineRelation (fourTuple A B H) (apRow j))(hstep:4≤apStep A B H j):
    actualCL (oneDimensionalRows (fourTuple A B H))=Real.sqrt 2/2:=by
  obtain ⟨b,hb,hbj⟩:=apRow_basis_positive hn j hAP
  have hL:4≤relationLength (apRow j):=by rw[apRow_len]
  have hg:0<(apStep A B H j:ℤ):=by exact_mod_cast apStep_pos hn j
  have hG:(relationLength (apRow j):ℤ)≤apStep A B H j:=by rw[apRow_len];exact_mod_cast hstep
  have H:=actual_missing_large_equal hn hb hL j (apRow_missing j) hg hbj hG
  rw[apRow_len,Nat.cast_ofNat,Real.cos_pi_div_four] at H
  exact H

theorem actual_ap_cL_small_strict {A B H:ℕ}(hn:normalizedTuple A B H)(j:Fin 4)
    (hAP:affineRelation (fourTuple A B H) (apRow j))(hstep:apStep A B H j<4):
    actualCL (oneDimensionalRows (fourTuple A B H))<Real.sqrt 2/2:=by
  obtain ⟨b,hb,hbj⟩:=apRow_basis_positive hn j hAP
  have hL:4≤relationLength (apRow j):=by rw[apRow_len]
  have hg:0<(apStep A B H j:ℤ):=by exact_mod_cast apStep_pos hn j
  have H:=actual_missing_strict_of_AStar hn hb hL j (apRow_missing j) (fun i hi=>apRow_support j i hi) hg hbj
    (apRow_small_AStar hn j hb hstep hbj)
  rw[apRow_len,Nat.cast_ofNat,Real.cos_pi_div_four] at H
  exact H

theorem normalized_cL_sidon_threshold {A B H:ℕ}(hn:normalizedTuple A B H):
    (sidonConstant (fourTuple A B H)=Real.sqrt 2↔actualCL (oneDimensionalRows (fourTuple A B H))=Real.sqrt 2/2):=by
  rw[sidonConstant_inverse_actualCL (by decide:0<4) _ (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)]
  let c:=actualCL (oneDimensionalRows (fourTuple A B H))
  have hc:0<c:=normalized_cL_positive hn
  have hS:0<Real.sqrt 2:=Real.sqrt_pos.2 (by norm_num)
  have hs:=Real.sq_sqrt (by norm_num:0≤(2:ℝ))
  change c⁻¹=Real.sqrt 2↔c=Real.sqrt 2/2
  constructor
  · intro H
    rw[←one_div] at H
    have H':1=Real.sqrt 2*c:=(div_eq_iff hc.ne').1 H
    have He:Real.sqrt 2*c=Real.sqrt 2*(Real.sqrt 2/2):=by nlinarith
    exact mul_left_cancel₀ hS.ne' He
  · intro H
    rw[H,←one_div]
    apply (div_eq_iff (by positivity)).2
    nlinarith

theorem actual_sidon_threshold_equality {A B H:ℕ}(hn:normalizedTuple A B H):
    sidonConstant (fourTuple A B H)=Real.sqrt 2↔hasLargeAP (fourTuple A B H):=by
  rw[normalized_cL_sidon_threshold hn,actual_largeAP_iff hn]
  constructor
  · intro hc
    have hRepeated:repeatedDifference (fourTuple A B H):=by
      by_contra h
      have hStrict:=actual_distinct_strict hn h
      have H':sidonConstant (fourTuple A B H)=Real.sqrt 2:=(normalized_cL_sidon_threshold hn).2 hc
      linarith
    obtain ⟨k,b,hk,hb⟩:=normalized_shortest_basis hn
    have hl:relationLength k=4:=(shortest_four_iff_repeated (fourTuple_injective hn.1 hn.2.1 hn.2.2.1) hk).2 hRepeated
    have hMiss:¬∀i,k i≠0:=by
      intro H
      have H':=actual_fullSupport_strict hn hb (by omega) H
      rw[hl,Nat.cast_ofNat,Real.cos_pi_div_four,hc] at H'
      exact (lt_irrefl _) H'
    obtain ⟨j,hAP⟩:=missing_lengthFour_hasAP hn hk.1 hl hMiss
    refine ⟨j,hAP,?_⟩
    by_contra! hstep
    have H:=actual_ap_cL_small_strict hn j hAP hstep
    rw[hc] at H
    exact (lt_irrefl _) H
  · rintro ⟨j,hAP,hstep⟩
    exact actual_ap_cL_large_equal hn j hAP hstep

/-- Entire literal classification part (Theorem 1.1). The three listed
values are exact, unique, and every other normalized tuple is strictly
below the third one. The remaining threshold equivalence is exact. -/
theorem actual_theorem11:
    sidonConstant (fourTuple 1 2 3)=5/3∧
    sidonConstant (fourTuple 1 2 4)=secondValue∧
    sidonConstant (fourTuple 1 3 4)=(1+Real.sqrt 5)/2∧
    (1+Real.sqrt 5)/2<secondValue∧secondValue<5/3∧
    (165409/100000:ℝ)<secondValue∧secondValue<1655/1000∧
    secondSextic secondValue=0∧
    (∀s:ℝ,(165409/100000:ℝ)<s→ s<1655/1000→ secondSextic s=0→s=secondValue)∧
    (∀ A B H:ℕ,normalizedTuple A B H→
      ¬(A=1∧B=2∧H=3)→¬(A=1∧B=2∧H=4)→¬(A=1∧B=3∧H=4)→
      sidonConstant (fourTuple A B H)<(1+Real.sqrt 5)/2)∧
    (∀ A B H:ℕ,normalizedTuple A B H→
      (¬repeatedDifference (fourTuple A B H)→ sidonConstant (fourTuple A B H)<Real.sqrt 2)∧
      (repeatedDifference (fourTuple A B H)→ Real.sqrt 2≤sidonConstant (fourTuple A B H))∧
      (sidonConstant (fourTuple A B H)=Real.sqrt 2↔hasLargeAP (fourTuple A B H))):=by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩:=actual_top_three_classification
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,?_⟩
  intro A B H hn
  exact ⟨actual_distinct_strict hn,actual_repeated_sidon_lower hn,actual_sidon_threshold_equality hn⟩
end
end R533.Actual
