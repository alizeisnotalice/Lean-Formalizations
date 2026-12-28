module
public import R533.ActualLengthFourDiameter
public import R533.ActualVerifiedAngleBounds

@[expose] public section
namespace R533.Actual
open Real Finset
open scoped BigOperators
noncomputable section

theorem actual_lengthFour_large_upper_of_D {A B H:ℕ}(hn:normalizedTuple A B H)
    {k b:Fin 4→ℤ}(hk:shortestAffineRelation (fourTuple A B H) k)
    (hb:affineBasis (fourTuple A B H) k b)(hl:relationLength k=4)
    (h7:7≤transverseDistance k b):
    sidonConstant (fourTuple A B H)<(1+Real.sqrt 5)/2:=by
  let d:=transverseDistance k b
  change 7≤d at h7
  have h0:0<d:=by linarith
  have Hc:=actual_length_four_cL_bound hn hb.1 hk.1.1 hl (show 2≤d by linarith)
  let c:=actualCL (oneDimensionalRows (fourTuple A B H))
  have hPos:0<c:=normalized_cL_positive hn
  change Real.sqrt 2/2*cos (π/d)≤c at Hc
  have hπ:π<22/7:=Real.pi_lt_d4.trans (by norm_num)
  have ht:0≤π/d:=by positivity
  have ht':π/d≤22/49:=(div_le_iff₀ h0).2 (by nlinarith)
  have hc:89/100≤cos (π/d):=by
    have H:=cos_taylor_lower 0 (π/d)
    simp at H
    have hs:=pow_le_pow_left₀ ht ht' 2
    nlinarith
  have h2:7/5≤Real.sqrt 2:=by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw[Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
    norm_num
  have hC': (623/1000:ℝ)≤c:=by
    have hM:=mul_le_mul (show (7/10:ℝ)≤Real.sqrt 2/2 by linarith) hc (by norm_num) (by positivity)
    linarith
  rw[sidonConstant_inverse_actualCL (by decide:0<4) _ (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)]
  change c⁻¹<(1+Real.sqrt 5)/2
  rw[←one_div]
  apply (div_lt_iff₀ hPos).2
  have h5: (223/100:ℝ)≤Real.sqrt 5:=by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw[Real.sq_sqrt (by norm_num:0≤(5:ℝ))]
    norm_num
  have hM:=mul_le_mul (show (323/200:ℝ)≤(1+Real.sqrt 5)/2 by linarith) hC' (by norm_num) (by positivity)
  linarith

theorem actual_repeated_large_upper {A B H:ℕ}(hn:normalizedTuple A B H)
    (hr:repeatedDifference (fourTuple A B H))(hH:7≤H):
    sidonConstant (fourTuple A B H)<(1+Real.sqrt 5)/2:=by
  obtain ⟨k,b,hk,hb⟩:=normalized_shortest_basis hn
  have hl:relationLength k=4:=(shortest_four_iff_repeated (fourTuple_injective hn.1 hn.2.1 hn.2.2.1) hk).2 hr
  have hD:(H:ℝ)≤transverseDistance k b:=actual_lengthFour_D_ge_H hn hb hk.1 hl
  exact actual_lengthFour_large_upper_of_D hn hk hb hl ((by exact_mod_cast hH : (7:ℝ)≤H).trans hD)

theorem actual_largeD_parallelogram {B:ℕ}(hB:B=4∨B=5):
    sidonConstant (fourTuple 1 B (B+1))<(1+Real.sqrt 5)/2:=by
  have hn:normalizedTuple 1 B (B+1):=by rcases hB with rfl|rfl <;> decide
  have hR:repeatedDifference (fourTuple 1 B (B+1)):=by
    refine ⟨0,1,2,3,?_,?_,?_,?_⟩
    · simp[fourTuple]
    · simp[fourTuple]
    · simp[fourTuple]
    · exact Or.inl (by decide)
  obtain ⟨k,b,hk,hb⟩:=normalized_shortest_basis hn
  have hl:relationLength k=4:=(shortest_four_iff_repeated (fourTuple_injective hn.1 hn.2.1 hn.2.2.1) hk).2 hR
  have hMem:=screenHits_complete hk.1 hl
  have H:(screenHits 1 B (B+1) 4).all (fun k=>decide (∀i,(k i).natAbs=1))=true:=by
    rcases hB with rfl|rfl <;> decide +kernel
  have hAbs:∀i,(k i).natAbs=1:=of_decide_eq_true ((List.all_eq_true.mp H) _ hMem)
  obtain ⟨i,hi,hD⟩:=(normalized_D_formula hn hb).1
  have h7:7≤transverseDistance k b:=by
    rw[hD,←natAbs_real,hAbs i]
    have hComp:4≤complementDiameter 1 B (B+1) i:=by
      rcases hB with rfl|rfl <;> fin_cases i <;> decide
    have H':(4:ℝ)≤complementDiameter 1 B (B+1) i:=by exact_mod_cast hComp
    norm_num
    linarith
  exact actual_lengthFour_large_upper_of_D hn hk hb hl h7

end

instance {m:ℕ}(n:Fin m→ℤ):Decidable (repeatedDifference n):=by unfold repeatedDifference;infer_instance

theorem smallRepeated_screen :
    ∀a b h:Fin 7,normalizedTuple a.val b.val h.val→ repeatedDifference (fourTuple a.val b.val h.val)→
      (a.val=1∧b.val=2∧h.val=3)∨(a.val=1∧b.val=2∧h.val=4)∨
      (a.val=1∧b.val=3∧h.val=4)∨(a.val=1∧b.val=2∧h.val=5)∨
      (a.val=1∧b.val=3∧h.val=5)∨(a.val=1∧b.val=4∧h.val=5)∨(a.val=2∧b.val=3∧h.val=5)∨
      (a.val=1∧b.val=2∧h.val=6)∨(a.val=1∧b.val=3∧h.val=6)∨(a.val=1∧b.val=5∧h.val=6)∨
      (a.val=2∧b.val=3∧h.val=6):=by decide +kernel

noncomputable section
theorem actual_other_sidon_below_golden {A B H:ℕ}(hn:normalizedTuple A B H)
    (h1:¬(A=1∧B=2∧H=3))(h2:¬(A=1∧B=2∧H=4))(h3:¬(A=1∧B=3∧H=4)):
    sidonConstant (fourTuple A B H)<(1+Real.sqrt 5)/2:=by
  have hGolden: (1617/1000:ℝ)<(1+Real.sqrt 5)/2:=by
    have H: (2234/1000:ℝ)<Real.sqrt 5:=by
      apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
      rw[Real.sq_sqrt (by norm_num:0≤(5:ℝ))]
      norm_num
    linarith
  by_cases hr:repeatedDifference (fourTuple A B H)
  · by_cases hH:7≤H
    · exact actual_repeated_large_upper hn hr hH
    · have ha:A<7:=by have := hn.2.1;have := hn.2.2.1;omega
      have hb:B<7:=by have := hn.2.2.1;omega
      have Hs:=smallRepeated_screen ⟨A,ha⟩ ⟨B,hb⟩ ⟨H,by omega⟩ hn hr
      simp only at Hs
      rcases Hs with Hs|Hs|Hs|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · exact False.elim (h1 Hs)
      · exact False.elim (h2 Hs)
      · exact False.elim (h3 Hs)
      · exact actual_sidon_upper_0125.trans_lt hGolden
      · exact actual_sidon_upper_0135.trans_lt hGolden
      · exact actual_largeD_parallelogram (B:=4) (Or.inl rfl)
      · exact actual_sidon_upper_0235.trans_lt hGolden
      · exact actual_sidon_upper_0126.trans_lt hGolden
      · exact actual_sidon_upper_0136.trans_lt hGolden
      · exact actual_largeD_parallelogram (B:=5) (Or.inr rfl)
      · exact actual_sidon_upper_0236.trans_lt hGolden
  · apply (actual_distinct_strict hn hr).trans
    have h2':Real.sqrt 2<(1617/1000:ℝ):=by
      apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
      rw[Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
      norm_num
    exact h2'.trans hGolden
end
end R533.Actual
