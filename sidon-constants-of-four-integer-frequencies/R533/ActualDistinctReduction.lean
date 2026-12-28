module
public import R533.ActualRepeatedDifferences

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

theorem actual_distinct_coarse_threshold {A B H:ℕ}(hn:normalizedTuple A B H)
    {k b:Fin 4→ℤ}(hk:shortestAffineRelation (fourTuple A B H) k)
    (hb:affineBasis (fourTuple A B H) k b)(hd:¬repeatedDifference (fourTuple A B H))
    (hlarge:10≤relationLength k∨
      (relationLength k=6∧(28/5:ℝ)≤transverseDistance k b)∨
      (relationLength k=8∧(24/5:ℝ)≤transverseDistance k b)):
    sidonConstant (fourTuple A B H)<Real.sqrt 2:=by
  let n:=fourTuple A B H
  let c:=actualCL (oneDimensionalRows n)
  let l:ℝ:=relationLength k
  let D:=transverseDistance k b
  have hD:=transverseDistance_pos k b hk.2.1 (affineBasis_not_proportional hb)
  have hL:=actual_shortest_length_even hn hk
  have hl:4≤l:=by unfold l;exact_mod_cast hL.2
  have hlp:0<l:=by linarith
  have hC:0<c:=normalized_cL_positive hn
  have hDhalf:l/2≤D:=shortest_relation_D_ge_half hk hb
  have hc:cos (π/l)-π^2/(2*D^2)≤c:=(actual_two_row_bound hn hb.1 hL.2 hD).1
  have hpi:π<22/7:=Real.pi_lt_d4.trans (by norm_num)
  have hpi2:π^2<(22/7:ℝ)^2:=pow_lt_pow_left₀ hpi Real.pi_pos.le (by decide)
  have hs2:Real.sqrt 2/2<(708/1000:ℝ):=by
    have h:=Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
    by_contra! hh
    have he:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2*(708/1000)) (show 2*(708/1000:ℝ)≤Real.sqrt 2 by linarith) 2
    nlinarith
  have hcT:Real.sqrt 2/2<c:=by
    rcases hlarge with h10|⟨h6,hD6⟩|⟨h8,hD8⟩
    · have h10':10≤l:=by unfold l;exact_mod_cast h10
      obtain ⟨hlo,_⟩:=normalized_cL_rough hn hk
      change 1-5*π^2/(2*l^2)≤c at hlo
      have hE:5*π^2/(2*l^2)<(25/100:ℝ):=by
        apply (div_lt_iff₀ (by positivity)).2
        have hL2:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) h10' 2
        nlinarith
      linarith
    · have hl6:l=6:=by unfold l;exact_mod_cast h6
      have hE:π^2/(2*D^2)<(158/1000:ℝ):=by
        apply (div_lt_iff₀ (by positivity)).2
        have hD2:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤28/5) hD6 2
        nlinarith
      rw[hl6,Real.cos_pi_div_six] at hc
      have hs3:866/1000<Real.sqrt 3/2:=by
        by_contra! H
        have hh:=pow_le_pow_left₀ (Real.sqrt_nonneg 3) (show Real.sqrt 3≤2*(866/1000:ℝ) by linarith) 2
        nlinarith[Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
      linarith
    · have hl8:l=8:=by unfold l;exact_mod_cast h8
      have hE:π^2/(2*D^2)<(215/1000:ℝ):=by
        apply (div_lt_iff₀ (by positivity)).2
        have hD2:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤24/5) hD8 2
        nlinarith
      rw[hl8] at hc
      have hCos:cos (π/8)>(923/1000:ℝ):=by
        rw[Real.cos_pi_div_eight]
        have h2:1414/1000<Real.sqrt 2:=by
          by_contra! H
          have hh:=pow_le_pow_left₀ (Real.sqrt_nonneg 2) H 2
          nlinarith[Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
        have hh:=Real.sq_sqrt (show (0:ℝ)≤2+Real.sqrt 2 by positivity)
        by_contra! h'
        have H:=pow_le_pow_left₀ (Real.sqrt_nonneg _) (show Real.sqrt (2+Real.sqrt 2)≤2*(923/1000:ℝ) by linarith) 2
        nlinarith
      linarith
  rw[sidonConstant_inverse_actualCL (by decide :0<4) n (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)]
  change c⁻¹<Real.sqrt 2
  rw[←one_div]
  apply (div_lt_iff₀ hC).2
  nlinarith[Real.sq_sqrt (by norm_num : (0:ℝ)≤2),mul_lt_mul_of_pos_left hcT (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2))]

theorem actual_distinct_exceptional_diameter {A B H:ℕ}(hn:normalizedTuple A B H)
    (hd:¬repeatedDifference (fourTuple A B H))
    (hBad:Real.sqrt 2≤sidonConstant (fourTuple A B H)):
    H<20:=by
  obtain ⟨k,b,hk,hb⟩:=normalized_shortest_basis hn
  have hL:=actual_shortest_length_even hn hk
  have h6:relationLength k≠4:=fun h=>hd ((shortest_four_iff_repeated (fourTuple_injective hn.1 hn.2.1 hn.2.2.1) hk).1 h)
  have hNot:¬(10≤relationLength k∨(relationLength k=6∧(28/5:ℝ)≤transverseDistance k b)∨
      (relationLength k=8∧(24/5:ℝ)≤transverseDistance k b)):=fun h=>not_lt_of_ge hBad (actual_distinct_coarse_threshold hn hk hb hd h)
  have hl6or8:relationLength k=6∨relationLength k=8:=by
    obtain ⟨d,hd⟩:=hL.1
    have hlt:relationLength k<10:=lt_of_not_ge (fun hh=>hNot (Or.inl hh))
    omega
  have hHD:=normalized_four_HD_lower hn hb
  rcases hl6or8 with h|h
  · have hD:transverseDistance k b<28/5:=lt_of_not_ge (fun hh=>hNot (Or.inr (Or.inl ⟨h,hh⟩)))
    rw[h] at hHD
    norm_num at hHD
    have H':(H:ℝ)<20:=by linarith
    exact_mod_cast H'
  · have hD:transverseDistance k b<24/5:=lt_of_not_ge (fun hh=>hNot (Or.inr (Or.inr ⟨h,hh⟩)))
    rw[h] at hHD
    norm_num at hHD
    have H':(H:ℝ)<20:=by linarith
    exact_mod_cast H'

end
end R533.Actual
