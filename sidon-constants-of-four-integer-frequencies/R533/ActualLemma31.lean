module
public import R533.ActualShortestPrimitive

@[expose] public section
namespace R533.Actual
open Real Set Finset Filter
open scoped BigOperators Topology
noncomputable section

/-- Original Lemma 3.1 with uniform constants for each fixed shortest
relation. The normalized tuple, true torus minimax, affine-basis lattice,
gcd of its three actual differences, exact A_* formulas, strict deficit
and eventual equality are all included. -/
theorem actual_lemma31 (k:Fin 4→ℤ)(hl:4≤relationLength k)(hEven:Even (relationLength k))
    (j:Fin 4)(hj:k j=0)(hsupp:∀i,i≠j→k i≠0):
    ∃C>0,∃D₀>0,∀A B H:ℕ,∀b:Fin 4→ℤ,normalizedTuple A B H→
      shortestAffineRelation (fourTuple A B H) k→affineBasis (fourTuple A B H) k b→
      ∀g:ℤ,0<g→b j=g→
      let c:=cos (π/relationLength k)
      let α:=relationDot b (branchCenter k 1)
      let v:=missingAStar (g:ℝ) α
      let D:=transverseDistance k b
      let cL:=actualCL (oneDimensionalRows (fourTuple A B H))
      g.toNat=supportingTripleGcd A B H j ∧
      (relationLength k≤g.toNat→cL=c)∧
      (g.toNat<relationLength k→
        (g=1→v= -|cos α|)∧
        (2≤g→v=(cos (π/(g:ℝ))+cos ((π-2*halfCircularDistance α)/(g:ℝ)))/2)∧
        v≠c∧
        (v<c→cL<c∧C/D^2≤c-cL∧c-cL≤π^2/(2*D^2))∧
        (c<v→D₀≤D→cL=c)):=by
  obtain ⟨C,hC,hQuant⟩:=actual_missing_quantitative_deficit k hl hEven j hj hsupp
  obtain ⟨D₀,hD₀,hEq⟩:=actual_missing_eventual_equal k hl hEven j hj hsupp
  obtain ⟨γ,hγ,hGap⟩:=actual_missing_gap_for_row k hl hEven
  refine ⟨C,hC,D₀,hD₀,fun A B H b hn hk hB g hg hb=>?_⟩
  let c:=cos (π/relationLength k)
  let α:=relationDot b (branchCenter k 1)
  let v:=missingAStar (g:ℝ) α
  let D:=transverseDistance k b
  let cL:=actualCL (oneDimensionalRows (fourTuple A B H))
  have hgn:(g.toNat:ℤ)=g:=Int.toNat_of_nonneg hg.le
  exact ⟨missing_support_gcd hn hk hB j hj hg hb,fun hgl=>
    actual_missing_large_equal hn hB hl j hj hg hb (by omega),fun hgl=>by
      have hgl':g<(relationLength k:ℤ):=by omega
      have hGap':γ≤|v-c|:=hGap b g hg hgl'
      have hne:v≠c:=by
        intro he
        rw[he,sub_self,abs_zero] at hGap'
        linarith
      refine ⟨?_,?_,hne,?_,?_⟩
      · intro h1
        change missingAStar (g:ℝ) α= -|cos α|
        rw[h1,Int.cast_one,missingAStar_g_one]
      · intro h2
        exact actual_missingAStar_formula _ _ (by exact_mod_cast h2)
      · intro hV
        have Hq:=hQuant A B H b hn hk hB g hg hb hgl' hV
        have hD:0<D:=transverseDistance_pos k b hk.2.1 (affineBasis_not_proportional hB)
        have hPos:0<C/D^2:=by positivity
        exact ⟨by linarith[Hq.1],Hq.1,Hq.2⟩
      · intro hV hDL
        exact hEq A B H b hn hB g hg hb hgl' hV hDL⟩

end
end R533.Actual
