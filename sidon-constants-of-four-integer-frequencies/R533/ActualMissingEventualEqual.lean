module
public import R533.ActualMissingEventualCore

@[expose] public section
namespace R533.Actual
open Real Set Finset
open scoped BigOperators
noncomputable section

theorem actual_missing_gap_for_row {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(hEven:Even (relationLength k)):
    ∃γ:ℝ,0<γ∧∀b:Fin m→ℤ,∀g:ℤ,0<g→g<(relationLength k:ℤ)→
      γ≤|missingAStar (g:ℝ) (relationDot b (branchCenter k 1))-cos (π/relationLength k)|:=by
  obtain ⟨γ,hγ,hG⟩:=actual_missing_uniform_gap hl hEven
  refine ⟨γ,hγ,fun b g hg hgl=>?_⟩
  obtain ⟨p,hp⟩:=missingAlpha_integer k b
  have hCenter:branchCenter k 1=(fun i=>angleSign (k i)*(π/relationLength k)):=by funext i;simp[branchCenter]
  rw[hCenter,hp]
  have hg':(g.toNat:ℤ)=g:=Int.toNat_of_nonneg hg.le
  have hgr:(g.toNat:ℝ)=(g:ℝ):=by exact_mod_cast hg'
  rw[←hgr]
  exact hG g.toNat (by omega) (by omega) p

/-- Exact eventual equality in the A_* > c case of Lemma 3.1, with a
threshold uniform in the second row for each fixed first relation. -/
theorem actual_missing_eventual_equal (k:Fin 4→ℤ)(hl:4≤relationLength k)(hEven:Even (relationLength k))
    (j:Fin 4)(hj:k j=0)(hsupp:∀i,i≠j→k i≠0):
    ∃D₀:ℝ,0<D₀∧∀A B H:ℕ,∀b:Fin 4→ℤ,normalizedTuple A B H→
      affineBasis (fourTuple A B H) k b→∀g:ℤ,0<g→b j=g→g<(relationLength k:ℤ)→
      cos (π/relationLength k)<missingAStar (g:ℝ) (relationDot b (branchCenter k 1))→
      D₀≤transverseDistance k b→actualCL (oneDimensionalRows (fourTuple A B H))=cos (π/relationLength k):=by
  obtain ⟨γ,hγ,hGap⟩:=actual_missing_gap_for_row k hl hEven
  let c:=cos (π/relationLength k)
  let a:ℝ:=(1-c)/π
  have ha:0<a:=first_phase_gain_pos k hl
  let D₀:=1+π^2/(2*a^2*γ)
  have hD₀:0<D₀:=by unfold D₀;positivity
  refine ⟨D₀,hD₀,fun A B H b hn hB g hg hb hgl hA hDlarge=>?_⟩
  let D:=transverseDistance k b
  have hD:0<D:=transverseDistance_pos k b (affineBasis_first_nonzero hB) (affineBasis_not_proportional hB)
  have hGap':=hGap b g hg hgl
  rw[abs_of_pos (sub_pos.mpr hA)] at hGap'
  have hA':c+γ≤missingAStar (g:ℝ) (relationDot b (branchCenter k 1)):=by linarith
  have hBig:π^2/(2*D^2)≤a^2*γ:=by
    have hD1:1≤D:=by
      have hh:0≤π^2/(2*a^2*γ):=by positivity
      unfold D₀ at hDlarge
      change 1+π^2/(2*a^2*γ)≤D at hDlarge
      linarith
    have hDd:D≤D^2:=by nlinarith
    have H:π^2/(2*a^2*γ)≤D^2:=by
      change 1+π^2/(2*a^2*γ)≤D at hDlarge
      linarith
    have HH:π^2≤D^2*(2*a^2*γ):=(div_le_iff₀ (by positivity)).1 H
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  apply le_antisymm (actual_two_row_bound hn hB.1 hl hD).2
  let n:=fourTuple A B H
  let S:Set ℝ:={z|∃w φ:Fin 4→ℝ,probabilityWeights w∧actualPhaseF (oneDimensionalRows n) w φ=z}
  have hN:S.Nonempty:=⟨actualPhaseF (oneDimensionalRows n) (relationWeight k) (fun _=>0),
    relationWeight k,(fun _=>0),relationWeight_probability k (by omega),rfl⟩
  apply le_csInf hN
  rintro z ⟨w,φ,hw,rfl⟩
  apply missing_eventual_core k b hl j hj hsupp hg hb hD γ hγ hA' hBig w hw (relationDot k φ) (relationDot b φ)
  intro x hx hy
  have horbit:phaseOrbit n φ x:=(normalized_twoRow_phaseOrbit hn.2.2.2.1 hB.1 _ _).2 ⟨hx,hy⟩
  exact (actualPhaseF_isGreatest (oneDimensionalRows n) w φ).2 ⟨x,(oneDimensionalOrbit_eq n φ x).2 horbit,rfl⟩

end
end R533.Actual
