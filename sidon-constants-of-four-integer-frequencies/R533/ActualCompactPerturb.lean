module
public import R533.ActualFullSupportStrict
public import R533.ActualSecondLocalTaylor

@[expose] public section
namespace R533.Actual
open Set Real Filter
open scoped Topology
noncomputable section

/-- Genuine compact maximum perturbation: negativity of the first
variation at every old maximizing point forces a strict small perturbation.
This statement does not assume any conclusion about a Sidon constant. -/
theorem compact_negative_first_variation {X:Type*}[TopologicalSpace X]{K:Set X}
    (hK:IsCompact K)(hN:K.Nonempty)(F G:X→ℝ)(hF:Continuous F)(hG:Continuous G)
    (c a B:ℝ)(ha:0<a)(hB:0≤B)
    (hMax:∀x∈K,F x≤c)(hNeg:∀x∈K,F x=c→G x≤-a):
    ∃δ:ℝ,0<δ∧δ≤1∧∀x∈K,F x+δ*G x+B*δ^2<c:=by
  obtain ⟨z,hz,hGmax⟩:=hK.exists_isMaxOn hN hG.norm.continuousOn
  let M:=|G z|
  have hM:0≤M:=abs_nonneg _
  have hBound(x:X)(hx:x∈K):G x≤M:=(le_abs_self _).trans (hGmax hx)
  let L:=K∩{x| -a/2≤G x}
  have hL:IsCompact L:=hK.inter_right (isClosed_le continuous_const hG)
  have hGap:∃gap:ℝ,0<gap∧∀x∈L,F x≤c-gap:=by
    by_cases hE:L.Nonempty
    · obtain ⟨x,hx,hMx⟩:=hL.exists_isMaxOn hE hF.continuousOn
      have hlt:F x<c:=by
        apply lt_of_le_of_ne (hMax x hx.1)
        intro H
        have h:=hNeg x hx.1 H
        have H':-a/2≤G x:=hx.2
        linarith
      refine ⟨c-F x,sub_pos.mpr hlt,fun y hy=>?_⟩
      rw[show c-(c-F x)=F x by ring]
      exact hMx hy
    · refine ⟨1,by norm_num,fun x hx=>False.elim (hE ⟨x,hx⟩)⟩
  obtain ⟨gap,hGap,hLbound⟩:=hGap
  let δ:=min (1/2:ℝ) (min (a/(4*(B+1))) (gap/(2*(M+B+1))))
  have hδ:0<δ:=by unfold δ;positivity
  have hδ1:δ≤1:=by unfold δ;exact (min_le_left _ _).trans (by norm_num)
  have hδa:δ≤a/(4*(B+1)):= (min_le_right _ _).trans (min_le_left _ _)
  have hδg:δ≤gap/(2*(M+B+1)):= (min_le_right _ _).trans (min_le_right _ _)
  have ha':δ*(4*(B+1))≤a:=(le_div_iff₀ (by positivity)).mp hδa
  have hg':δ*(2*(M+B+1))≤gap:=(le_div_iff₀ (by positivity)).mp hδg
  have hδsq:δ^2≤δ:=by nlinarith[mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
  refine ⟨δ,hδ,hδ1,fun x hx=>?_⟩
  by_cases hLx:x∈L
  · have hFx:=hLbound x hLx
    have hGx:=hBound x hx
    have H:=mul_le_mul_of_nonneg_left hGx hδ.le
    have H':B*δ^2≤B*δ:=mul_le_mul_of_nonneg_left hδsq hB
    nlinarith
  · have hGx:G x< -a/2:=by
      by_contra! h
      exact hLx ⟨hx,h⟩
    have H:=mul_lt_mul_of_pos_left hGx hδ
    have H':B*δ^2≤(a/4)*δ:=by
      nlinarith[mul_le_mul_of_nonneg_left ha' hδ.le,sq_nonneg δ]
    nlinarith[hMax x hx,mul_pos ha hδ]

end
end R533.Actual
