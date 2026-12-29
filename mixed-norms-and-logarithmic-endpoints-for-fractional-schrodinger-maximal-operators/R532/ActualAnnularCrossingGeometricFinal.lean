module
public import R532.ActualAnnularCrossingGeometric
public import R532.ActualAnnularCrossingDyadic

@[expose] public section
namespace R532
open scoped BigOperators
noncomputable section

theorem annular_crossing_index (x:ℝ) (n:ℕ) :
    ∃k≤n,(k<n→x/(4:ℝ)^k≤1) ∧ (0<k→1≤x/(4:ℝ)^(k-1)) := by
  induction n with
  | zero=>exact ⟨0,le_rfl,by simp,by simp⟩
  | succ n ih=>
    obtain ⟨k,hk,hs,hl⟩:=ih
    by_cases h:k<n
    · exact ⟨k,by omega,fun _=>hs h,hl⟩
    · have he:k=n:=by omega
      subst k
      by_cases H:x/(4:ℝ)^n≤1
      · exact ⟨n,by omega,fun _=>H,hl⟩
      · exact ⟨n+1,le_rfl,by simp,fun _=>by simpa using le_of_lt (not_le.mp H)⟩

theorem annularMassWeight_sum (a b x:ℝ) (ha:0<a) (hb:0<b) (hx:0<x) (n:ℕ):
    ∑j∈Finset.range n,annularMassWeight a b (x/(4:ℝ)^j) ≤
      (1-(4:ℝ)^(-b))⁻¹+(1-(4:ℝ)^(-a))⁻¹ := by
  obtain ⟨k,hk,hs,hl⟩:=annular_crossing_index x n
  exact annularMassWeight_split a b x ha hb hx n k hk hs hl

/-- Complete finite pointwise dyadic telescope, driven by the actual
adjacent and separated maxima rather than an assumed recurrence. -/
theorem annular_actual_dyadic_telescope (v:ℕ→ℕ→ℂ)(n J:ℕ)
    (h:∀j<J,∀k<n*2^j,v j k=v (j+1) (2*k)+v (j+1) (2*k+1)) :
    annularM n (v 0) ≤ annularM (n*2^J) (v J)+
      4*∑j∈Finset.range J,annularD (n*2^(j+1)) (v (j+1)) := by
  have H:=annular_crossing_telescope
    (fun j=>annularM (n*2^j) (v j)) (fun j=>annularD (n*2^j) (v j)) J ?_
  · simpa using H
  · intro j hj
    have hE:2*(n*2^j)=n*2^(j+1):=by rw[pow_succ];ring
    rw [←hE]
    exact annularM_refine _ _ _ (h j hj)

end
end R532
