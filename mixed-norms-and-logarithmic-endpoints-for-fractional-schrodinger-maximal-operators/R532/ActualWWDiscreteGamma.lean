module
public import R532.ActualWWDiscreteTail

@[expose] public section
namespace R532
open Set Finset Filter
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Discrete actual gamma-preserving terminal block. In contrast to
a real-valued scale subsequently rounded, this always selects an exact
physical grid depth. The two alternatives imply no increase of the
dyadic normalized gamma max; the tail slope can only increase. -/
theorem ww_actual_dyadic_tail_gamma {N:ℕ}{f:ℕ → ℝ}(h:WWDyadicSteps N f)(hN:0 < N){η t:ℝ}
    (hη:0 < η)(hη1:η ≤ 1):
    let g:=fun (j:ℕ)=> f j-t*j
    ∃b < N,η^(⌈1/η⌉₊+1)*(N:ℝ) ≤ (N:ℝ)-b∧
      wwDyadicTailSlope N f 0 ≤ wwDyadicTailSlope N f b∧wwDyadicTailGood N f η b∧
      (g b ≤ g N∨∀j ≤ b,g b ≤ g j):=by
  intro g
  obtain ⟨a,ha,hLen,hS,hGood⟩:=ww_actual_dyadic_tail_chord h hN hη hη1
  have hA:0 < (N:ℝ)-a:=sub_pos.mpr (by exact_mod_cast ha)
  have hEq:=wwDyadicTailSlope_identity f ha
  by_cases hAt:g a ≤ g N
  · exact ⟨a,ha,hLen,hS,hGood,Or.inl hAt⟩
  · have hAt':g N < g a:=lt_of_not_ge hAt
    have hst:wwDyadicTailSlope N f a < t:=by
      apply (div_lt_iff₀ hA).2
      dsimp[g] at hAt';linarith
    let S:=(Finset.range (a+1)).filter (fun j=> g j ≤ g N)
    by_cases hS0:S.Nonempty
    · obtain ⟨b,hb,hMax⟩:=Finset.exists_max_image S id hS0
      obtain ⟨hbA,hbG⟩:=Finset.mem_filter.mp hb
      have hba:b ≤ a:=by simpa using hbA
      have hb1:b < N:=hba.trans_lt ha
      have hB:0 < (N:ℝ)-b:=sub_pos.mpr (by exact_mod_cast hb1)
      have hsb:t ≤ wwDyadicTailSlope N f b:=by
        apply (le_div_iff₀ hB).2
        dsimp[g] at hbG;linarith
      have hEqb:=wwDyadicTailSlope_identity f hb1
      refine ⟨b,hb1,hLen.trans (by exact sub_le_sub_left (by exact_mod_cast hba) _),
        hS.trans (hst.le.trans hsb),?_,Or.inl hbG⟩
      intro x hbx hxN
      have hbxR:(b:ℝ) ≤ x:=by exact_mod_cast hbx
      have hxNR:(x:ℝ) ≤ N:=by exact_mod_cast hxN
      by_cases hxa:x ≤ a
      · by_cases hxb:x=b
        · subst x
          rw [hEqb]
          linarith [mul_pos hη hB]
        · have hG:g N < g x:=by
            by_contra! h
            have hxS:x∈S:=Finset.mem_filter.mpr ⟨by simp;omega,h⟩
            have H:=hMax x hxS
            dsimp at H
            omega
          dsimp[g] at hG
          have H:=mul_le_mul_of_nonneg_right hsb (sub_nonneg.mpr hxNR)
          linarith [mul_pos hη hB]
      · have H:=hGood x (by omega) hxN
        have h1:=mul_le_mul_of_nonneg_right (hst.le.trans hsb) (sub_nonneg.mpr hxNR)
        have h2:=mul_le_mul_of_nonneg_left (show (N:ℝ)-a ≤ (N:ℝ)-b by exact sub_le_sub_left (by exact_mod_cast hba) _) hη.le
        linarith
    · let Q:=Finset.range (a+1)
      have hQ0:Q.Nonempty:=⟨0,by simp[Q]⟩
      obtain ⟨b,hb,hMin⟩:=Finset.exists_min_image Q g hQ0
      have hba:b ≤ a:=by simpa [Q] using hb
      have hb1:b < N:=hba.trans_lt ha
      have hB:0 < (N:ℝ)-b:=sub_pos.mpr (by exact_mod_cast hb1)
      have hNG:g N < g b:=by
        by_contra! H
        exact hS0 ⟨b,Finset.mem_filter.mpr ⟨hb,H⟩⟩
      have hsb:wwDyadicTailSlope N f b < t:=by
        apply (div_lt_iff₀ hB).2
        dsimp[g] at hNG;linarith
      have hEqb:=wwDyadicTailSlope_identity f hb1
      have hbaR:(b:ℝ) ≤ a:=by exact_mod_cast hba
      have hsb':wwDyadicTailSlope N f a ≤ wwDyadicTailSlope N f b:=by
        have H:=hMin a (by simp [Q])
        dsimp[g] at H
        have h1:=mul_le_mul_of_nonneg_right hst.le (sub_nonneg.mpr hbaR)
        apply le_of_mul_le_mul_right _ hB
        nlinarith only [H,h1,hEq,hEqb]
      refine ⟨b,hb1,hLen.trans (by linarith),hS.trans hsb',?_,Or.inr ?_⟩
      · intro x hbx hxN
        have hbxR:(b:ℝ) ≤ x:=by exact_mod_cast hbx
        have hxNR:(x:ℝ) ≤ N:=by exact_mod_cast hxN
        by_cases hxa:x ≤ a
        · have H:=hMin x (by simp[Q];omega)
          dsimp[g] at H
          have h3:=mul_le_mul_of_nonneg_right hsb.le (sub_nonneg.mpr hbxR)
          nlinarith only [H,hEqb,h3,mul_pos hη hB]
        · have H:=hGood x (by omega) hxN
          have h1:=mul_le_mul_of_nonneg_right hsb' (sub_nonneg.mpr hxNR)
          have h2:=mul_le_mul_of_nonneg_left (show (N:ℝ)-a ≤ (N:ℝ)-b by linarith) hη.le
          linarith
      · intro x hx
        exact hMin x (by simp[Q];omega)

end
end R532
