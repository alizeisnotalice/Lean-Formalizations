module
public import R532.ActualRWUniformAD

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators
noncomputable section

/-- The OS23 local AD input is only needed for the genuine open
middle range. In particular s=1 has no AD obligation at all. -/
theorem rw_actual_theorem41_of_open_AD {s t ε:ℝ}(hs:0 < s)(hs1:s ≤ 1)(ht:0 < t)(ht2:t ≤ 2)(hε:0 < ε)
    (hAD:s < 1 → ∀u > 0,RWADInput s u):RWFurstenbergFixed s t ε:=by
  by_cases hs':s < 1
  · exact rw_actual_theorem41_of_AD hs hs1 ht ht2 hε (hAD hs')
  · have hsEq:s=1:=le_antisymm hs1 (le_of_not_gt hs')
    have hEx:t  ≤  s ∨ 2  ≤  s+t:=by rw [hsEq];by_cases h:t ≤ 1;exact Or.inl h;exact Or.inr (by linarith)
    obtain ⟨a,c,ha,hc,H⟩:=R532.rw_actual_theorem41_extremes_lower ε hε 1 (by norm_num)
    refine ⟨a,c,ha,hc,0,?_⟩
    intro n hn P hP R M hM hBox hInc hSlope hDeg hPG hTG
    have h:=H n s t hs hs1 ht ht2 hEx P hP R M hM
      (by simpa only [rwMulti_rwScale_delta] using hBox)
      (by simpa only [rwMulti_rwScale_delta] using hInc)
      (by simpa only [rwMulti_rwScale_delta] using hSlope)
      (fun p hp=> by rw [hDeg p hp,Nat.one_mul];exact ⟨le_rfl,le_rfl⟩)
      (by simpa only [rwMulti_rwScale_delta] using hPG)
      (by simpa only [rwMulti_rwScale_delta] using hTG)
    simpa only [rwMulti_rwScale_delta] using h

theorem rw_actual_uniform_of_open_AD {s₀ ε:ℝ}(hs₀:0 < s₀)(hs₁:s₀ ≤ 1)(hε:0 < ε)
    (hAD:∀s:ℝ,s₀ ≤ s → s < 1 → ∀u > 0,RWADInput s u):RWFurstenbergUniform s₀ ε:=
  rw_actual_uniform_parameters hs₀ hs₁ hε (fun s hs t ht ht2=>
    rw_actual_theorem41_of_open_AD (hs₀.trans_le hs.1) hs.2 ht ht2 (by linarith) (hAD s hs.1))

end
end R532.OS29
