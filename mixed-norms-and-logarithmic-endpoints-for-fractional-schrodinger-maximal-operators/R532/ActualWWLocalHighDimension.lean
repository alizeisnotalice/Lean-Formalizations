module
public import R532.ActualWWLocalProjectConfiguration

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

/-- Actual high-dimensional local Furstenberg gain (WW Lemma 3.5)
with all logarithmic factors explicit. The original fine row count is
retained under actual local tube projection; neither induced relative
nonconcentration nor coarse tube count is assumed. -/
theorem actual_WW_local_high_dimension {s₀ ε:ℝ}(hs₀:0 < s₀)(hs₁:s₀  ≤  1)(hε:0 < ε):
    ∃a:ℝ,0 < a ∧ ∀C₀:ℕ,1 ≤ C₀ → ∃c:ℝ,0 < c ∧ ∃N₀:ℕ,
      ∀n m:ℕ,N₀ ≤ m → ∀q:GridPoint,∀s t A B C:ℝ,
        s₀ ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 2 → 2 ≤ s+t → 1 ≤ A → 0 ≤ B → C+4 ≤ C₀ → 
        ∀M:ℕ,0 < M → ∀D:NiceConfig (n+m) s A C M,
        (∀p∈D.P,coarseLabel m p=q) → 
        pointNC (delta m) t B (D.P.image (localLabel m)) → 
        4*A*(Nat.log 2 M+1) ≤ (delta m)^(-a) → 
        B*(Nat.log 2 M+1) ≤ (delta m)^(-a) → 
        (c/(2*(Nat.log 2 M+1)))*(delta m)^(-1+ε) ≤ (D.U.card:ℝ)/M:=by
  obtain ⟨a,ha,H⟩:=actual_RW_nice_uniform_all_C hs₀ hs₁ hε
  refine ⟨a,ha,?_⟩
  intro C₀ hC₀
  obtain ⟨c,hc,N,HN⟩:=H C₀ hC₀
  refine ⟨c,hc,N,?_⟩
  intro n m hm q s t A B C hs hs1 ht ht2 hst hA hB hC M hM D hP hNC hAa hBa
  obtain ⟨k,hk,F,hF,hRatio⟩:=ww_actual_local_project_configuration n m q (hs₀.le.trans hs) hs1 (zero_le_one.trans hA) hB hM D hP hNC
  have hF' := pointNC_enlarge (delta_pos m) hBa hF
  have H:=HN m hm s t (4*A*((Nat.log 2 M:ℝ)+1)) (C+2) hs hs1 ht ht2 (by nlinarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 M)])
    hAa (by linarith) k hk F hF'
  have hExp:rwFurstenbergExponent s t=1:=by
    unfold rwFurstenbergExponent
    rw [min_eq_right (by linarith : 1 ≤ (s+t)/2),min_eq_right (by linarith : 1 ≤ t)]
  rw [hExp] at H
  have h:=H.trans hRatio
  have hL:0 < (2:ℝ)*((Nat.log 2 M:ℝ)+1):=by positivity
  apply (mul_le_mul_iff_of_pos_left hL).1
  exact (by field_simp [hL.ne'] <;> ring : 
    (2:ℝ)*((Nat.log 2 M:ℝ)+1)*(c/(2*(Nat.log 2 M+1))*(delta m)^(-1+ε))=
      c*(delta m)^(-1+ε)) ▸ h

end
end R532.OS29
