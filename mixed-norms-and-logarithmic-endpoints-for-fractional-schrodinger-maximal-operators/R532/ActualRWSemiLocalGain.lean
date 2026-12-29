module
public import R532.ActualRWStructuredCosts

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section

def RWSemiLocalGain (s γ ε C₀ c:ℝ) (N₀:ℕ):Prop:=
  ∀n ≥ N₀,∀t A C:ℝ,s ≤ t → t ≤ 2-s → 1 ≤ A → A ≤ (delta n)^(-γ) →
    C+2 ≤ C₀ → ∀M:ℕ,0 < M → ∀D:NiceConfig n s A C M,
    (delta n)^(γ-t) ≤ (D.P.card:ℝ) → (D.P.card:ℝ) ≤ (delta n)^(-t) →
    (∀j ≤ n,∀q:GridPoint,((D.P.filter (fun p=> R532.rwParent (2^(n-j)) p=q)).card:ℝ) ≤ (delta n)^(-γ)*max ((R532.rwScale 2 j)^(2-s)*D.P.card) ((R532.rwScale 2 j/delta n)^s)) →
    c*(delta n)^(-(s+t)/2+ε) ≤ (D.U.card:ℝ)/M

theorem rw_actual_semi_local_gain {s ε γ:ℝ} {e J:ℕ}(hs:0 ≤ s)(hs1:s ≤ 1)
    (he:32 ≤ e)(hγ:γ ≤ (1/(e:ℝ))^2)(hε:9/(e:ℝ)+3*(1/(e:ℝ))^2/2 ≤ ε):
    ∃c:ℝ,0 < c ∧ ∃N:ℕ,RWSemiLocalGain s γ ε J c N:=by
  obtain ⟨c,hc,N,H⟩:=rw_actual_multiscale_semiblock e J he
  let η:ℝ:=1/(e:ℝ)
  refine ⟨c,hc,N,?_⟩
  intro n hn t A C ht ht2 hA hAN hC M hM D hLo hUp hSemi
  have hW:(delta n)^(-γ) ≤ (delta n)^(-η^2):=
    Real.rpow_le_rpow_of_exponent_ge (delta_pos n) (delta_le_one n) (by linarith)
  have hD:(delta n)^(η^2-t) ≤ (D.P.card:ℝ):=
    (Real.rpow_le_rpow_of_exponent_ge (delta_pos n) (delta_le_one n) (by linarith : γ-t ≤ η^2-t)).trans hLo
  have hS:∀j ≤ n,∀q:GridPoint,((D.P.filter (fun p=> R532.rwParent (2^(n-j)) p=q)).card:ℝ) ≤ (delta n)^(-η^2)*max ((R532.rwScale 2 j)^(2-s)*D.P.card) ((R532.rwScale 2 j/delta n)^s):=by
    intro j hj q
    exact (hSemi j hj q).trans (mul_le_mul_of_nonneg_right hW (le_trans
      (mul_nonneg (Real.rpow_nonneg (R532.rwScale_pos (by norm_num : 0 < 2) _).le _) (Nat.cast_nonneg _)) (le_max_left _ _)))
  have h:=H n hn s t A C hs hs1 ht ht2 hA (hAN.trans hW) hC M hM D hD hUp hS
  have hE:9*η+3*η^2/2 ≤ ε:=by
    dsimp [η]
    convert hε using 1 <;> ring
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (delta_pos n) (delta_le_one n)
    (by linarith : -(s+t)/2+9*η+3*η^2/2 ≤ -(s+t)/2+ε)) hc.le).trans h

theorem rwADLocalGain_shrink {s γ γ' ε C₀ c:ℝ}{N:ℕ}(hγ:γ' ≤ γ)
    (H:RWADLocalGain s γ ε C₀ c N):RWADLocalGain s γ' ε C₀ c N:=by
  intro n hn t A C ht ht2 hA hAN hC M hM D hLo hUp hReg
  have hW:(delta n)^(-γ') ≤ (delta n)^(-γ):=
    Real.rpow_le_rpow_of_exponent_ge (delta_pos n) (delta_le_one n) (by linarith)
  have hD:(delta n)^(γ-t) ≤ (D.P.card:ℝ):=
    (Real.rpow_le_rpow_of_exponent_ge (delta_pos n) (delta_le_one n) (by linarith : γ'-t ≤ γ-t)).trans hLo
  have hReg':R532.rwADRegularParent D.P n t ((delta n)^(-γ)):=by
    intro j hj k hk hjk q
    exact (hReg j hj k hk hjk q).trans (mul_le_mul_of_nonneg_right hW (Real.rpow_nonneg (div_nonneg
      (R532.rwScale_pos (by norm_num : 0 < 2) _).le (R532.rwScale_pos (by norm_num : 0 < 2) _).le) _))
  exact H n hn t A C ht ht2 hA (hAN.trans hW) hC M hM D hD hUp hReg'

end
end R532.OS29
