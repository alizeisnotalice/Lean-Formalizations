module
public import R532.ActualWWPadTransport

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

theorem ww_actual_delta_antitone {m n:ℕ}(h:m ≤ n):delta n ≤ delta m:=by
  rw[show n=m+(n-m) by omega];exact delta_add_le_left _ _

theorem ww_actual_delta_exponent_cross {m n:ℕ}{x y:ℝ}(h:(m:ℝ)*x ≤ (n:ℝ)*y):
    (delta n)^y ≤ (delta m)^x:=by
  rw[delta_rpow,delta_rpow]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [h]

theorem ww_actual_delta_exponent_cross_iff {m n:ℕ}{x y:ℝ}:
    (delta n)^y ≤ (delta m)^x ↔ (m:ℝ)*x ≤ (n:ℝ)*y:=by
  constructor
  · intro h
    rw[delta_rpow,delta_rpow] at h
    have H := (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp h
    linarith
  · exact ww_actual_delta_exponent_cross

/-- Exact subpower master bound. The terminal length fraction is
fixed before the block size, and all fixed constants are selected
after the block size. -/
theorem ww_actual_master_losses {τ ζ ξ:ℝ}(hτ:0 < τ)(hζ:0 < ζ)(hξ:0 ≤ ξ)(hξ':ξ ≤ τ*ζ/8):
    ∃w₀:ℕ,∀w≥w₀,∀A:ℝ,0 ≤ A → ∃N₀:ℕ,∀N≥N₀,∀b < N,
      τ*(N:ℝ) ≤ (N:ℝ)-b → 
      A*(((w*N:ℕ):ℝ)+3)^4  ≤  (delta (w*(N-b)))^(-ζ/8)  ∧ 
      (2*(2*w+1):ℝ)^(N-b+1)  ≤  (delta (w*(N-b)))^(-ζ/8)  ∧ 
      (delta (w*N))^(-ξ)  ≤  (delta (w*(N-b)))^(-ζ/8):=by
  obtain ⟨w₀,Hw⟩:=ww_actual_loss_ledger hτ (show 0 < ζ/8 by positivity)
  refine ⟨max w₀ 1,?_⟩
  intro w hw A hA
  have hw1:0 < w:=by omega
  obtain ⟨N₁,H₁⟩:=ww_actual_fixed_loss hτ (show 0 < ζ/8 by positivity) w hw1 A hA 4
  obtain ⟨N₂,H₂⟩:=Hw w ((le_max_left _ _).trans hw) 1 (by norm_num) 0
  refine ⟨max N₁ N₂,?_⟩
  intro N hN b hb hLen
  refine ⟨?_,?_,?_⟩
  · simpa only [show -(ζ/8)=-ζ/8 by ring] using H₁ N ((le_max_left _ _).trans hN) b hb hLen
  · simpa only [pow_zero,mul_one,one_mul,show -(ζ/8)=-ζ/8 by ring] using H₂ N ((le_max_right _ _).trans hN) b hb hLen
  · apply ww_actual_delta_exponent_cross
    have H:ξ*(N:ℝ) ≤ ζ/8*((N:ℝ)-b):=by
      calc
        _ ≤ (τ*ζ/8)*(N:ℝ):=mul_le_mul_of_nonneg_right hξ' (Nat.cast_nonneg _)
        _ ≤ _:=by nlinarith only [mul_le_mul_of_nonneg_left hLen (show 0 ≤ ζ/8 by positivity)]
    push_cast
    rw[Nat.cast_sub hb.le]
    nlinarith only [mul_le_mul_of_nonneg_left H (Nat.cast_nonneg (α:=ℝ) w)]

theorem ww_actual_gain_hierarchy {e η ν η₁ ζ L:ℝ}
    (he:0 < e)(hη:0 < η)(hν:0 < ν)(hη₁:0 < η₁)(hζ:0 < ζ)(hL:1 ≤ L)
    (hηcap:η ≤ (e/100)^2)(hνcap:ν ≤ e/20)
    (hη₁cap:η₁ ≤ η/100)(hζcap:ζ*(30*L+100) ≤ η₁*e/100)
    (he1:e ≤ 1):
    ν/4 ≤ e/2  ∧  η+ν ≤ e/2 ∧ η ≤ (Real.sqrt η/2)*(e/2-ν/4) ∧ 
    ζ*(30*L+60) ≤ e/2 ∧ ζ*(30*L+60) ≤ Real.sqrt η*e/4-η ∧ 
    ζ*(30*L+41) ≤ η₁*e/2 ∧ 5*ζ ≤ η-η₁ ∧ 4*ζ ≤ η ∧ 7*ζ ≤ η-2*η₁:=by
  have hs:=Real.sq_sqrt hη.le
  have hs0:=Real.sqrt_pos.2 hη
  have hs1:Real.sqrt η ≤ e/100:=le_of_sq_le_sq (by rwa[hs]) (by positivity)
  have hh:η ≤ Real.sqrt η*e/100:=by nlinarith only [hs,mul_le_mul_of_nonneg_left hs1 hs0.le]
  have hηe:η ≤ e/100:=by nlinarith [mul_le_mul_of_nonneg_right he1 (show 0 ≤ e by positivity)]
  have hη₁e:η₁ ≤ e/100:=hη₁cap.trans (by linarith)
  have hz:ζ ≤ η₁/100:=by
    have H:ζ ≤ ζ*(30*L+100):=le_mul_of_one_le_right hζ.le (by linarith)
    nlinarith only [H,hζcap,mul_le_mul_of_nonneg_left he1 (show 0 ≤ η₁/100 by positivity)]
  have hZ60:ζ*(30*L+60) ≤ η₁*e/100:=(mul_le_mul_of_nonneg_left (by linarith :30*L+60 ≤ 30*L+100) hζ.le).trans hζcap
  have hZ41:ζ*(30*L+41) ≤ η₁*e/100:=(mul_le_mul_of_nonneg_left (by linarith :30*L+41 ≤ 30*L+100) hζ.le).trans hζcap
  have hη₁es:η₁*e/100 ≤ η/100:=by nlinarith only [mul_le_mul_of_nonneg_left he1 hη₁.le,hη₁cap,hη.le]
  refine ⟨by linarith,by linarith,?_,?_,?_,?_,by linarith,by linarith,by linarith⟩
  · nlinarith only [hh,mul_le_mul_of_nonneg_left hνcap hs0.le,mul_nonneg hs0.le he.le]
  · nlinarith only [hZ60,hη₁es,hηe,he.le]
  · nlinarith only [hZ60,hη₁es,hh,mul_nonneg hs0.le he.le]
  · nlinarith only [hZ41,mul_nonneg hη₁.le he.le]

end
end R532.OS29
