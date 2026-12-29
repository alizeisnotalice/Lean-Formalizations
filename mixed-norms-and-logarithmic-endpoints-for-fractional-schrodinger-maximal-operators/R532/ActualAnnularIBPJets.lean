module
public import R532.ActualAnnularReciprocalJets

@[expose] public section
namespace R532
open Set MeasureTheory Filter
open scoped BigOperators ContDiff Topology
noncomputable section

def annularIBPAmp (A v:ℝ→ℂ):ℕ→ℝ→ℂ
  | 0=>A
  | n+1=>deriv (fun x=>annularIBPAmp A v n x*v x)

theorem annularIBPAmp_smooth (A v:ℝ→ℂ)(U:Set ℝ)(hU:IsOpen U)
    (hA:ContDiffOn ℝ ∞ A U)(hv:ContDiffOn ℝ ∞ v U)(n:ℕ):
    ContDiffOn ℝ ∞ (annularIBPAmp A v n) U:=by
  induction n with
  | zero=>exact hA
  | succ n ih=>
    exact (ih.mul hv).deriv_of_isOpen hU (by simp)

theorem annularIBPAmp_zero_nhds (A v:ℝ→ℂ)(n:ℕ)(x:ℝ)(h:A=ᶠ[𝓝 x] 0):
    annularIBPAmp A v n=ᶠ[𝓝 x] 0:=by
  induction n with
  | zero=>exact h
  | succ n ih=>
    have H:(fun y=>annularIBPAmp A v n y*v y)=ᶠ[𝓝 x] 0:=by
      filter_upwards [ih] with y hy
      simp[hy]
    simpa [annularIBPAmp,deriv_const] using H.deriv

theorem annular_product_jet_bound (A v:ℝ→ℂ)(U:Set ℝ)(hU:IsOpen U)
    (hA:ContDiffOn ℝ ∞ A U)(hv:ContDiffOn ℝ ∞ v U)(B C:ℝ)(hB:0≤B)(hC:0≤C)
    (k:ℕ)(x:ℝ)(hx:x∈U)
    (hAB:∀j≤k,‖iteratedDeriv j A x‖≤B)(hvC:∀j≤k,‖iteratedDeriv j v x‖≤C):
    ‖iteratedDeriv k (fun y=>A y*v y) x‖≤(2:ℝ)^k*B*C:=by
  change ‖iteratedDeriv k (A*v) x‖≤_
  rw[iteratedDeriv_mul (((hA x hx).contDiffAt (hU.mem_nhds hx)).of_le (by simp))
    (((hv x hx).contDiffAt (hU.mem_nhds hx)).of_le (by simp))]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g:=fun j=>(k.choose j:ℝ)*B*C) (fun j hj=>?_)).trans_eq ?_)
  · have hj':j≤k:=Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw[norm_mul,norm_mul,Complex.norm_natCast]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hAB j hj') (Nat.cast_nonneg _)) (hvC (k-j) (Nat.sub_le _ _))
      (norm_nonneg _) (by positivity)
  · rw[←Finset.sum_mul,←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]

/-- Explicit upper bound for every stage n and derivative k with
n+k≤N; all derivatives used are from the same initial finite budget. -/
theorem annularIBPAmp_bound (N:ℕ)(B C:ℝ)(hB:0≤B)(hC:0≤C)
    (U:Set ℝ)(hU:IsOpen U)(A v:ℝ→ℂ)
    (hA:ContDiffOn ℝ ∞ A U)(hv:ContDiffOn ℝ ∞ v U)
    (hAB:∀k≤N,∀x∈U,‖iteratedDeriv k A x‖≤B)
    (hvC:∀k≤N,∀x∈U,‖iteratedDeriv k v x‖≤C):
    ∀n k:ℕ,n+k≤N→∀x∈U,‖iteratedDeriv k (annularIBPAmp A v n) x‖≤B*((2:ℝ)^N*C)^n:=by
  intro n
  induction n with
  | zero=>intro k hnk x hx;simpa [annularIBPAmp] using hAB k (by omega) x hx
  | succ n ih=>
    intro k hnk x hx
    have hS:=annularIBPAmp_smooth A v U hU hA hv n
    have H:=annular_product_jet_bound (annularIBPAmp A v n) v U hU hS hv
      (B*((2:ℝ)^N*C)^n) C (by positivity) hC (k+1) x hx
      (fun j hj=>ih j (by omega) x hx) (fun j hj=>hvC j (by omega) x hx)
    change ‖iteratedDeriv k (deriv (fun y=>annularIBPAmp A v n y*v y)) x‖≤_
    rw[←iteratedDeriv_succ']
    refine H.trans ?_
    have hPow:(2:ℝ)^(k+1)≤(2:ℝ)^N:=pow_le_pow_right₀ (by norm_num) (by omega)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow (by positivity)) hC).trans_eq (by rw[pow_succ];ring)
end
end R532
