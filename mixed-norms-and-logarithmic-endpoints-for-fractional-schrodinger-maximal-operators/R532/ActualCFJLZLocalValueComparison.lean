module
public import R532.ActualCFJLZProjectionTileSum

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset Filter FourierTransform
open scoped Classical BigOperators ENNReal NNReal Topology FourierTransform ContDiff

theorem actual_localization_value_comparison (e:ℝ)(he:0<e)
    (Cphase:ℕ → ℝ)(hC:∀j,0 ≤ Cphase j):
    ∀ᶠK:ℝ in atTop,∀(φ:ℝ → ℝ)(hφ:ContDiff ℝ ∞ φ)(c:ℝ),ActualCFJLZPhaseClass Cphase c φ → 
      ∀k:ℝ,1 ≤ k → k ≤ K → ∀(z:Plane)(X₀:ℝ),|z.2| ≤ k^2 → |z.1-X₀| ≤ k^2 → 
      ∀(h:FrequencyL2),‖h‖ ≤ 1 → (∀ᵐ ξ∂volume,ξ ∈ Icc (-(1/2):ℝ) (1/2)∨h ξ=0) → 
      K^(-21:ℝ) ≤ ‖actualPhaseEvolution φ h (fun _=>1) z‖ → 
      ‖actualPhaseEvolution φ h (fun _=>1) z‖ ≤ 2*‖actualPhaseEvolution φ (actualLocalizedFrequency h X₀ (2*K^e*k^2)) (fun _=>1) z‖:=by
  obtain ⟨n,hn⟩:=exists_nat_gt (102/e)
  let N:=n+1
  have hN:1 ≤ N:=by unfold N;omega
  have hExp:102 ≤ e*((N:ℝ)-1):=by
    have H:102<(n:ℝ)*e:=(div_lt_iff₀ he).mp hn
    unfold N
    push_cast
    linarith
  let M:=∑j ∈ Finset.range (N+1),Cphase j
  have hM:0 ≤ M:=Finset.sum_nonneg (fun j _=>hC j)
  obtain ⟨C,hC0,hErr⟩:=actual_localization_far_error_fixed_order N hN e 1 M he (by norm_num) hM hExp
  have hLarge:∀ᶠK:ℝ in atTop,2*C ≤ K^(79:ℝ):=(tendsto_rpow_atTop (by norm_num:0<(79:ℝ))).eventually (eventually_ge_atTop _)
  filter_upwards [hLarge,eventually_ge_atTop (1:ℝ)] with K hLarge hK φ hφ c hClass k hk hkK z X₀ hT hX h hh hSup hLow
  have hK0:0<K:=by linarith
  have hPhase:∀x ∈ Icc (-1:ℝ) 1,∀j:ℕ,1 ≤ j → j ≤ N → |iteratedDeriv j φ x| ≤ M:=by
    intro x hx j hj hjN
    have hx':x ∈ phaseDomain:=⟨by linarith [hx.1],by linarith [hx.2]⟩
    exact (hClass.bounds j x hx').trans (Finset.single_le_sum (fun j _=>hC j) (Finset.mem_range.mpr (by omega)))
  have hOne:∀j ≤ N,∀x ∈ Icc (-1:ℝ) 1,‖iteratedDeriv j (fun _:ℝ=>(1:ℂ)) x‖ ≤ 1*k^j:=by
    intro j hj x hx
    by_cases he:j=0
    · simp [he]
    · simp [iteratedDeriv_const,he]
      positivity [show 0 ≤ k by linarith]
  have H:=hErr φ hφ (fun _=>1) contDiff_const K k hK hk hkK z X₀ hT hX hOne hPhase h hSup
  have Hlarge:2*(C*K^(-100:ℝ)) ≤ K^(-21:ℝ):=by
    have Hh:=mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hK0.le (-100))
    rw [←Real.rpow_add hK0,show (79:ℝ)+(-100)=-21 by norm_num] at Hh
    nlinarith only [Hh]
  have Herr:=H.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (mul_nonneg hC0 (Real.rpow_nonneg hK0.le (-100))))
  have Hnorm:=norm_sub_norm_le (actualPhaseEvolution φ h (fun _=>1) z)
    (actualPhaseEvolution φ (actualLocalizedFrequency h X₀ (2*K^e*k^2)) (fun _=>1) z)
  linarith only [Herr,Hlarge,hLow,Hnorm]

end R532.CFJLZSelection
