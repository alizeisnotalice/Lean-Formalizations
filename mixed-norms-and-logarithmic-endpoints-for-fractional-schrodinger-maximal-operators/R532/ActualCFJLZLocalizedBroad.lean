module
public import R532.ActualCFJLZBroadMeasure

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset Filter FourierTransform
open scoped Classical BigOperators ENNReal NNReal Topology FourierTransform ContDiff
set_option maxHeartbeats 1000000

theorem eventual_broad_local_error_scales (γ b C:ℝ)(hγ:0<γ)(hb:0<b)(hC:0 ≤ C):
    ∃k₀:ℝ,2 ≤ k₀∧∀k r:ℝ,k₀ ≤ k → 0<r → r ≤ k^(-b) → 
      r^γ ≤ 1/2∧C*r^(2*γ) ≤ 1:=by
  have hPow:0<b*γ:=mul_pos hb hγ
  have hLim:=tendsto_rpow_atTop hPow
  have H:∀ᶠk:ℝ in atTop,max 2 C ≤ k^(b*γ):=hLim.eventually (eventually_ge_atTop _)
  obtain ⟨k₁,hk₁⟩:=eventually_atTop.mp H
  refine ⟨max 2 k₁,le_max_left _ _,?_⟩
  intro k r hk hr hR
  have hk':k₁ ≤ k:=(le_max_right _ _).trans hk
  have hK2:2 ≤ k:=(le_max_left _ _).trans hk
  have hk0:0<k:=by linarith
  have H':max 2 C ≤ k^(b*γ):=hk₁ k hk'
  have hMain:r^γ ≤ 1/k^(b*γ):=by
    have h:=Real.rpow_le_rpow hr.le hR hγ.le
    rwa [←Real.rpow_mul hk0.le,show -b*γ= -(b*γ) by ring,Real.rpow_neg hk0.le,←one_div] at h
  have hM:0<k^(b*γ):=Real.rpow_pos_of_pos hk0 _
  have hHalf:r^γ ≤ 1/2:=hMain.trans (one_div_le_one_div_of_le (by norm_num) ((le_max_left _ _).trans H'))
  have hCcap:C ≤ k^(b*γ):=(le_max_right _ _).trans H'
  refine ⟨hHalf,?_⟩
  have H1:C*r^γ ≤ 1:=by
    calc
      _ ≤ C*(1/k^(b*γ)):=mul_le_mul_of_nonneg_left hMain hC
      _=C/k^(b*γ):=by ring
      _ ≤ 1:=(div_le_iff₀ hM).mpr (by simpa using hCcap)
  rw [show 2*γ=γ+γ by ring,Real.rpow_add hr,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right H1 (Real.rpow_nonneg hr.le γ)).trans (by linarith only [hHalf])

theorem robust_broad_triangle (P Δ r γ:ℝ)(hP:0<P)(hΔ:0 ≤ Δ)(hr:0<r)
    (hrγ:r^γ ≤ 1/2)(hsmall:4*Δ ≤ r^γ*P)
    (u v:ℂ)(hVal:P=‖u‖)(hErr:‖u-v‖ ≤ Δ)
    (f g:ℂ)(hTest:‖f‖ ≤ r^(2*γ)*P)(hTestErr:‖f-g‖ ≤ Δ):
    P/2 ≤ ‖v‖∧‖g‖ ≤ r^γ*‖v‖:=by
  have hRg:0 ≤ r^γ:=Real.rpow_nonneg hr.le _
  have hV:P-Δ ≤ ‖v‖:=by have H:=norm_sub_norm_le u v;rw [←hVal] at H;linarith
  have hG:‖g‖ ≤ ‖f‖+Δ:=by
    have H:=norm_sub_norm_le g f
    rw [norm_sub_rev] at H
    linarith
  have hT:‖g‖ ≤ (r^γ)^2*P+Δ:=by
    have hEq:r^(2*γ)=(r^γ)^2:=by rw [show 2*γ=γ+γ by ring,Real.rpow_add hr,pow_two]
    rw [hEq] at hTest
    linarith only [hG,hTest]
  have hΔB:Δ ≤ P/8:=by nlinarith only [hsmall,mul_le_mul_of_nonneg_right hrγ hP.le]
  refine ⟨by linarith,?_⟩
  calc
    _ ≤ (r^γ)^2*P+Δ:=hT
    _ ≤ r^γ*(P-Δ):=by
      nlinarith only [mul_le_mul_of_nonneg_left hrγ (mul_nonneg hRg hP.le),mul_le_mul_of_nonneg_right hrγ hΔ,hsmall,hΔ]
    _ ≤ _:=mul_le_mul_of_nonneg_left hV hRg

/-- The actual local broad geometry obtained after the true physical
spatial localization. The Stieltjes upper with gain r^(4γ) is supplied
by an independent actual theorem. The constants are uniform in tests. -/
theorem actual_localized_broad_from_dyadic (γ b e Craw:ℝ)
    (hγ:0<γ)(hγ':γ<79)(hb:0<b)(he:0<e)(hRawC:0 ≤ Craw)
    (Cphase Ctest:ℕ → ℝ)(hCphase:∀j,0 ≤ Cphase j)(hCtest:∀j,0 ≤ Ctest j):
    ∃k₀:ℝ,2 ≤ k₀∧∀ᶠK:ℝ in atTop,
      ∀(φ:ℝ → ℝ)(hφ:ContDiff ℝ ∞ φ)(c:ℝ),ActualCFJLZPhaseClass Cphase c φ → 
      ∀(k:ℝ),k₀ ≤ k → k ≤ K → ∀(z:Plane)(X₀:ℝ)(Q:Set Plane),z ∈ Q → 
        |z.2| ≤ k^2 → |z.1-X₀| ≤ k^2 → ∀(h:FrequencyL2),‖h‖ ≤ 1 → 
        (∀ᵐ ξ∂volume,ξ ∈ Icc (-(1/2):ℝ) (1/2)∨h ξ=0) → 
        ∀P:ℝ,K^(-21:ℝ) ≤ P → P=‖actualPhaseEvolution φ h (fun _=>1) z‖ → 
        (∀m r,ActualBroadTest k b Ctest m r → ‖actualPhaseEvolution φ h m z‖ ≤ Craw*r^(4*γ)*P) → 
        z ∈ actualBroadSet φ (actualLocalizedFrequency h X₀ (2*K^e*k^2)) Q k b γ Ctest ∧
        P/2 ≤ ‖actualPhaseEvolution φ (actualLocalizedFrequency h X₀ (2*K^e*k^2)) (fun _=>1) z‖:=by
  obtain ⟨k₀,hk₀,hScale⟩:=eventual_broad_local_error_scales γ b Craw hγ hb hRawC
  refine ⟨k₀,hk₀,?_⟩
  obtain ⟨n,hn⟩:=exists_nat_gt (102/e)
  let N:=n+1
  have hN:1 ≤ N:=by unfold N;omega
  have hExp:102 ≤ e*((N:ℝ)-1):=by
    have H:102<(n:ℝ)*e:=(div_lt_iff₀ he).mp hn
    unfold N
    push_cast
    linarith
  let D:=1+∑j ∈ Finset.range (N+1),Ctest j
  let M:=∑j ∈ Finset.range (N+1),Cphase j
  have hD:0 ≤ D:=by unfold D;linarith [Finset.sum_nonneg (s:=Finset.range (N+1)) (fun j _=>hCtest j)]
  have hM:0 ≤ M:=Finset.sum_nonneg (fun j _=>hCphase j)
  have hD1:1 ≤ D:=by unfold D;linarith [Finset.sum_nonneg (s:=Finset.range (N+1)) (fun j _=>hCtest j)]
  have hDtest:∀j ≤ N,Ctest j ≤ D:=by
    intro j hj
    have H:Ctest j≤∑i∈Finset.range (N+1),Ctest i:=Finset.single_le_sum (fun j _=>hCtest j) (Finset.mem_range.mpr (by omega))
    unfold D
    linarith
  obtain ⟨C,hC,hErr⟩:=actual_localization_far_error_fixed_order N hN e D M he hD hM hExp
  have hKbig:∀ᶠK:ℝ in atTop,4*C ≤ K^(79-γ):=(tendsto_rpow_atTop (sub_pos.mpr hγ')).eventually (eventually_ge_atTop _)
  filter_upwards [hKbig,eventually_ge_atTop (1:ℝ)] with K hKbig hK φ hφ c hClass k hk hkK z X₀ Q hz hT hX h hh hSup P hP hVal hRaw
  have hK0:0<K:=by linarith
  have hk2:2 ≤ k:=hk₀.trans hk
  have hk0:0<k:=by linarith
  have hP0:0<P:=(Real.rpow_pos_of_pos hK0 _).trans_le hP
  let Δ:=C*K^(-100:ℝ)
  let R:=2*K^e*k^2
  let H:=actualLocalizedFrequency h X₀ R
  have hPhase:∀x ∈ Icc (-1:ℝ) 1,∀j:ℕ,1 ≤ j → j ≤ N → |iteratedDeriv j φ x| ≤ M:=by
    intro x hx j hj hjN
    have hx':x ∈ phaseDomain:=⟨by linarith [hx.1],by linarith [hx.2]⟩
    exact (hClass.bounds j x hx').trans (Finset.single_le_sum (fun j _=>hCphase j) (Finset.mem_range.mpr (by omega)))
  have hΔ0:0 ≤ Δ:=by unfold Δ;positivity
  have hΔS:4*Δ ≤ K^(-γ)*P:=by
    have HH:=mul_le_mul_of_nonneg_right hKbig (Real.rpow_nonneg hK0.le (-100))
    rw [←Real.rpow_add hK0,show 79-γ+(-100)=-γ+(-21) by ring,Real.rpow_add hK0] at HH
    exact (show 4*Δ ≤ K^(-γ)*K^(-21:ℝ) by unfold Δ; nlinarith only [HH]).trans
      (mul_le_mul_of_nonneg_left hP (Real.rpow_nonneg hK0.le _))
  have hDelta (m:ℝ → ℂ)(hm:ContDiff ℝ ∞ m)
      (hM:∀j ≤ N,∀x ∈ Icc (-1:ℝ) 1,‖iteratedDeriv j m x‖ ≤ D*k^j):
      ‖actualPhaseEvolution φ h m z-actualPhaseEvolution φ H m z‖ ≤ Δ:=by
    have Hh:=hErr φ hφ m hm K k hK (by linarith:1 ≤ k) hkK z X₀ hT hX hM hPhase h hSup
    exact Hh.trans (show Δ*‖h‖≤Δ by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hΔ0)
  have hValErr:‖actualPhaseEvolution φ h (fun _=>1) z-actualPhaseEvolution φ H (fun _=>1) z‖ ≤ Δ:=by
    apply hDelta _ contDiff_const
    intro j hj x hx
    by_cases h0:j=0
    · subst j;simpa using hD1
    · simp [iteratedDeriv_const,h0]
      positivity
  have hKγ:K^(-γ) ≤ 1:=Real.rpow_le_one_of_one_le_of_nonpos hK (by linarith)
  have hHalf:P/2 ≤ ‖actualPhaseEvolution φ H (fun _=>1) z‖:=by
    have hA:=norm_sub_norm_le (actualPhaseEvolution φ h (fun _=>1) z) (actualPhaseEvolution φ H (fun _=>1) z)
    rw [←hVal] at hA
    nlinarith only [hA,hValErr,hΔS,mul_le_mul_of_nonneg_right hKγ hP0.le,hΔ0,hP0]
  refine ⟨⟨hz,?_⟩,hHalf⟩
  intro m r hm
  have hr:0<r:=(inv_pos.mpr hk0).trans_le hm.scaleLower
  have hSR:=hScale k r hk hr hm.scaleUpper
  have hTest:‖actualPhaseEvolution φ h m z‖ ≤ r^(2*γ)*P:=by
    apply (hRaw m r hm).trans
    rw [show 4*γ=2*γ+2*γ by ring,Real.rpow_add hr,←mul_assoc]
    have H1:=mul_le_mul_of_nonneg_right hSR.2 (Real.rpow_nonneg hr.le (2*γ))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right H1 hP0.le
  have hTestErr:=hDelta m hm.smooth (fun j hj x _=>(hm.derivativeSup j x).trans
    (mul_le_mul_of_nonneg_right (hDtest j hj) (pow_nonneg hk0.le _)))
  have hRmin:1/K ≤ r:=(one_div_le_one_div_of_le hk0 hkK).trans (by simpa [one_div] using hm.scaleLower)
  have hRg:K^(-γ) ≤ r^γ:=by
    rw [Real.rpow_neg hK0.le,←Real.inv_rpow hK0.le]
    exact Real.rpow_le_rpow (inv_nonneg.mpr hK0.le) (by simpa [one_div] using hRmin) hγ.le
  exact (robust_broad_triangle P Δ r γ hP0 hΔ0 hr hSR.1
    (hΔS.trans (mul_le_mul_of_nonneg_right hRg hP0.le))
    _ _ hVal hValErr _ _ hTest hTestErr).2

end R532.CFJLZSelection
