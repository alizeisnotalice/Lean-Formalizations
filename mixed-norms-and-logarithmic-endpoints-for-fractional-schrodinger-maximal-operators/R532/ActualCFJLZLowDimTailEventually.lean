module
public import R532.ActualCFJLZParentProductBroad

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff

theorem cfjlzTail_power_eventually (b L C a:ℝ)(hb:0<b)(hL:0<L)(hC:0≤C)(ha:0≤a)
    (hExp:102≤b*a):
    ∀ᶠ K:ℝ in atTop,∀H:ℝ,0<H→K^b/L≤H→C*K*H^(-a)≤K^(-100:ℝ):=by
  filter_upwards [eventually_ge_atTop (max 1 (C*L^a))] with K hK H hH hHK
  have hK1:1≤K:=(le_max_left _ _).trans hK
  have hK0:0<K:=by linarith
  have hP:H^(-a)≤(K^b/L)^(-a):=Real.rpow_le_rpow_of_nonpos (by positivity) hHK (by linarith)
  have he:(K^b/L)^(-a)=L^a*K^(-b*a):=by
    rw [Real.div_rpow (Real.rpow_nonneg hK0.le _) hL.le,←Real.rpow_mul hK0.le,Real.rpow_neg hL.le]
    simp [div_eq_mul_inv,mul_comm]
  have hA:C*L^a≤K:=(le_max_right _ _).trans hK
  calc
    _≤C*K*(K^b/L)^(-a):=mul_le_mul_of_nonneg_left hP (by positivity)
    _=C*L^a*(K*K^(-b*a)):=by rw [he];ring
    _≤K*(K*K^(-b*a)):=mul_le_mul_of_nonneg_right hA (by positivity)
    _=K^(1:ℝ)*(K^(1:ℝ)*K^(-b*a)):=by rw [Real.rpow_one]
    _=K^(2-b*a):=by rw [←Real.rpow_add hK0,←Real.rpow_add hK0];congr 1;ring
    _≤_:=Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)

theorem cfjlzDiscardedTail_eventually (b L V ω₀ B:ℝ)(hb:0<b)(hL:0<L)(hV:0≤V)(hω:0<ω₀)(hB:0≤B)
    (Cphase Ctest:ℕ→ℝ)(c:ℝ)(hC:∀j,0≤Cphase j)(hCT:∀j,0≤Ctest j)
    (hC₀:9*Cphase 2/2≤Cphase 0)(hC₁:3*Cphase 2≤Cphase 1)(hVphase:Cphase 1≤V):
    ∃N:ℕ,1<N∧20≤ω₀*N∧
      ∀ᶠ K:ℝ in atTop,∀(T:BetaFrequencyTree)(h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)
      (hEn:(∫ξ,‖h ξ‖^2)≤B^2)
      (φ:ℝ→ℝ)(hφM:Measurable φ)(hφ:ActualCFJLZPhaseClass Cphase c φ)(m:ℝ→ℂ)(hm:ContDiff ℝ ∞ m)
      (W k:ℝ),16≤T.H→T.H≤K→K^b/L≤T.H→W=K^2/T.H→1≤k→k≤K→
      (∀j≤N,∀ξ,‖iteratedDeriv j m ξ‖≤Ctest j*k^j)→
      ∀(o z:Plane),|z.2|≤K^2→∀F:Finset ℕ,F⊆T.freqKeys→
      (∑i∈F,‖actualPhaseEvolution φ (fun ξ=>(cfjlzPartition (T.H*(ξ-T.freq i)):ℂ)*h ξ) m z-
            ∑l∈cfjlzRetainedAt o T W V ω₀ φ i z,actualPhaseEvolution φ (cfjlzTubeFrequency T h W i l) m z‖)≤K^(-100:ℝ):=by
  obtain ⟨n,hn⟩:=exists_nat_gt (max (20/ω₀) (102/(b*ω₀)))
  let N:=n+2
  have hN1:1<N:=by unfold N;omega
  have hN2:20≤ω₀*N:=by
    have H:(20/ω₀)<n:=(le_max_left _ _).trans_lt hn
    have H':20< (n:ℝ)*ω₀:=(div_lt_iff₀ hω).mp H
    unfold N
    push_cast
    nlinarith
  have hExp:102≤b*(ω₀*(N-1:ℕ)):=by
    have H:102/(b*ω₀)<n:=(le_max_right _ _).trans_lt hn
    have H':102< (n:ℝ)*(b*ω₀):=(div_lt_iff₀ (mul_pos hb hω)).mp H
    have hn':((N-1:ℕ):ℝ)=(n:ℝ)+1:=by unfold N;norm_cast
    rw [hn']
    nlinarith only [H',mul_nonneg hb.le hω.le]
  let D:=∑j∈Finset.range (N+1),Ctest j
  have hD:0≤D:=Finset.sum_nonneg (fun j _=>hCT j)
  obtain ⟨C,hC',h⟩:=cfjlzDiscardedTail_sum N hN1.le D B V ω₀ hD hB hV hω.le Cphase c hC hC₀ hC₁ hVphase
  refine ⟨N,hN1,hN2,?_⟩
  filter_upwards [cfjlzTail_power_eventually b L C (ω₀*(N-1:ℕ)) hb hL hC' (by positivity) hExp] with K hPower T h0 hh hLp hEn φ hφM hφ m hm W k hH hHK hHK' hWdef hk hkK hMD o z hTime F hF
  have hMD':∀j≤N,∀ξ,‖iteratedDeriv j m ξ‖≤D*k^j:=by
    intro j hj ξ
    exact (hMD j hj ξ).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _=>hCT j) (Finset.mem_range.mpr (by omega))) (pow_nonneg (by linarith) _))
  apply (h T h0 hh hLp hEn φ hφM hφ m hm K W k hH hHK hWdef hk hkK hMD' o z hTime F hF).trans
  rw [←Real.rpow_mul_natCast T.H_pos.le,←Real.rpow_neg T.H_pos.le]
  exact hPower T.H T.H_pos hHK'

end R532.CFJLZSelection
