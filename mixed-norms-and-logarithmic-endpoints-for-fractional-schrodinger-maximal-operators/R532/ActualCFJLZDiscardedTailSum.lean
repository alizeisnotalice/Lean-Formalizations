module
public import R532.ActualCFJLZDiscardedTail

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff

theorem cfjlzTube_total_row_le (T:BetaFrequencyTree)(h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)
    (W:ℝ)(hW:0<W)(i:ℕ)(hi:i∈T.freqKeys){B:ℝ}(hEn:(∫ξ,‖h ξ‖^2)≤B^2):
    (∑'l:ℤ,cfjlzTubeMass T h W i l)≤B^2:=by
  have H:=cfjlzTube_total_mass T h hh hLp W hW
  have h:=Finset.single_le_sum (f:=fun i=>∑'l:ℤ,cfjlzTubeMass T h W i l)
    (fun j _=>tsum_nonneg (fun l=>cfjlzTubeMass_nonneg T h W j l)) hi
  nlinarith only [h,H,hEn,sq_nonneg B]

theorem cfjlzDiscardedTail_sum (N:ℕ)(hN:1≤N)(D B V ω₀ : ℝ)(hD:0≤D)(hB:0≤B)(hV:0≤V)(hω₀:0 ≤ ω₀)
    (Cphase:ℕ→ℝ)(c:ℝ)(hC:∀j,0≤Cphase j)(hC₀:9*Cphase 2/2≤Cphase 0)(hC₁:3*Cphase 2≤Cphase 1)
    (hVphase:Cphase 1≤V):
    ∃C:ℝ,0≤C∧∀(T:BetaFrequencyTree)(h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)
      (hEn:(∫ξ,‖h ξ‖^2)≤B^2)
      (φ:ℝ→ℝ)(hφM:Measurable φ)(hφ:ActualCFJLZPhaseClass Cphase c φ)(m:ℝ→ℂ)(hm:ContDiff ℝ ∞ m)
      (K W k:ℝ),16≤T.H→T.H≤K→W=K^2/T.H→1≤k→k≤K→
      (∀j≤N,∀ξ,‖iteratedDeriv j m ξ‖≤D*k^j)→
      ∀(o z:Plane),|z.2|≤K^2→∀F:Finset ℕ,F⊆T.freqKeys→
      (∑i∈F,‖actualPhaseEvolution φ (fun ξ=>(cfjlzPartition (T.H*(ξ-T.freq i)):ℂ)*h ξ) m z-
            ∑l∈cfjlzRetainedAt o T W V ω₀ φ i z,actualPhaseEvolution φ (cfjlzTubeFrequency T h W i l) m z‖)≤
        C*K*((T.H^ω₀)^(N-1))⁻¹:=by
  obtain ⟨A,hA,hErr⟩:=cfjlzTube_retained_error N hN D hD Cphase c hC hC₀ hC₁
  let C:=4*A*B*2^N
  refine ⟨C,by positivity,?_⟩
  intro T h hh hLp hEn φ hφM hφ m hm K W k hH hHK hWdef hk hkK hMD o z hTime F hF
  have hK:0<K:=T.H_pos.trans_le hHK
  have hW:0<W:=by rw [hWdef];positivity [T.H_pos]
  have hHH:1≤T.H:=by linarith
  have hR:1≤T.H^ω₀:=Real.one_le_rpow hHH hω₀
  have hTime':(1+|z.2|/K^2)^N≤2^N:=pow_le_pow_left₀ (by positivity) (by
    have H:|z.2|/K^2≤1:=(div_le_one (sq_pos_of_pos hK)).mpr hTime
    linarith) _
  have hWK:Real.sqrt W≤K:=by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨hK.le,?_⟩
    rw [hWdef]
    exact (div_le_self (sq_nonneg K) hHH)
  have hBound:∀i∈F,‖actualPhaseEvolution φ (fun ξ=>(cfjlzPartition (T.H*(ξ-T.freq i)):ℂ)*h ξ) m z-
      ∑l∈cfjlzRetainedAt o T W V ω₀ φ i z,actualPhaseEvolution φ (cfjlzTubeFrequency T h W i l) m z‖≤
      A*(K*B)/T.H*2^N/((T.H^ω₀)^(N-1)):=by
    intro i hi
    have hi':i∈T.freqKeys:=hF hi
    have hν: T.freq i∈phaseDomain:=by
      have H:=((T.freq_range_exact _).mp ⟨i,hi',rfl⟩).1
      exact ⟨by linarith [H.1],by linarith [H.2]⟩
    have hv0:|deriv φ (T.freq i)|≤Cphase 1:=by simpa using hφ.bounds 1 (T.freq i) hν
    have hv:=hv0.trans hVphase
    have H:=hErr T h hh hLp φ hφM hφ m hm K W k hH hHK hWdef hk hkK hMD i hi' z (T.H^ω₀) hR
      (cfjlzRetainedAt o T W V ω₀ φ i z)
      (fun l hl=>cfjlzRetainedAt_far o T hW hω₀ φ i hv z l hl)
    have hP:Real.sqrt (W*(∑'l:ℤ,cfjlzTubeMass T h W i l))≤K*B:=by
      rw [Real.sqrt_mul hW.le]
      have HH:Real.sqrt (∑'l:ℤ,cfjlzTubeMass T h W i l)≤B:=by
        rw [←Real.sqrt_sq hB]
        exact Real.sqrt_le_sqrt (cfjlzTube_total_row_le T h hh hLp W hW i hi' hEn)
      exact mul_le_mul hWK HH (Real.sqrt_nonneg _) hK.le
    apply H.trans
    apply div_le_div_of_nonneg_right _ (by positivity [T.H_pos])
    exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP hA) T.H_pos.le)
      hTime' (by positivity) (by positivity [T.H_pos])
  calc
    _≤∑i∈F,A*(K*B)/T.H*2^N/((T.H^ω₀)^(N-1)):=Finset.sum_le_sum hBound
    _=(F.card:ℝ)*(A*(K*B)/T.H*2^N/((T.H^ω₀)^(N-1))):=by simp
    _≤4*T.H*(A*(K*B)/T.H*2^N/((T.H^ω₀)^(N-1))):=by
      apply mul_le_mul_of_nonneg_right _ (by positivity [T.H_pos])
      have H:((F.card:ℕ):ℝ)≤(T.freqKeys.card:ℝ):=by exact_mod_cast Finset.card_le_card hF
      simpa [BetaFrequencyTree.freqKeys,T.Hnat_cast] using H
    _=_:=by unfold C;field_simp [T.H_pos.ne'] <;> ring

end R532.CFJLZSelection
