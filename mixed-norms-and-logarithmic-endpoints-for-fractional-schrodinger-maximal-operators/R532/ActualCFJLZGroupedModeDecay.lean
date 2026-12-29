module
public import R532.ActualCFJLZSingleModeDecay

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff

theorem cfjlzTubeCoeff_l1_bound (T:BetaFrequencyTree)(h:ℝ→ℂ)(W:ℝ)(hHW:T.H≤W)(i:ℕ)(l:ℤ):
    ∑j∈cfjlzTubeGroup T.H W l,‖cfjlzTubeCoeff T h i j‖≤
      2*Real.sqrt (W*cfjlzTubeMass T h W i l):=by
  let J:=cfjlzTubeGroup T.H W l
  let a:=fun j=>‖cfjlzTubeCoeff T h i j‖
  have hCS:=sq_sum_le_card_mul_sum_sq (s:=J) (f:=a)
  have hCard:=cfjlzTubeGroup_card T.H_pos hHW l
  have hW:0<W:=T.H_pos.trans_le hHW
  have hM:=cfjlzTubeMass_nonneg T h W i l
  have hSq: (∑j∈J,a j^2)=T.H*cfjlzTubeMass T h W i l:=by
    unfold cfjlzTubeMass
    rw [←mul_assoc,mul_inv_cancel₀ T.H_pos.ne',one_mul]
  have H:(∑j∈J,a j)^2≤4*(W*cfjlzTubeMass T h W i l):=by
    calc
      _≤(J.card:ℝ)*∑j∈J,a j^2:=hCS
      _≤(2*W/T.H)*(T.H*cfjlzTubeMass T h W i l):=by rw [hSq];exact mul_le_mul_of_nonneg_right hCard (mul_nonneg T.H_pos.le hM)
      _=2*(W*cfjlzTubeMass T h W i l):=by field_simp [T.H_pos.ne']
      _≤_:=by nlinarith only [mul_nonneg hW.le hM]
  apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
  have HE:(2*Real.sqrt (W*cfjlzTubeMass T h W i l))*(2*Real.sqrt (W*cfjlzTubeMass T h W i l))=4*(W*cfjlzTubeMass T h W i l):=by
    rw [←pow_two,show (2*Real.sqrt (W*cfjlzTubeMass T h W i l))^2=4*(Real.sqrt (W*cfjlzTubeMass T h W i l))^2 by ring,Real.sq_sqrt (mul_nonneg hW.le hM)]
  rw [HE,←pow_two]
  exact H

/-- Literal grouped-tube estimate (2.22), with the actual Fourier
coefficients of the original partition and arbitrary smooth test
multipliers on every allowed smaller scale. -/
theorem cfjlzGroupedMode_decay (N:ℕ)(D:ℝ)(hD:0≤D)
    (Cphase:ℕ→ℝ)(c:ℝ)(hC:∀j,0≤Cphase j)(hC₀:9*Cphase 2/2≤Cphase 0)(hC₁:3*Cphase 2≤Cphase 1):
    ∃C:ℝ,0≤C∧∀(T:BetaFrequencyTree)(h:ℝ→ℂ)
      (φ:ℝ→ℝ)(hφM:Measurable φ)(hφ:ActualCFJLZPhaseClass Cphase c φ)(m:ℝ→ℂ)(hm:ContDiff ℝ ∞ m)
      (K W k:ℝ),16≤T.H→T.H≤K→W=K^2/T.H→1≤k→k≤K→
      (∀j≤N,∀ξ,‖iteratedDeriv j m ξ‖≤D*k^j)→
      ∀i∈T.freqKeys,∀(l:ℤ)(z:Plane),
        ‖actualPhaseEvolution φ (cfjlzTubeFrequency T h W i l) m z‖≤
          C*Real.sqrt (W*cfjlzTubeMass T h W i l)/T.H*(1+|z.2|/K^2)^N*
            cfjlzTubeWeight W (deriv φ (T.freq i)) N l z:=by
  obtain ⟨C,hC',hMode⟩:=cfjlzSingleMode_decay N D hD Cphase c hC hC₀ hC₁
  refine ⟨2*C,by positivity,?_⟩
  intro T h φ hφM hφ m hm K W k hH hHK hWdef hk hkK hMD i hi l z
  have hν:|T.freq i|≤2:=by
    have H:=((T.freq_range_exact _).mp ⟨i,hi,rfl⟩).1
    exact abs_le.mpr ⟨H.1,H.2.le⟩
  have hHW:T.H≤W:=by rw [hWdef];apply (le_div_iff₀ T.H_pos).mpr;nlinarith [pow_le_pow_left₀ T.H_pos.le hHK 2]
  let J:=cfjlzTubeGroup T.H W l
  let A:=C/T.H*(1+|z.2|/K^2)^N*cfjlzTubeWeight W (deriv φ (T.freq i)) N l z
  have hA:0≤A:=by dsimp [A];positivity [T.H_pos,cfjlzTubeWeight_nonneg (T.H_pos.trans_le hHW) N l z (v:=deriv φ (T.freq i))]
  rw [cfjlzTube_grouped_evolution T h W i l φ hφM m hm.continuous z]
  calc
    _≤∑j∈J,‖cfjlzTubeCoeff T h i j*actualPhaseEvolution φ (cfjlzSingleModeFrequency T.H (T.freq i) j) m z‖:=norm_sum_le _ _
    _≤∑j∈J,‖cfjlzTubeCoeff T h i j‖*A:=by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hMode φ hφ m hm T.H K W k (T.freq i) hH hHK hWdef hk hkK hν hMD l j hj z) (norm_nonneg _)
    _=(∑j∈J,‖cfjlzTubeCoeff T h i j‖)*A:=by rw [Finset.sum_mul]
    _≤(2*Real.sqrt (W*cfjlzTubeMass T h W i l))*A:=mul_le_mul_of_nonneg_right (cfjlzTubeCoeff_l1_bound T h W hHW i l) hA
    _=_:=by unfold A;ring

end R532.CFJLZSelection
