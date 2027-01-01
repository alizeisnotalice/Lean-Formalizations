module
public import R587.ActualCornerWaveError
@[expose] public section
noncomputable section
namespace R587
open Complex

theorem cornerUseful_norm (δ s η:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    ‖cornerUsefulPlus δ s η‖≤2∧‖cornerUsefulMinus δ s η‖≤2:=
  ⟨blaschkeWave_norm_le hδ hδ1 (toeplitzPhase_norm _),blaschkeWave_norm_le hδ hδ1 (toeplitzPhase_norm _)⟩

theorem cornerTwoWave_norm (δ s η:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    ‖cornerTwoWave δ s η‖≤5:=by
  obtain ⟨hA,hB⟩:=cornerUseful_norm δ s η hδ hδ1
  unfold cornerTwoWave
  exact (norm_add_le _ _).trans (by linarith [norm_add_le (1:ℂ) (cornerUsefulPlus δ s η),norm_one (α:=ℂ)])

theorem cornerWaveF_norm {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1)(α β:ℝ){z:ℂ}(hz:‖z‖=1):
    ‖cornerWaveF δ α β z‖≤4:=by
  unfold cornerWaveF
  refine (norm_add_le _ _).trans ?_
  have hA:=blaschkeWave_norm_le hδ hδ1 (z:=toeplitzPhase (-α)*z) (by rw [norm_mul,toeplitzPhase_norm,hz,mul_one])
  have hB:=blaschkeWave_norm_le hδ hδ1 (z:=toeplitzPhase (-β)*z) (by rw [norm_mul,toeplitzPhase_norm,hz,mul_one])
  linarith

theorem cornerWaveUScalar_norm {δ h:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)(hh:0<h)(hh1:h≤1/100)
    (t tj θ:ℝ)(hs:|t-tj|≤4*h)(hθ:θ∈Set.Ioo 0 Real.pi):
    ‖cornerWaveUScalar δ (tj+Real.pi/2) (tj-Real.pi/2) t (Real.cos θ)‖≤30:=by
  have H:=actual_cornerWaveU_error hδ (by linarith) hh hh1 t tj θ hs hθ
  obtain ⟨hA,hB⟩:=cornerUseful_norm δ (t-tj) (θ-Real.pi/2) hδ (by linarith)
  have hZ:=cornerTwoWave_norm δ (t-tj) (θ-Real.pi/2) hδ (by linarith)
  have H':‖cornerWaveUScalar δ (tj+Real.pi/2) (tj-Real.pi/2) t (Real.cos θ)‖≤
    ‖cornerWaveUScalar δ (tj+Real.pi/2) (tj-Real.pi/2) t (Real.cos θ)-cornerTwoWave δ (t-tj) (θ-Real.pi/2)‖+
      ‖cornerTwoWave δ (t-tj) (θ-Real.pi/2)‖:=by
      have H:=norm_sub_norm_le (cornerWaveUScalar δ (tj+Real.pi/2) (tj-Real.pi/2) t (Real.cos θ)) (cornerTwoWave δ (t-tj) (θ-Real.pi/2))
      linarith
  have hM:=mul_le_mul_of_nonneg_left (show ‖cornerUsefulPlus δ (t-tj) (θ-Real.pi/2)‖+‖cornerUsefulMinus δ (t-tj) (θ-Real.pi/2)‖≤4 by linarith)
    (by positivity:0≤24*h)
  linarith

theorem cornerWaveA_B_bounds {σ:ℝ}(hσ:0≤σ)(hσ1:σ≤1):
    |cornerWaveA σ-1|≤2*σ ∧ |cornerWaveB σ|≤σ:=by
  have hs:0<Real.sqrt (1+σ):=by positivity
  have hs1:1≤Real.sqrt (1+σ):=by
    calc
      1=Real.sqrt 1:=(Real.sqrt_one).symm
      _≤_:=Real.sqrt_le_sqrt (by linarith)
  have hs2:Real.sqrt (1+σ)≤1+σ:=by
    apply (sq_le_sq₀ hs.le (by positivity)).mp
    rw [Real.sq_sqrt (by linarith)]
    nlinarith
  have hA:cornerWaveA σ≤1:=(div_le_iff₀ hs).mpr (by linarith)
  unfold cornerWaveA at hA
  unfold cornerWaveA cornerWaveB
  constructor
  · rw [abs_of_nonpos (sub_nonpos.mpr hA),neg_sub,show 1-(1-σ)/Real.sqrt (1+σ)=(Real.sqrt (1+σ)-1+σ)/Real.sqrt (1+σ) by field_simp; ring]
    apply (div_le_iff₀ hs).mpr
    nlinarith [mul_nonneg hσ (sub_nonneg.mpr hs1)]
  · rw [abs_of_nonneg (by positivity:0≤σ/Real.sqrt (1+σ))]
    apply (div_le_iff₀ hs).mpr
    nlinarith [mul_nonneg hσ (sub_nonneg.mpr hs1)]

theorem cornerWaveP_U_error {σ δ:ℝ}(hσ:0≤σ)(hσ1:σ≤1)(hδ:0<δ)(hδ1:δ≤1/16)
    (α β t θ:ℝ)(hU:‖cornerWaveUScalar δ α β t (Real.cos θ)‖≤30):
    ‖cornerWavePScalar σ δ α β t (Real.cos θ)-cornerWaveUScalar δ α β t (Real.cos θ)‖≤100*σ:=by
  have hAB:=cornerWaveA_B_bounds hσ hσ1
  have hF₁:=cornerWaveF_norm hδ (by linarith) α β (toeplitzPhase_norm (t+θ))
  have hF₂:=cornerWaveF_norm hδ (by linarith) α β (toeplitzPhase_norm (t-θ))
  have hc:‖cornerWaveCoeff δ α β 0‖≤2*δ:=by
    simpa [blaschkeCoeff,abs_of_pos hδ] using cornerWaveCoeff_bound δ α β 0
  rw [cornerWavePScalar_replacement hδ (by linarith) hσ hσ1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Complex.norm_ofNat]
  have H₁:‖cornerWaveUScalar δ α β t (Real.cos θ)-1-2*cornerWaveCoeff δ α β 0‖≤32:=by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_ofNat]
    have H:=norm_sub_le (cornerWaveUScalar δ α β t (Real.cos θ)) (1:ℂ)
    rw [norm_one] at H
    linarith
  have H₂:‖cornerWaveF δ α β (toeplitzPhase (t+θ))+cornerWaveF δ α β (toeplitzPhase (t-θ))-2*cornerWaveCoeff δ α β 0‖≤9:=by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_ofNat]
    linarith [norm_add_le (cornerWaveF δ α β (toeplitzPhase (t+θ))) (cornerWaveF δ α β (toeplitzPhase (t-θ)))]
  have H:=mul_le_mul hAB.1 H₁ (norm_nonneg _) (by positivity:0≤2*σ)
  have H':=mul_le_mul (mul_le_mul_of_nonneg_left hAB.2 (by norm_num:0≤(2:ℝ))) H₂ (norm_nonneg _) (by positivity:0≤2*σ)
  linarith

theorem cornerWaveNormalization_bounds {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)(α β:ℝ):
    (Real.sqrt (cornerWaveNormSq δ α β))⁻¹≤2∧
      |(Real.sqrt (cornerWaveNormSq δ α β))⁻¹-1|≤80*δ:=by
  let b:=cornerWaveNormSq δ α β
  have H:=cornerWaveNormSq_small hδ hδ1 α β
  have hb:0<b:=by linarith [H.1]
  have hs:0<Real.sqrt b:=Real.sqrt_pos.mpr hb
  have hs1:1/2≤Real.sqrt b:=by
    apply (sq_le_sq₀ (by norm_num) hs.le).mp
    rw [Real.sq_sqrt hb.le]
    linarith [H.1]
  have hs2:|Real.sqrt b-1|≤40*δ:=by
    have hSq: (Real.sqrt b-1)*(Real.sqrt b+1)=b-1:=by nlinarith [Real.sq_sqrt hb.le]
    have H':|Real.sqrt b-1| * |Real.sqrt b+1|=|b-1|:=by rw [←abs_mul,hSq]
    rw [abs_of_nonneg (by positivity:0≤Real.sqrt b+1)] at H'
    nlinarith [H.2,mul_nonneg (abs_nonneg (Real.sqrt b-1)) hs.le]
  change (Real.sqrt b)⁻¹≤2∧|(Real.sqrt b)⁻¹-1|≤80*δ
  constructor
  · rw [←one_div]
    exact (div_le_iff₀ hs).mpr (by linarith)
  · rw [←one_div,show 1/Real.sqrt b-1=(1-Real.sqrt b)/Real.sqrt b by field_simp,abs_div,abs_sub_comm 1 _,abs_of_pos hs]
    apply (div_le_iff₀ hs).mpr
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hs1)]

def cornerWaveVScalar (σ δ α β t x:ℝ):ℂ:=
  ((Real.sqrt (cornerWaveNormSq δ α β))⁻¹:ℝ)•cornerWavePScalar σ δ α β t x

theorem actual_cornerWaveV_error {σ δ h:ℝ}(hσ:0≤σ)(hσδ:σ≤δ)(hδ:0<δ)(hδ1:δ≤1/16)
    (hh:0<h)(hh1:h≤1/100)(t tj θ:ℝ)(hs:|t-tj|≤4*h)(hθ:θ∈Set.Ioo 0 Real.pi):
    ‖cornerWaveVScalar σ δ (tj+Real.pi/2) (tj-Real.pi/2) t (Real.cos θ)-cornerTwoWave δ (t-tj) (θ-Real.pi/2)‖≤
      2000*δ+48*h*(‖cornerUsefulPlus δ (t-tj) (θ-Real.pi/2)‖+‖cornerUsefulMinus δ (t-tj) (θ-Real.pi/2)‖):=by
  let α:=tj+Real.pi/2
  let β:=tj-Real.pi/2
  let x:=Real.cos θ
  let U:=cornerWaveUScalar δ α β t x
  let P:=cornerWavePScalar σ δ α β t x
  let Z:=cornerTwoWave δ (t-tj) (θ-Real.pi/2)
  let b:ℝ:=(Real.sqrt (cornerWaveNormSq δ α β))⁻¹
  have hb:0≤b:=by positivity
  have hB:=cornerWaveNormalization_bounds hδ hδ1 α β
  have hPU:=cornerWaveP_U_error hσ (by linarith) hδ hδ1 α β t θ (cornerWaveUScalar_norm hδ hδ1 hh hh1 t tj θ hs hθ)
  have hUZ:=actual_cornerWaveU_error hδ (by linarith) hh hh1 t tj θ hs hθ
  have hZ:=cornerTwoWave_norm δ (t-tj) (θ-Real.pi/2) hδ (by linarith)
  change ‖b•P-Z‖≤_
  rw [show b•P-Z=b•(P-U)+b•(U-Z)+(b-1)•Z by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have H:=norm_add_le (b•(P-U)) (b•(U-Z))
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hb] at H
  change b≤2 ∧ |b-1|≤80*δ at hB
  change ‖P-U‖≤100*σ at hPU
  change ‖U-Z‖≤_ at hUZ
  change ‖Z‖≤5 at hZ
  have hH:=mul_le_mul hB.1 hPU (norm_nonneg _) (by norm_num:0≤(2:ℝ))
  have hH':=mul_le_mul hB.1 hUZ (norm_nonneg _) (by norm_num:0≤(2:ℝ))
  have hH'':=mul_le_mul hB.2 hZ (norm_nonneg _) (by positivity:0≤80*δ)
  linarith

end R587
