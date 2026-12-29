module
public import R532.ActualRWGridFourier

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset FourierTransform
open scoped Classical ENNReal NNReal Topology BigOperators Interval FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 5000000

def rwGridDecayEnergy (T:Finset (ℤ×ℤ))(w:ℝ):ℝ:=
  (1/(1+|w|)^2)*∑a∈rwGridSlope T,‖rwGridCoeff T w a‖^2

theorem rwGridDecayEnergy_integral:
    ∃A:ℝ,0<A∧∀T:Finset (ℤ×ℤ),Integrable (rwGridDecayEnergy T)∧
      (∫w,rwGridDecayEnergy T w)≤A*T.card:=by
  obtain ⟨A,hA,H⟩:=rwPoly_weighted_decay
  refine ⟨A,hA,fun T=>?_⟩
  let J:ℤ→ℝ→ℝ:=fun a w=>(1/(1+|w|)^2)*‖rwGridCoeff T w a‖^2
  have hJ(a:ℤ):Integrable (J a)∧(∫w,J a w)≤A*(rwGridIntercept T a).card:=by
    let G:ℝ→ℝ:=fun w=>(1/(1+|w|)^2)*‖rwPoly (rwGridIntercept T a) (fun _=>1) w‖^2
    have hG:Integrable G∧(∫w,G w)≤A*(rwGridIntercept T a).card:=by
      simpa only [G,norm_one,one_pow,Finset.sum_const,Nat.cast_ofNat,nsmul_eq_mul,mul_one] using
        H (rwGridIntercept T a) (fun _=>1)
    have he:J a=fun w=>G ((-1)*w):=by
      funext w
      simp [J,G,rwGridCoeff]
    rw [he]
    refine ⟨hG.1.comp_mul_left' (by norm_num),?_⟩
    rw [Measure.integral_comp_mul_left]
    norm_num
    exact hG.2
  have he:rwGridDecayEnergy T=fun w=>∑a∈rwGridSlope T,J a w:=by
    funext w
    unfold rwGridDecayEnergy
    rw [Finset.mul_sum]
  rw [he]
  refine ⟨integrable_finsetSum _ (fun a _=> (hJ a).1),?_⟩
  rw [integral_finsetSum _ (fun a _=>(hJ a).1)]
  calc
    _≤∑a∈rwGridSlope T,A*(rwGridIntercept T a).card:=Finset.sum_le_sum (fun a _=>(hJ a).2)
    _=A*T.card:=by rw [←Finset.mul_sum,←Nat.cast_sum,rwGrid_card]

theorem rwSchwartz_sq_integrable (f:SchwartzMap ℝ ℂ):Integrable (fun x=>‖f x‖^2):=by
  apply (f.integrable.norm.const_mul ((SchwartzMap.seminorm ℝ 0 0) f)).mono'
    (f.continuous.norm.pow 2).aestronglyMeasurable
  apply ae_of_all
  intro x
  change ‖‖f x‖^2‖ ≤ (SchwartzMap.seminorm ℝ 0 0) f*‖f x‖
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ f x) (norm_nonneg _)

def rwGridFrequencyEnergy (H:SchwartzMap ℝ ℂ)(T:Finset (ℤ×ℤ))(δ x ξ:ℝ):ℝ:=
  ‖(𝓕 H) ξ‖^2*‖rwGridPhase T (δ*ξ) x‖^2

theorem rwGridFrequencyEnergy_continuous (H:SchwartzMap ℝ ℂ)(T:Finset (ℤ×ℤ))(δ:ℝ):
    Continuous (fun z:ℝ×ℝ=>rwGridFrequencyEnergy H T δ z.1 z.2):=by
  unfold rwGridFrequencyEnergy
  have hP:Continuous (fun z:ℝ×ℝ=>rwGridPhase T (δ*z.2) z.1):=
    (rwGridPhase_continuous T).comp ((continuous_const.mul continuous_snd).prodMk continuous_fst)
  exact (((𝓕 H).continuous.comp continuous_snd).norm.pow 2).mul (hP.norm.pow 2)

theorem rwGridFrequencyEnergy_integrable (H:SchwartzMap ℝ ℂ)(T:Finset (ℤ×ℤ))(δ:ℝ):
    Integrable (fun z:ℝ×ℝ=>rwGridFrequencyEnergy H T δ z.1 z.2)
      ((volume.restrict (Ioc (0:ℝ) 1)).prod volume):=by
  have hM:Integrable (fun _ :ℝ=>(T.card:ℝ)^2) (volume.restrict (Ioc (0:ℝ) 1)):=integrable_const _
  have hI:Integrable (fun ξ=>‖(𝓕 H) ξ‖^2):=rwSchwartz_sq_integrable (𝓕 H)
  apply (hM.mul_prod hI).mono' (rwGridFrequencyEnergy_continuous H T δ).aestronglyMeasurable
  apply ae_of_all
  intro z
  change ‖rwGridFrequencyEnergy H T δ z.1 z.2‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold rwGridFrequencyEnergy;positivity)]
  unfold rwGridFrequencyEnergy
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (rwGridPhase_norm T (δ*z.2) z.1) 2) (by positivity)

theorem rwGrid_frequency_slice (H:SchwartzMap ℝ ℂ)(T:Finset (ℤ×ℤ)){δ ξ:ℝ}
    (hδ:0<δ)(hξ:ξ≠0):
    (∫x in Ioc (0:ℝ) 1,rwGridFrequencyEnergy H T δ x ξ)≤
      ‖(𝓕 H) ξ‖^2*((1+1/|δ*ξ|)*∑a∈rwGridSlope T,‖rwGridCoeff T (δ*ξ) a‖^2):=by
  unfold rwGridFrequencyEnergy
  simp_rw [rwGridPhase_poly]
  rw [integral_const_mul,←intervalIntegral.integral_of_le zero_le_one]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have H₁:=rwPoly_scaled_01 (rwGridSlope T) (rwGridCoeff T (δ*ξ)) (θ:= -(δ*ξ))
    (neg_ne_zero.mpr (mul_ne_zero hδ.ne' hξ))
  simpa only [abs_neg] using H₁

theorem rwGridProfile_plancherel (H:SchwartzMap ℝ ℂ)(T:Finset (ℤ×ℤ))(δ x:ℝ):
    (∫y,‖rwGridProfile H T δ x y‖^2)=∫ξ,rwGridFrequencyEnergy H T δ x ξ:=by
  rw [←SchwartzMap.integral_norm_sq_fourier (rwGridProfile H T δ x)]
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  change ‖(𝓕 (rwGridProfile H T δ x)) ξ‖^2 = rwGridFrequencyEnergy H T δ x ξ
  rw [rwGridProfile_fourier,norm_mul,mul_pow]
  rfl

/-- Actual partial Fourier high-frequency energy of the vertical tube
profile. Both profiles are genuine Schwartz functions of the same integral.
The constant is independent of every finite grid tube set, both scales,
and the number of distinct slopes and intercepts. -/
theorem rwGridHigh_energy (f g:SchwartzMap ℝ ℂ)(hMass:(∫x,f x)=∫x,g x):
    ∃K:ℝ,0<K∧∀T:Finset (ℤ×ℤ),∀δ:ℝ,∀hδ:0<δ,∀S:ℝ,∀hS:1≤S,
      (∫x in Ioc (0:ℝ) 1,∫y,‖rwGridProfile
        (rwHighProfile f g δ S hδ (zero_lt_one.trans_le hS)) T δ x y‖^2)≤K*S*δ*T.card:=by
  obtain ⟨C,hC,H⟩:=rwHighProfile_multiplier f g hMass
  obtain ⟨A,hA,hDecay⟩:=rwGridDecayEnergy_integral
  refine ⟨C*A,by positivity,?_⟩
  intro T δ hδ S hS
  let P:=rwHighProfile f g δ S hδ (zero_lt_one.trans_le hS)
  have hI:=rwGridFrequencyEnergy_integrable P T δ
  have hInt:Integrable (fun ξ=>∫x in Ioc (0:ℝ) 1,rwGridFrequencyEnergy P T δ x ξ):=by
    exact hI.integral_prod_right
  have hMaj:Integrable (fun ξ=>C*S*δ^2*rwGridDecayEnergy T (δ*ξ)):=
    ((hDecay T).1.comp_mul_left' hδ.ne').const_mul _
  calc
    _=∫x in Ioc (0:ℝ) 1,∫ξ,rwGridFrequencyEnergy P T δ x ξ:=by
      apply integral_congr_ae
      exact ae_of_all _ (fun x=>rwGridProfile_plancherel P T δ x)
    _=∫ξ,∫x in Ioc (0:ℝ) 1,rwGridFrequencyEnergy P T δ x ξ:=
      integral_integral_swap hI
    _≤∫ξ,C*S*δ^2*rwGridDecayEnergy T (δ*ξ):=by
      apply integral_mono_ae hInt hMaj
      have hAE:∀ᵐ ξ:ℝ ∂volume,ξ≠0:=by rw [ae_iff];simp
      filter_upwards [hAE] with ξ hξ
      have hE:(∑a∈rwGridSlope T,‖rwGridCoeff T (δ*ξ) a‖^2)≥0:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
      calc
        _≤_:=rwGrid_frequency_slice P T hδ hξ
        _=((1+1/|δ*ξ|)*‖(𝓕 P) ξ‖^2)*(∑a∈rwGridSlope T,‖rwGridCoeff T (δ*ξ) a‖^2):=by ring
        _≤(C*S*δ^2/(1+|δ*ξ|)^2)*(∑a∈rwGridSlope T,‖rwGridCoeff T (δ*ξ) a‖^2):=
          mul_le_mul_of_nonneg_right (H δ hδ S hS ξ hξ) hE
        _=_:=by unfold rwGridDecayEnergy;ring
    _=C*S*δ^2*(δ⁻¹*(∫w,rwGridDecayEnergy T w)):=by
      rw [integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hδ),smul_eq_mul]
    _≤C*S*δ^2*(δ⁻¹*(A*T.card)):=mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hDecay T).2 (by positivity)) (by positivity)
    _=_:=by field_simp [hδ.ne'] <;> ring

end
end R532
