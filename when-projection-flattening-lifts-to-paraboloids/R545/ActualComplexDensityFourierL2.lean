module
public import R545.ActualPositiveDensityL2
public import Mathlib.Analysis.Fourier.Inversion

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 8000000

def complexFourierPart (g:α→ℂ)(i:Fin 4)(x:α):ℝ:=
  if i.val=0 then max (g x).re 0 else if i.val=1 then max (-(g x).re) 0
  else if i.val=2 then max (g x).im 0 else max (-(g x).im) 0
def complexFourierPartSign (i:Fin 4):ℂ:=
  if i.val=0 then 1 else if i.val=1 then -1 else if i.val=2 then Complex.I else -Complex.I

theorem complexFourierPart_nonneg {α:Type*}(g:α→ℂ)(i:Fin 4)(x:α):0≤complexFourierPart g i x:=by
  unfold complexFourierPart;split_ifs <;> exact le_max_right _ _

theorem complexFourierPart_le_norm {α:Type*}(g:α→ℂ)(i:Fin 4)(x:α):
    complexFourierPart g i x≤‖g x‖:=by
  have hr:=abs_le.mp (Complex.abs_re_le_norm (g x))
  have hi:=abs_le.mp (Complex.abs_im_le_norm (g x))
  unfold complexFourierPart
  split_ifs <;> apply max_le <;> linarith[norm_nonneg (g x)]

theorem complexFourierPart_measurable {α:Type*}[MeasurableSpace α](g:α→ℂ)(hg:Measurable g)(i:Fin 4):
    Measurable (complexFourierPart g i):=by
  unfold complexFourierPart
  split_ifs <;> fun_prop

theorem complexFourierPart_expand {α:Type*}(g:α→ℂ)(x:α):
    g x=∑i:Fin 4,complexFourierPartSign i*(complexFourierPart g i x:ℂ):=by
  rw[Fin.sum_univ_four]
  apply Complex.ext <;> simp [complexFourierPartSign,complexFourierPart,Complex.mul_re,Complex.mul_im]
  all_goals
    rcases le_total (g x).re 0 with h|h <;> rcases le_total (g x).im 0 with h'|h' <;>
      simp [max_eq_left,max_eq_right,h,h',neg_nonpos.mpr,neg_nonneg.mpr] <;> linarith

theorem complexFourierPart_squares {α:Type*}(g:α→ℂ)(x:α):
    (∑i:Fin 4,(complexFourierPart g i x)^2)=‖g x‖^2:=by
  rw[←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Fin.sum_univ_four]
  unfold complexFourierPart
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 4).val=3 by rfl,OfNat.ofNat_ne_zero,ite_true,ite_false]
  rcases le_total (g x).re 0 with h|h <;> rcases le_total (g x).im 0 with h'|h' <;>
    simp [max_eq_left,max_eq_right,h,h',neg_nonpos.mpr,neg_nonneg.mpr] <;> ring

theorem complexFourierPartSign_norm (i:Fin 4):‖complexFourierPartSign i‖=1:=by
  unfold complexFourierPartSign;split_ifs <;> simp

theorem actual_fourier_of_positive_density {d:ℕ}(f:EVec d→ℝ)(hf:Measurable f)(h0:∀x,0≤f x)(ξ:EVec d):
    fourierMeasure (actualPositiveDensity f) ξ=𝓕 (fun x=>Complex.ofReal (f x)) ξ:=by
  rw[fourierMeasure,charFun_apply,actualPositiveDensity,
    integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
      (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top),Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw[ENNReal.toReal_ofReal (h0 x)]
  rw [real_inner_smul_right]
  simp [Algebra.smul_def,real_inner_smul_right,mul_comm]

/-- Actual L² upper bound for the ordinary Fourier integral of any
measurable L1∩L2 complex function. It follows from the Gaussian positive
density local energy, so no unproved equality between the L1 and L2
Fourier constructions is assumed. -/
theorem actual_complex_fourier_localL2 {d:ℕ}(g:EVec d→ℂ)(hg:Measurable g)
    (hI:Integrable g)(h2:Integrable (fun x=>‖g x‖^2)){R:ℝ}(hR:0<R):
    (∫ξ in closedBall 0 R,‖𝓕 g ξ‖^2)≤
      4*(actualGaussianPairConstant d/gaussianFloor d)*(∫x,‖g x‖^2):=by
  let f:=complexFourierPart g
  have hf(i:Fin 4):Measurable (f i):=complexFourierPart_measurable g hg i
  have hf0(i:Fin 4)(x:EVec d):0≤f i x:=complexFourierPart_nonneg g i x
  have hfi(i:Fin 4):Integrable (f i):=
    hI.norm.mono (hf i).aestronglyMeasurable (Eventually.of_forall fun x=>by
      rw[Real.norm_of_nonneg (hf0 i x),norm_norm];exact complexFourierPart_le_norm g i x)
  have hf2(i:Fin 4):Integrable (fun x=>f i x^2):=
    h2.mono ((hf i).pow_const _).aestronglyMeasurable (Eventually.of_forall fun x=>by
      rw[Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hf0 i x) (complexFourierPart_le_norm g i x) _)
  let ν(i:Fin 4):Measure (EVec d):=actualPositiveDensity (f i)
  letI(i:Fin 4):IsFiniteMeasure (ν i):=actualPositiveDensity_finite (f i) (hfi i) (hf0 i)
  have H(i:Fin 4): localFourierMoment (ν i) 1 R≤
    (actualGaussianPairConstant d/gaussianFloor d)*(∫x,f i x^2):=
      actual_positive_density_localL2 (f i) (hf i) (hf0 i) (hfi i) (hf2 i) hR
  have hEq(ξ:EVec d):𝓕 g ξ=∑i:Fin 4,complexFourierPartSign i*fourierMeasure (ν i) ξ:=by
    rw[Real.fourier_eq']
    have hif(i:Fin 4):Integrable (fun x=>Complex.exp (Complex.ofReal (-2*Real.pi*⟪x,ξ⟫)*Complex.I)*
        (complexFourierPartSign i*(f i x:ℂ))):=by
      apply (hfi i).mono
      · exact (by fun_prop : Measurable (fun x:EVec d=>Complex.exp (Complex.ofReal (-2*Real.pi*⟪x,ξ⟫)*Complex.I)*
          (complexFourierPartSign i*(f i x:ℂ)))).aestronglyMeasurable
      · exact Eventually.of_forall fun x=>by
          rw[norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,complexFourierPartSign_norm,one_mul,one_mul,Complex.norm_real,Real.norm_eq_abs]
    change (∫x,Complex.exp (Complex.ofReal (-2*Real.pi*⟪x,ξ⟫)*Complex.I)*g x)=_
    have he:(fun x:EVec d=>Complex.exp (Complex.ofReal (-2*Real.pi*⟪x,ξ⟫)*Complex.I)*g x)=
        (fun x=>∑i:Fin 4,Complex.exp (Complex.ofReal (-2*Real.pi*⟪x,ξ⟫)*Complex.I)*(complexFourierPartSign i*(f i x:ℂ))) := by
      funext x
      rw [←Finset.mul_sum,←complexFourierPart_expand g x]
    rw[he,integral_finsetSum _ (fun i _=>hif i)]
    apply Finset.sum_congr rfl
    intro i _
    rw[actual_fourier_of_positive_density (f i) (hf i) (hf0 i),Real.fourier_eq',←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    change _=complexFourierPartSign i*(Complex.exp (Complex.ofReal (-2*Real.pi*⟪x,ξ⟫)*Complex.I)*(f i x:ℂ))
    ring
  have hPoint(ξ:EVec d):‖𝓕 g ξ‖^2≤4*∑i:Fin 4,‖fourierMeasure (ν i) ξ‖^2:=by
    rw[hEq]
    have hn:=norm_sum_le Finset.univ (fun i:Fin 4=>complexFourierPartSign i*fourierMeasure (ν i) ξ)
    simp_rw[norm_mul,complexFourierPartSign_norm,one_mul] at hn
    refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
    rw[Fin.sum_univ_four,Fin.sum_univ_four]
    nlinarith [sq_nonneg (‖fourierMeasure (ν 0) ξ‖-‖fourierMeasure (ν 1) ξ‖),
      sq_nonneg (‖fourierMeasure (ν 0) ξ‖-‖fourierMeasure (ν 2) ξ‖),
      sq_nonneg (‖fourierMeasure (ν 0) ξ‖-‖fourierMeasure (ν 3) ξ‖),
      sq_nonneg (‖fourierMeasure (ν 1) ξ‖-‖fourierMeasure (ν 2) ξ‖),
      sq_nonneg (‖fourierMeasure (ν 1) ξ‖-‖fourierMeasure (ν 3) ξ‖),
      sq_nonneg (‖fourierMeasure (ν 2) ξ‖-‖fourierMeasure (ν 3) ξ‖)]
  let ω:=volume.restrict (closedBall (0:EVec d) R)
  letI:IsFiniteMeasure ω:=⟨by dsimp[ω];rw[Measure.restrict_apply MeasurableSet.univ,univ_inter];exact measure_closedBall_lt_top⟩
  have hJ(i:Fin 4):Integrable (fun ξ=>‖fourierMeasure (ν i) ξ‖^2) ω:=fourierMoment_integrable _ _ _
  have hIupper:Integrable (fun ξ=>4*∑i:Fin 4,‖fourierMeasure (ν i) ξ‖^2) ω:=
    (integrable_finsetSum _ (fun i _=>hJ i)).const_mul _
  have hgCont:Continuous (𝓕 g):=VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hI
  have hIg:Integrable (fun ξ=>‖𝓕 g ξ‖^2) ω:=
    hIupper.mono (hgCont.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun ξ=>by
        rw[Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (by positivity)]
        exact hPoint ξ)
  change (∫ξ,‖𝓕 g ξ‖^2∂ω)≤_
  calc
    _≤∫ξ,4*∑i:Fin 4,‖fourierMeasure (ν i) ξ‖^2∂ω:=integral_mono hIg hIupper hPoint
    _=4*∑i:Fin 4,localFourierMoment (ν i) 1 R:=by
      rw[integral_const_mul,integral_finsetSum _ (fun i _=>hJ i)]
      rfl
    _≤4*∑i:Fin 4,(actualGaussianPairConstant d/gaussianFloor d)*(∫x,f i x^2):=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _=>H i) (by norm_num)
    _=_:=by
      rw[←Finset.mul_sum,←integral_finsetSum _ (fun i _=>hf2 i),←mul_assoc]
      dsimp[f]
      simp_rw[complexFourierPart_squares]

theorem actual_complex_fourier_globalL2 {d:ℕ}(g:EVec d→ℂ)(hg:Measurable g)
    (hI:Integrable g)(h2:Integrable (fun x=>‖g x‖^2)):
    Integrable (fun ξ=>‖𝓕 g ξ‖^2) ∧
      (∫ξ,‖𝓕 g ξ‖^2)≤4*(actualGaussianPairConstant d/gaussianFloor d)*(∫x,‖g x‖^2):=by
  let C:ℝ:=4*(actualGaussianPairConstant d/gaussianFloor d)*(∫x,‖g x‖^2)
  have hC:0≤C:=by
    dsimp[C]
    have h1:=actualGaussianPairConstant_pos d
    have h2:=gaussianFloor_pos d
    have h3:0≤∫x,‖g x‖^2:=integral_nonneg fun _=>sq_nonneg _
    positivity
  let G:=fun ξ:EVec d=>ENNReal.ofReal (‖𝓕 g ξ‖^2)
  have hc:Continuous (𝓕 g):=VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hI
  have hG:Measurable G:=(hc.norm.pow 2).measurable.ennreal_ofReal
  let S(n:ℕ):Set (EVec d):=closedBall 0 ((n:ℝ)+1)
  have hrow(n:ℕ):(∫⁻ξ in S n,G ξ)≤ENNReal.ofReal C:=by
    letI:IsFiniteMeasure (volume.restrict (S n)):=⟨by
      rw[Measure.restrict_apply MeasurableSet.univ,univ_inter];exact measure_closedBall_lt_top⟩
    have hBound(ξ:EVec d):‖𝓕 g ξ‖≤∫x,‖g x‖:=by
      rw[Real.fourier_eq']
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      apply integral_congr_ae
      filter_upwards with x
      rw[norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul]
    have hInt:Integrable (fun ξ=>‖𝓕 g ξ‖^2) (volume.restrict (S n)):=
      (integrable_const ((∫x,‖g x‖)^2)).mono (hc.norm.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun ξ=>by
          rw[Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hBound ξ) 2)
    change (∫⁻ξ in S n,ENNReal.ofReal (‖𝓕 g ξ‖^2))≤_
    rw[←ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _=>sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (actual_complex_fourier_localL2 g hg hI h2 (by positivity))
  have hSup:G=(fun ξ=>⨆n:ℕ,(S n).indicator G ξ):=by
    funext ξ
    apply le_antisymm
    · obtain ⟨n,hn⟩:=exists_nat_ge ‖ξ‖
      have hx:ξ∈S n:=by dsimp[S];rw[mem_closedBall,dist_zero_right];linarith
      rw [←indicator_of_mem hx G]
      exact le_iSup (fun n=>(S n).indicator G ξ) n
    · exact iSup_le fun n=>indicator_le_self' (fun _ _=>zero_le) _
  have hMon:Monotone (fun n:ℕ=>(S n).indicator G):=by
    intro i j hij ξ
    exact indicator_le_indicator_of_subset
      (closedBall_subset_closedBall (by exact_mod_cast (show i+1≤j+1 from Nat.add_le_add_right hij 1))) (fun _=>zero_le) ξ
  have hL:(∫⁻ξ,G ξ)≤ENNReal.ofReal C:=by
    rw[hSup,lintegral_iSup (fun n=>hG.indicator measurableSet_closedBall) hMon]
    simp_rw[lintegral_indicator measurableSet_closedBall]
    exact iSup_le hrow
  have hFin:Integrable (fun ξ=>‖𝓕 g ξ‖^2):=by
    refine ⟨(hc.norm.pow 2).aestronglyMeasurable,?_⟩
    rw[hasFiniteIntegral_iff_norm]
    have he:(fun ξ:EVec d=>ENNReal.ofReal ‖‖𝓕 g ξ‖^2‖)=G:=by
      funext ξ;rw[Real.norm_of_nonneg (sq_nonneg _)]
    rw[he];exact hL.trans_lt ENNReal.ofReal_lt_top
  have hL':ENNReal.ofReal (∫ξ,‖𝓕 g ξ‖^2)≤ENNReal.ofReal C:=by
    rw[ofReal_integral_eq_lintegral_ofReal hFin (Eventually.of_forall fun _=>sq_nonneg _)]
    exact hL
  exact ⟨hFin,(ENNReal.ofReal_le_ofReal_iff hC).1 hL'⟩


end
end R545.Actual
