module
public import R532.Gliding.JitterAverage

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology BigOperators
noncomputable section

def glideOscError (β G:ℝ)(m:ℕ):ℝ:=32*((m:ℝ)+1)^(β+1)/(G*β)

theorem glideOscError_nonneg {β G:ℝ}(hβ:0<β)(hG:0<G)(m:ℕ):0≤glideOscError β G m:=by
  unfold glideOscError;positivity

theorem glideTestCoeff_sum_le (S:Finset ℤ):
    ∑k∈S,‖glideTestCoeff k‖≤glideTestCoeffTotal:=by
  calc
    _ ≤ ∑'k:ℤ,‖glideTestCoeff k‖:=glideTestCoeff_summable.sum_le_tsum _ (fun _ _=>norm_nonneg _)
    _ ≤ _:=glideTestCoeff_summable.tsum_le_tsum (fun k=>le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_nonneg (k:ℝ)])) glideTestCoeff_weightedSummable

theorem glideTestComplex_norm_le (x:ℝ):‖glideTestComplex x‖≤1:=by
  unfold glideTestComplex
  rw [Complex.norm_real,Real.norm_of_nonneg (glideRecurrenceTest_bounds x).1]
  exact (glideRecurrenceTest_bounds x).2

theorem glideJitterPoly_mean {β y U G:ℝ}(hβ:0<β)(hG:0<G)
    (hy:y∈Set.Icc (1/4:ℝ) (3/4))(m:ℕ)(l:ℤ)(hl:|l|≤m)
    (hGap:∀k∈glideTimeFreqs m,k≠0→G≤ |(k:ℝ)*U|):
    ‖glideJitterAverage (glideJitterPoly β y l U m)-(glideRecurrenceMean:ℂ)‖≤
      glideTestCoeffTotal*glideOscError β G m:=by
  let I:=glideTimeFreqs m
  have hz:(0:ℤ)∈I:=by simp [I,glideTimeFreqs,Finset.mem_Icc]
  have hA:glideJitterAverage (glideJitterPoly β y l U m)=
      ∑k∈I,glideTestCoeff k*glideJitterAverage (glideJitterOsc β y l ((k:ℝ)*U)):=by
    rw [show glideJitterPoly β y l U m=fun z=>∑k∈I,glideTestCoeff k*glideJitterOsc β y l ((k:ℝ)*U) z from funext (glideJitterPoly_eq β y l U m)]
    rw [glideJitterAvg_sum I (fun k z=>glideTestCoeff k*glideJitterOsc β y l ((k:ℝ)*U) z) (fun k _=>continuousOn_const.mul (glideJitterOsc_continuous hy l _))]
    simp_rw [glideJitterAvg_const_mul]
  rw [hA,← Finset.sum_erase_add _ _ hz]
  simp only [Int.cast_zero,zero_mul,glideJitterOsc_zero,glideJitterAvg_const,mul_one,glideTestCoeff_zero,add_sub_cancel_right]
  calc
    _ ≤ ∑k∈I.erase 0,‖glideTestCoeff k*glideJitterAverage (glideJitterOsc β y l ((k:ℝ)*U))‖:=norm_sum_le _ _
    _ ≤ ∑k∈I.erase 0,‖glideTestCoeff k‖*glideOscError β G m:=Finset.sum_le_sum (fun k hk=>by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (glideJitter_avg_osc hβ hG (hGap k (mem_erase.mp hk).2 (mem_erase.mp hk).1) hy m l hl) (norm_nonneg _))
    _ = (∑k∈I.erase 0,‖glideTestCoeff k‖)*glideOscError β G m:=(Finset.sum_mul _ _ _).symm
    _ ≤ _:=mul_le_mul_of_nonneg_right (glideTestCoeff_sum_le _) (glideOscError_nonneg hβ hG m)

theorem glideJitterTest_mean {β y U G:ℝ}(hβ:0<β)(hG:0<G)
    (hy:y∈Set.Icc (1/4:ℝ) (3/4)){m:ℕ}(hm:0<m)(l:ℤ)(hl:|l|≤m)
    (hGap:∀k∈glideTimeFreqs m,k≠0→G≤ |(k:ℝ)*U|):
    ‖glideJitterAverage (glideJitterTest β y l U)-(glideRecurrenceMean:ℂ)‖≤
      glideTestCoeffTotal/(m:ℝ)^4+glideTestCoeffTotal*glideOscError β G m:=by
  have h₁:‖glideJitterAverage (glideJitterTest β y l U)-glideJitterAverage (glideJitterPoly β y l U m)‖≤glideTestCoeffTotal/(m:ℝ)^4:=by
    rw [← glideJitterAvg_sub (glideJitterTest_continuous hy l U) (glideJitterPoly_continuous hy l U m)]
    exact glideJitterAvg_norm_le (fun x _=>glideTestPoly_error hm _)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ (glideJitterPoly_mean hβ hG hy m l hl hGap))

theorem glideJitterPoly_pair_mean {β y U V G:ℝ}(hβ:0<β)(hG:0<G)
    (hy:y∈Set.Icc (1/4:ℝ) (3/4))(m:ℕ)(l:ℤ)(hl:|l|≤m)
    (hGap:∀k∈glideTimeFreqs m,∀j∈glideTimeFreqs m,(k,j)≠(0,0)→G≤ |(k:ℝ)*U+(j:ℝ)*V|):
    ‖glideJitterAverage (fun z=>glideJitterPoly β y l U m z*glideJitterPoly β y l V m z)-
      (glideRecurrenceMean:ℂ)^2‖≤glideTestCoeffTotal^2*glideOscError β G m:=by
  let I:=glideTimeFreqs m
  let S:=I ×ˢ I
  let a:ℤ×ℤ→ℂ:=fun p=>glideTestCoeff p.1*glideTestCoeff p.2
  let E:ℤ×ℤ→ℝ→ℂ:=fun p=>glideJitterOsc β y l ((p.1:ℝ)*U+(p.2:ℝ)*V)
  have hz:(0:ℤ)∈I:=by simp [I,glideTimeFreqs,Finset.mem_Icc]
  have hzS:(0,0)∈S:=by simp [S,hz]
  have hP:(fun z=>glideJitterPoly β y l U m z*glideJitterPoly β y l V m z)=
      fun z=>∑p∈S,a p*E p z:=by
    funext z
    simp only [glideJitterPoly_eq]
    rw [Finset.sum_mul,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [a,E]
    rw [← glideJitterOsc_add β y l]
    ring
  have hA:glideJitterAverage (fun z=>glideJitterPoly β y l U m z*glideJitterPoly β y l V m z)=
      ∑p∈S,a p*glideJitterAverage (E p):=by
    rw [hP,glideJitterAvg_sum S (fun p z=>a p*E p z) (fun p _=>continuousOn_const.mul (glideJitterOsc_continuous hy l _))]
    simp_rw [glideJitterAvg_const_mul]
  have hZero:a (0,0)*glideJitterAverage (E (0,0))=(glideRecurrenceMean:ℂ)^2:=by
    simp [a,E,glideTestCoeff_zero,glideJitterOsc_zero,glideJitterAvg_const,pow_two]
  rw [hA,← Finset.sum_erase_add _ _ hzS,hZero,add_sub_cancel_right]
  calc
    _ ≤ ∑p∈S.erase (0,0),‖a p*glideJitterAverage (E p)‖:=norm_sum_le _ _
    _ ≤ ∑p∈S.erase (0,0),‖a p‖*glideOscError β G m:=Finset.sum_le_sum (fun p hp=>by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hmem:=Finset.mem_product.mp (Finset.mem_erase.mp hp).2
      exact glideJitter_avg_osc hβ hG (hGap p.1 hmem.1 p.2 hmem.2 (Finset.mem_erase.mp hp).1) hy m l hl)
    _ = (∑p∈S.erase (0,0),‖a p‖)*glideOscError β G m:=(Finset.sum_mul _ _ _).symm
    _ ≤ _:=by
      apply mul_le_mul_of_nonneg_right _ (glideOscError_nonneg hβ hG m)
      calc
        _ ≤ ∑p∈S,‖a p‖:=Finset.sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _=>norm_nonneg _)
        _ = (∑k∈I,‖glideTestCoeff k‖)^2:=by
          simp only [a,norm_mul,S,Finset.sum_product,pow_two,Finset.sum_mul,Finset.mul_sum]
          apply Finset.sum_congr rfl;intro k hk;apply Finset.sum_congr rfl;intro j hj;ring
        _ ≤ _:=pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _=>norm_nonneg _)) (glideTestCoeff_sum_le I) _

theorem glideJitterTest_pair_mean {β y U V G:ℝ}(hβ:0<β)(hG:0<G)
    (hy:y∈Set.Icc (1/4:ℝ) (3/4)){m:ℕ}(hm:0<m)(l:ℤ)(hl:|l|≤m)
    (hGap:∀k∈glideTimeFreqs m,∀j∈glideTimeFreqs m,(k,j)≠(0,0)→G≤ |(k:ℝ)*U+(j:ℝ)*V|):
    ‖glideJitterAverage (fun z=>glideJitterTest β y l U z*glideJitterTest β y l V z)-
      (glideRecurrenceMean:ℂ)^2‖≤
      (1+glideTestCoeffTotal)*(glideTestCoeffTotal/(m:ℝ)^4)+glideTestCoeffTotal^2*glideOscError β G m:=by
  let f:=glideJitterTest β y l U
  let g:=glideJitterTest β y l V
  let P:=glideJitterPoly β y l U m
  let Q:=glideJitterPoly β y l V m
  have h₁:‖glideJitterAverage (fun z=>f z*g z)-glideJitterAverage (fun z=>P z*Q z)‖≤
      (1+glideTestCoeffTotal)*(glideTestCoeffTotal/(m:ℝ)^4):=by
    rw [← glideJitterAvg_sub (f:=fun z=>f z*g z) (g:=fun z=>P z*Q z) ((glideJitterTest_continuous hy l U).mul (glideJitterTest_continuous hy l V)) ((glideJitterPoly_continuous hy l U m).mul (glideJitterPoly_continuous hy l V m))]
    apply glideJitterAvg_norm_le
    intro z hz
    rw [show f z*g z-P z*Q z=(f z-P z)*g z+P z*(g z-Q z) by ring]
    calc
      _ ≤ ‖f z-P z‖*‖g z‖+‖P z‖*‖g z-Q z‖:=by simpa only [norm_mul] using norm_add_le ((f z-P z)*g z) (P z*(g z-Q z))
      _ ≤ (glideTestCoeffTotal/(m:ℝ)^4)*1+glideTestCoeffTotal*(glideTestCoeffTotal/(m:ℝ)^4):=
        add_le_add (mul_le_mul (glideTestPoly_error hm _) (glideTestComplex_norm_le _) (norm_nonneg _) (div_nonneg glideTestCoeffTotal_nonneg (by positivity)))
          (mul_le_mul (glideTestPoly_bound m _) (glideTestPoly_error hm _) (norm_nonneg _) glideTestCoeffTotal_nonneg)
      _ = _:=by ring
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ (glideJitterPoly_pair_mean hβ hG hy m l hl hGap))

end
end R532
