module
public import R551.ActualGaussianMixtureAnalytic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
@[expose] public section
noncomputable section
namespace R551
open Filter Topology MeasureTheory Set Function
open scoped ENNReal ContDiff

theorem memLp_tsum_of_norm_bound {E X ι : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [CompleteSpace E] [Countable ι] {μ : Measure X} {p : ℝ≥0∞} (hp : 1≤p)
    (f : ι→X→E) (v : ι→ℝ≥0∞) (hv : (∑' i, v i)≠⊤)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hbound : ∀ i, eLpNorm (f i) p μ≤v i)
    (hs : ∀ x, Summable (fun i => f i x)) :
    MemLp (fun x => ∑' i, f i x) p μ ∧
      eLpNorm (fun x => ∑' i, f i x) p μ≤∑' i, v i := by
  classical
  let F (s : Finset ι) (x : X) := ∑ i∈s, f i x
  have hF (s : Finset ι) : AEStronglyMeasurable (F s) μ :=
    Finset.aestronglyMeasurable_fun_sum _ (fun i _ => hf i)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun s : Finset ι => F s x) atTop (𝓝 (∑' i, f i x)) :=
    ae_of_all _ (fun x => (hs x).hasSum)
  have hm := aestronglyMeasurable_of_tendsto_ae atTop hF ht
  have he : eLpNorm (fun x => ∑' i, f i x) p μ≤∑' i, v i := by
    apply Lp.eLpNorm_le_of_ae_tendsto _ hF hm ht
    apply Eventually.of_forall
    intro s
    have hEq : F s=∑ i∈s,f i := by funext x; simp [F,Finset.sum_apply]
    rw [hEq]
    exact (eLpNorm_sum_le hp).trans
      ((Finset.sum_le_sum (fun i _ => hbound i)).trans (ENNReal.sum_le_tsum _))
  exact ⟨(memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).mpr (lt_of_le_of_lt he (lt_top_iff_ne_top.mpr hv)),he⟩

theorem gaussianTranslate_iteratedFDeriv {d : ℕ} (a x : Space d) (n : ℕ) :
    iteratedFDeriv ℝ n (gaussianTranslate a : Space d→ℝ) x =
      iteratedFDeriv ℝ n (gaussianSchwartz d : Space d→ℝ) (x-a) := by
  have h : (gaussianTranslate a : Space d→ℝ) = fun t=>gaussianSchwartz d (t-a) := by
    funext t
    rw [gaussianTranslate_apply,gaussianSchwartz_apply,realGaussian]
  rw [h,iteratedFDeriv_comp_sub]

theorem gaussian_derivative_memLp {d : ℕ} (n : ℕ) :
    MemLp (iteratedFDeriv ℝ n (gaussianSchwartz d : Space d→ℝ)) 2 volume := by
  have hm : Continuous (iteratedFDeriv ℝ n (gaussianSchwartz d : Space d→ℝ)) :=
    ((gaussianSchwartz d).smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have hi := (gaussianSchwartz d).integrable_pow_mul_iteratedFDeriv volume 0 n
  simp only [pow_zero,one_mul] at hi
  apply Integrable.mono' (hi.const_mul (SchwartzMap.seminorm ℝ 0 n (gaussianSchwartz d)))
    (hm.norm.pow 2).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _) ]
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ _ _ _) (norm_nonneg _)

theorem gaussian_mixture_derivatives {d : ℕ} {ι : Type*} [Countable ι] (b : ι→ℝ)
    (c : ι→Space d) (hb : Summable (fun i=>|b i|)) :
    Integrable (gaussianMixture b c) ∧
      ∀ n, MemLp (iteratedFDeriv ℝ n (gaussianMixture b c)) 2 volume := by
  classical
  let f (i : ι) (x : Space d) := b i * gaussianTranslate (c i) x
  have hf (i : ι) : ContDiff ℝ ∞ (f i) := ContDiff.const_smul (b i) ((gaussianTranslate (c i)).smooth ⊤)
  have hf' (k : ℕ) (i : ι) (x : Space d) :
      iteratedFDeriv ℝ k (f i) x =
        b i • iteratedFDeriv ℝ k (gaussianSchwartz d : Space d→ℝ) (x-c i) := by
    change iteratedFDeriv ℝ k (b i • (gaussianTranslate (c i) : Space d→ℝ)) x=_
    rw [iteratedFDeriv_const_smul_apply (((gaussianTranslate (c i)).smooth ⊤).contDiffAt.of_le (by simp)),gaussianTranslate_iteratedFDeriv]
  let M (k : ℕ) := SchwartzMap.seminorm ℝ 0 k (gaussianSchwartz d)
  have hv (k : ℕ) (i : ι) (x : Space d) : ‖iteratedFDeriv ℝ k (f i) x‖≤|b i| *M k := by
    rw [hf',norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ _ _ _) (abs_nonneg _)
  have he : gaussianMixture b c = fun x=>∑' i, f i x := by
    funext x
    unfold gaussianMixture
    apply tsum_congr
    intro i
    dsimp only [f]
    rw [gaussianTranslate_apply]
  have hder (k : ℕ) : iteratedFDeriv ℝ k (gaussianMixture b c) =
      fun x=>∑' i, iteratedFDeriv ℝ k (f i) x := by
    rw [he]
    exact iteratedFDeriv_tsum (N:=⊤) (v:=fun k i=>|b i| *M k) hf
      (fun k _ => hb.mul_right _) (fun k i x _ => hv k i x) (by simp)
  have hfin {p : ℝ≥0∞} (G : Space d→ℝ) (hG : MemLp G p volume) :
      (∑' i, ENNReal.ofReal (|b i|) * eLpNorm G p volume)≠⊤ := by
    rw [ENNReal.tsum_mul_right,←ENNReal.ofReal_tsum_of_nonneg (fun _=>abs_nonneg _) hb]
    exact ENNReal.mul_ne_top (by simp) hG.eLpNorm_lt_top.ne
  constructor
  · have hg := (gaussianSchwartz d).memLp 1 (by norm_num)
    have h := memLp_tsum_of_norm_bound (μ:=volume) (p:=1) le_rfl f
      (fun i=>ENNReal.ofReal (|b i|)*eLpNorm (gaussianSchwartz d) 1 volume)
      (hfin _ hg) (fun i => (hf i).continuous.aestronglyMeasurable)
      (fun i => by
        change eLpNorm (b i • (gaussianTranslate (c i):Space d→ℝ)) 1 volume≤_
        rw [eLpNorm_const_smul,Real.enorm_eq_ofReal_abs]
        rw [show (gaussianTranslate (c i):Space d→ℝ) = (gaussianSchwartz d:Space d→ℝ) ∘ (fun t => t+(-c i)) by
          funext t; rw [gaussianTranslate_apply,Function.comp_apply,gaussianSchwartz_apply,realGaussian,sub_eq_add_neg]]
        rw [eLpNorm_comp_measurePreserving hg.aestronglyMeasurable (measurePreserving_add_right volume (-c i))])
      (fun x => Summable.of_norm_bounded hb (fun i=>by
        dsimp only [f]
        rw [gaussianTranslate_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))))
    rw [he]
    exact memLp_one_iff_integrable.mp h.1
  · intro k
    let G := iteratedFDeriv ℝ k (gaussianSchwartz d : Space d→ℝ)
    have hg : MemLp G 2 volume := gaussian_derivative_memLp k
    let v : ι→ℝ≥0∞ := fun i => ENNReal.ofReal (|b i|)*eLpNorm G 2 volume
    have hvfin : (∑' i,v i)≠⊤ := by
      unfold v
      rw [ENNReal.tsum_mul_right,←ENNReal.ofReal_tsum_of_nonneg (fun _=>abs_nonneg _) hb]
      exact ENNReal.mul_ne_top (by simp) hg.eLpNorm_lt_top.ne
    have h := memLp_tsum_of_norm_bound (μ:=volume) (p:=2) (by norm_num)
      (fun i => iteratedFDeriv ℝ k (f i)) v hvfin
      (fun i => ((hf i).continuous_iteratedFDeriv (mod_cast le_top)).aestronglyMeasurable)
      (fun i => by
        have hEq : iteratedFDeriv ℝ k (f i)=b i • (G ∘ (fun x=>x+(-c i))) := by
          funext x
          rw [hf']
          simp [G,sub_eq_add_neg]
        rw [hEq,eLpNorm_const_smul,Real.enorm_eq_ofReal_abs,
          eLpNorm_comp_measurePreserving hg.aestronglyMeasurable (measurePreserving_add_right volume (-c i))]
        )
      (fun x => Summable.of_norm_bounded (hb.mul_right (M k)) (fun i=>hv k i x))
    rw [hder]
    exact h.1

end R551
