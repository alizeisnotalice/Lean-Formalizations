module
public import Gap.Core.Entropy.Decay

/-! # Logarithmic Sobolev inequality including signed functions and zeros -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Entropy
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Endpoint
variable {n : ℕ} {f : Amb n → ℝ} {x : Amb n} {t : ℝ}

theorem Joint.continuous_entropy {G : ℝ → Amb n → ℝ} (h : Joint G) :
    ContinuousOn (fun t => entropy (round n) (G t)) (Ici 0) := by
  have hj : Joint (fun t x => G t x * Real.log (G t x)) :=
    Real.continuous_mul_log.comp_continuousOn h
  exact hj.continuous_integral.sub
    (Real.continuous_mul_log.comp_continuousOn h.continuous_integral)

theorem regularized_grad (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : Amb n) :
    gradS (fun y => f y ^ 2 + t) x = (2*f x) • gradS f x := by
  apply grad_comp (φ := fun r => r^2+t) hf
  simpa using! ((hasDerivAt_id' (f x)).pow 2).add_const t

theorem regularized_entropy (hn : 0 < n) (hf : ContDiff ℝ ∞ f) (ht : 0 < t) :
    entropy (round n) (fun z => f z^2+t) ≤ 2*(∫ z, ‖gradS f z‖^2 ∂round n) := by
  let g := fun z => f z ^ 2 + t
  have hg : ContDiff ℝ ∞ g := (hf.pow 2).add contDiff_const
  have hp (x : Amb n) : 0 < g x := add_pos_of_nonneg_of_pos (sq_nonneg _) ht
  have hI : (∫ x, ‖gradS g x‖ ^ 2 / g x ∂round n) ≤ 4*(∫ x, ‖gradS f x‖^2 ∂round n) := by
    rw [← integral_const_mul]
    refine integral_mono (round_int hn (((contDiff_gradS hg).continuous.norm.pow 2).div
      hg.continuous (fun x => (hp x).ne'))) ((round_int hn
        ((contDiff_gradS hf).continuous.norm.pow 2)).const_mul _) ?_
    intro z
    apply (div_le_iff₀ (hp z)).mpr
    unfold g
    rw [regularized_grad hf,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    nlinarith only [mul_nonneg ht.le (sq_nonneg ‖gradS f z‖)]
  exact (entropy_of_positive hn hg hp).trans (by linarith only [hI])

theorem log_sobolev (hn : 0 < n) (hf : ContDiff ℝ ∞ f) :
    entropy (round n) (fun z => f z^2) ≤ 2*(∫ z, ‖gradS f z‖^2 ∂round n) := by
  let G (r : ℝ) (x : Amb n) := f x^2+r
  have hj : Joint G :=
    (((hf.continuous.comp continuous_snd).pow 2).add continuous_fst).continuousOn
  have hl : Tendsto (fun r => entropy (round n) (G r)) (𝓝[>] (0:ℝ))
      (𝓝 (entropy (round n) (G 0))) :=
    (hj.continuous_entropy 0 (mem_Ici.mpr le_rfl)).mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have he := le_of_tendsto hl (eventually_mem_nhdsWithin.mono
    (fun _ hr => regularized_entropy hn hf (mem_Ioi.mp hr)))
  simpa only [G,add_zero] using he

end YauGap.Entropy
