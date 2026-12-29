module
public import R532.ActualCFJLZParsevalBudget

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform Filter
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology
noncomputable section
set_option maxHeartbeats 2000000

def scaledFourierProfile (H:ℝ)(g:ℝ→ℂ)(ψ:ℤ→ℝ→ℂ)(m:ℤ)(s:ℝ):ℂ:=
    ψ m ((m:ℝ)/H+s/H)*g ((m:ℝ)/H+s/H)

/-- Literal Parseval mass estimate from the actual Fourier cutoffs,
using the true overlap of the multipliers and Lebesgue affine Jacobian. -/
theorem actual_scaled_profile_budget {H B:ℝ}(hH:0<H)(hB:0≤B)
    (g:ℝ→ℂ)(hg:Measurable g)(hg₂:Integrable (fun x=>‖g x‖^2) volume)
    (ψ:ℤ→ℝ→ℂ)(F:Finset ℤ)(hψ:∀m∈F,Measurable (ψ m))
    (hoverlap:∀x,∑m∈F,‖ψ m x‖^2≤B):
    (∀m∈F,MemLp (scaledFourierProfile H g ψ m) 2 (volume.restrict (Ioc (-2:ℝ) 2))) ∧
    (∑m∈F,∫s in (-2:ℝ)..2,‖scaledFourierProfile H g ψ m s‖^2)≤
      H*B*(∫x,‖g x‖^2):=by
  let v:=fun m x=>‖ψ m x*g x‖^2
  have hvm:∀m∈F,Measurable (v m):=fun m hm=>((hψ m hm).mul hg).norm.pow_const _
  have hvi:∀m∈F,Integrable (v m) volume:=by
    intro m hm
    apply (hg₂.const_mul B).mono' (hvm m hm).aestronglyMeasurable
    filter_upwards [] with x
    have hψB:‖ψ m x‖^2≤B:=(Finset.single_le_sum (fun i hi=>sq_nonneg ‖ψ i x‖) hm).trans (hoverlap x)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right hψB (sq_nonneg _)
  have hscaled:∀m∈F,Integrable (fun s=>‖scaledFourierProfile H g ψ m s‖^2) volume:=by
    intro m hm
    have h₁:Integrable (fun s=>v m ((m:ℝ)/H+s)) volume:=
      (measurePreserving_add_left (volume:Measure ℝ) ((m:ℝ)/H)).integrable_comp_of_integrable (hvi m hm)
    exact (integrable_comp_div_iff (fun s=>v m ((m:ℝ)/H+s)) hH.ne').2 h₁
  refine ⟨?_,?_⟩
  · intro m hm
    apply (memLp_two_iff_integrable_sq_norm ?_).2 (hscaled m hm).integrableOn
    have haff:Continuous (fun s:ℝ=>(m:ℝ)/H+s/H):=by fun_prop
    exact (((hψ m hm).mul hg).comp haff.measurable).aestronglyMeasurable
  · have hterm (m:ℤ)(hm:m∈F):(∫s in (-2:ℝ)..2,‖scaledFourierProfile H g ψ m s‖^2)≤H*∫x,v m x:=by
      have h₁:(∫s in (-2:ℝ)..2,‖scaledFourierProfile H g ψ m s‖^2)=
          H*(∫x in (-2:ℝ)/H+(m:ℝ)/H..2/H+(m:ℝ)/H,v m x):=by
        change (∫s in (-2:ℝ)..2,v m ((m:ℝ)/H+s/H))=_
        simp_rw [add_comm ((m:ℝ)/H)]
        exact intervalIntegral.integral_comp_div_add (v m) hH.ne' _
      rw [h₁]
      apply mul_le_mul_of_nonneg_left _ hH.le
      rw [intervalIntegral.integral_of_le (by gcongr; norm_num)]
      exact setIntegral_le_integral (hvi m hm) (ae_of_all _ fun x=>sq_nonneg _)
    calc
      _ ≤ ∑m∈F,H*∫x,v m x:=Finset.sum_le_sum hterm
      _ = H*∫x,∑m∈F,v m x:=by rw [←Finset.mul_sum,integral_finsetSum _ hvi]
      _ ≤ H*(B*(∫x,‖g x‖^2)):=by
        apply mul_le_mul_of_nonneg_left _ hH.le
        rw [←integral_const_mul]
        apply integral_mono (integrable_finsetSum _ hvi) (hg₂.const_mul B)
        intro x
        unfold v
        simp only [norm_mul,mul_pow,←Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hoverlap x) (sq_nonneg _)
      _ = _:=by ring

theorem actual_grouped_mass_from_fourier {H W B:ℝ}(hH:0<H)(hW:0<W)(hB:0≤B)
    (g:ℝ→ℂ)(hg:Measurable g)(hg₂:Integrable (fun x=>‖g x‖^2) volume)
    (ψ:ℤ→ℝ→ℂ)(F:Finset ℤ)(hψ:∀m∈F,Measurable (ψ m))
    (hoverlap:∀x,∑m∈F,‖ψ m x‖^2≤B)
    (S:Finset TubeIndex)(J:TubeIndex→Finset ℤ)(hfreq:∀i∈S,i.1∈F)
    (hgroup:∀i∈S,∀j∈J i,(i.2:ℝ)*W≤tubeTranslation H j ∧ tubeTranslation H j<((i.2:ℝ)+1)*W):
    ∑i∈S,groupedPacketMass H (J i) (originalFourierCoeff (scaledFourierProfile H g ψ i.1))≤
      (B/4)*(∫x,‖g x‖^2):=by
  obtain ⟨hLp,hbud⟩:=actual_scaled_profile_budget hH hB g hg hg₂ ψ F hψ hoverlap
  apply (actual_CFJLZ_group_parseval_budget hH hW (scaledFourierProfile H g ψ) F S J hfreq hLp hgroup).trans
  calc
    _ ≤ H⁻¹*(1/4)*(H*B*(∫x,‖g x‖^2)):=mul_le_mul_of_nonneg_left hbud (by positivity)
    _ = _:=by field_simp [hH.ne']

end
end R532.Decoupling
