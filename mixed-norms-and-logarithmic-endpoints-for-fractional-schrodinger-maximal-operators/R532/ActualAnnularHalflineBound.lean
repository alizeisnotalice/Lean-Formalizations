module
public import R532.ActualAnnularHalflineL4

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform ComplexConjugate InnerProductSpace
noncomputable section

theorem quartic_pair_bound {u v:ℝ→ℂ}
    (hu:MemLp (fun x=>u x^2) 2)(hv:MemLp (fun x=>v x^2) 2)
    (hF:MemLp (fun x=>(u x+v x)^2) 2)
    (horth:(∫x,conj (u x^2)*v x^2)=0):
    (∫x,‖u x‖^4)+(∫x,‖v x‖^4)≤8*(∫x,‖u x+v x‖^4):=by
  let A:=∫x,‖u x‖^4
  let B:=∫x,‖v x‖^4
  let C:=∫x,‖u x+v x‖^4
  have hU:MemLp (fun x=>‖u x‖^2) 2:=by simpa only [norm_pow] using hu.norm
  have hV:MemLp (fun x=>‖v x‖^2) 2:=by simpa only [norm_pow] using hv.norm
  have hW:MemLp (fun x=>‖u x+v x‖^2) 2:=by simpa only [norm_pow] using hF.norm
  have hWU:Integrable (fun x=>‖u x+v x‖^2*‖u x‖^2):=hW.integrable_mul hU
  have hWV:Integrable (fun x=>‖u x+v x‖^2*‖v x‖^2):=hW.integrable_mul hV
  have hD:MemLp (fun x=>u x^2-v x^2) 2:=hu.sub hv
  have hDI:Integrable (fun x=>‖u x^2-v x^2‖^2):=(memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).mp hD
  apply quartic_scalar_bound A B C (by dsimp[A];positivity) (by dsimp[B];positivity) (by dsimp[C];positivity)
  have hpoint(x:ℝ):‖u x^2-v x^2‖^2≤2*(‖u x+v x‖^2*‖u x‖^2)+2*(‖u x+v x‖^2*‖v x‖^2):=by
    rw[show u x^2-v x^2=(u x+v x)*(u x-v x) by ring,norm_mul,mul_pow]
    have h1:=pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u x) (v x)) 2
    have h2:(‖u x‖+‖v x‖)^2≤2*(‖u x‖^2+‖v x‖^2):=by nlinarith[sq_nonneg (‖u x‖-‖v x‖)]
    have H:=mul_le_mul_of_nonneg_left (h1.trans h2) (show 0≤‖u x+v x‖^2 by positivity)
    convert H using 1 <;> ring
  have H:=integral_mono hDI ((hWU.const_mul 2).add (hWV.const_mul 2)) hpoint
  rw[quartic_orthogonal_integral hu hv horth] at H
  have he:(∫x,2*(‖u x+v x‖^2*‖u x‖^2)+2*(‖u x+v x‖^2*‖v x‖^2))=
      2*(∫x,‖u x+v x‖^2*‖u x‖^2)+2*(∫x,‖u x+v x‖^2*‖v x‖^2):=by
    exact (integral_add (hWU.const_mul 2) (hWV.const_mul 2)).trans (by rw[integral_const_mul,integral_const_mul])
  change A+B ≤ (∫x,2*(‖u x+v x‖^2*‖u x‖^2)+2*(‖u x+v x‖^2*‖v x‖^2)) at H
  rw[he] at H
  have HU:=integral_mul_norm_le_Lp_mul_Lq (p:=2) (q:=2) (by norm_num [Real.holderConjugate_iff])
    (show MemLp (fun x=>‖u x+v x‖^2) (ENNReal.ofReal 2) by simpa using hW)
    (show MemLp (fun x=>‖u x‖^2) (ENNReal.ofReal 2) by simpa using hU)
  have HV:=integral_mul_norm_le_Lp_mul_Lq (p:=2) (q:=2) (by norm_num [Real.holderConjugate_iff])
    (show MemLp (fun x=>‖u x+v x‖^2) (ENNReal.ofReal 2) by simpa using hW)
    (show MemLp (fun x=>‖v x‖^2) (ENNReal.ofReal 2) by simpa using hV)
  simp only [Real.norm_eq_abs,abs_pow,abs_of_nonneg (norm_nonneg _),Real.rpow_two,←pow_mul] at HU HV
  rw[←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at HU HV
  change _ ≤ Real.sqrt C*Real.sqrt A at HU
  change _ ≤ Real.sqrt C*Real.sqrt B at HV

  linarith

theorem lineHalfline_L4 {f g:ℝ→ℂ}(hf:MemLp f 2)(hg:MemLp g 2)
    (hf1:Integrable f)(hg1:Integrable g)(hfpos:∀ᵐ x∂volume,0<x∨f x=0)
    (hgneg:∀ᵐ x∂volume,x≤0∨g x=0):
    (∫x,‖𝓕⁻ f x‖^4)+(∫x,‖𝓕⁻ g x‖^4)≤8*(∫x,‖𝓕⁻ (f+g) x‖^4):=by
  have he:∀x,𝓕⁻ (f+g) x=𝓕⁻ f x+𝓕⁻ g x:=by
    intro x
    simp only [lineFourierInv_function,Pi.add_apply,mul_add]
    rw[integral_add]
    · exact hf1.mono (by
        have H:Measurable (fun s=>linePhase s x):=by unfold linePhase;fun_prop
        exact H.aestronglyMeasurable.mul hf1.aestronglyMeasurable) (ae_of_all _ fun x=>by simp[norm_mul])
    · exact hg1.mono (by
        have H:Measurable (fun s=>linePhase s x):=by unfold linePhase;fun_prop
        exact H.aestronglyMeasurable.mul hg1.aestronglyMeasurable) (ae_of_all _ fun x=>by simp[norm_mul])
  have hF:=lineInv_square_memLp (hf.add hg) (hf1.add hg1)
  simp only [he] at hF ⊢
  exact quartic_pair_bound (lineInv_square_memLp hf hf1) (lineInv_square_memLp hg hg1)
      hF (lineSquareVol_orthogonal hf hg hf1 hg1 hfpos hgneg)

end
end R532.CFJLZSelection
