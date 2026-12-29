module
public import R532.ActualCFJLZFourierSeriesPairing

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory AddCircle
open scoped Classical BigOperators ENNReal NNReal Topology ComplexConjugate InnerProductSpace

theorem cfjlz_fourier_polynomial_energy (J:Finset ℤ)(c:ℤ→ℂ):
    ∫s in (-2:ℝ)..2,‖∑j∈J,c j*cfjlzFourierMode j s‖^2=4*∑j∈J,‖c j‖^2:=by
  letI:Fact (0<(4:ℝ)):=⟨by norm_num⟩
  let v:=fun j:ℤ=>AddCircle.fourierLp (T:=4) 2 (-j)
  let P:=∑j∈J,c j • v j
  have hO:Orthonormal ℂ v:=(AddCircle.orthonormal_fourier (T:=4)).comp (fun j:ℤ=>-j) neg_injective
  have hI:⟪P,P⟫_ℂ=∑j∈J,conj (c j)*c j:=by
    unfold P
    exact hO.inner_sum c c J
  have hN:‖P‖^2=∑j∈J,‖c j‖^2:=by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),hI]
    change (∑j∈J,conj (c j)*c j).re=_
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Complex.mul_re,Complex.sq_norm,Complex.normSq_apply]
    simp
  have hPn:(fun t:AddCircle (4:ℝ)=>‖P t‖^2)=ᵐ[haarAddCircle]
      fun t=>‖∑j∈J,c j*AddCircle.fourier (-j) t‖^2:=by
    have hSum:((P:MeasureTheory.Lp ℂ 2 (@haarAddCircle (4:ℝ) _)):AddCircle (4:ℝ)→ℂ)=ᵐ[haarAddCircle]
      fun t=>∑j∈J,c j*AddCircle.fourier (-j) t:=by
      unfold P
      apply (MeasureTheory.Lp.coeFn_fun_finsetSum _ _).trans
      have H:∀j∈J, (fun t:AddCircle (4:ℝ)=>(c j • v j:MeasureTheory.Lp ℂ 2 haarAddCircle) t)=ᵐ[haarAddCircle] fun t=>c j*AddCircle.fourier (-j) t :=by
        intro j hj
        filter_upwards [MeasureTheory.Lp.coeFn_smul (c j) (v j),AddCircle.coeFn_fourierLp 2 (-j)] with t h1 h2
        change (c j • v j:MeasureTheory.Lp ℂ 2 haarAddCircle) t=c j*AddCircle.fourier (-j) t
        rw [h1]
        change c j*(AddCircle.fourierLp 2 (-j):AddCircle (4:ℝ)→ℂ) t = _
        rw [h2]
      filter_upwards [(eventually_all_finset J).mpr H] with t ht
      exact Finset.sum_congr rfl ht
    filter_upwards [hSum] with t ht
    rw [ht]
  have hLift:(fun t:AddCircle (4:ℝ)=>‖∑j∈J,c j*AddCircle.fourier (-j) t‖^2)=
      AddCircle.liftIoc (4:ℝ) (-2) (fun s=>‖∑j∈J,c j*cfjlzFourierMode j s‖^2):=by
    funext t
    let s:ℝ:=(AddCircle.equivIoc (4:ℝ) (-2) t).val
    have hs:s∈Ioc (-2:ℝ) ((-2:ℝ)+4):=(AddCircle.equivIoc (4:ℝ) (-2) t).property
    have ht:(s:AddCircle (4:ℝ))=t:=AddCircle.coe_equivIoc
    rw [←ht,AddCircle.liftIoc_coe_apply hs]
    simp_rw [cfjlzFourierMode_eq_circle]
  have hInt:(∫t:AddCircle (4:ℝ),‖P t‖^2∂haarAddCircle)=‖P‖^2:=by
    have H:=congrArg (@RCLike.re ℂ _) (MeasureTheory.L2.inner_def P P)
    rw [←integral_re] at H
    · simp only [←norm_sq_eq_re_inner] at H
      exact H.symm
    · exact MeasureTheory.L2.integrable_inner P P
  rw [integral_congr_ae hPn,hLift,AddCircle.integral_haarAddCircle,AddCircle.integral_liftIoc_eq_intervalIntegral] at hInt
  norm_num [smul_eq_mul] at hInt
  rw [hN] at hInt
  linarith

end R532.CFJLZSelection
