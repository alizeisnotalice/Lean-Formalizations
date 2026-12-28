module
public import R533.ActualRationalLPGrid

@[expose] public section
namespace R533.Actual
open Real Set Finset Filter MeasureTheory Complex
open scoped BigOperators ENNReal ComplexConjugate
noncomputable section

theorem laurent_parseval_bound {m:ℕ}(n:Fin m→ℤ)(hn:Function.Injective n)(a:Fin m→ℂ):
    (∑i,‖a i‖^2)≤(circleNorm n a)^2:=by
  let μ:=@AddCircle.haarAddCircle (1:ℝ) _
  let v:Fin m→Lp ℂ 2 μ:=fun i=>AddCircle.fourierLp 2 (n i)
  let f:Lp ℂ 2 μ:=∑i,a i • v i
  have hv:Orthonormal ℂ v:=AddCircle.orthonormal_fourier.comp n hn
  have hInner:=hv.inner_sum a a Finset.univ
  have hEq:‖f‖^2=∑i,‖a i‖^2:=by
    rw[InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
    change (inner ℂ (∑i,a i • v i) (∑i,a i • v i)).re=_
    rw[hInner,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw[mul_comm,Complex.mul_conj]
    simp[Complex.sq_norm]
  have hvCoe(i:Fin m):((v i):AddCircle (1:ℝ)→ℂ)=ᵐ[μ]AddCircle.fourier (n i):=AddCircle.coeFn_fourierLp 2 (n i)
  have hTerm(i:Fin m):((a i • v i:Lp ℂ 2 μ):AddCircle (1:ℝ)→ℂ)=ᵐ[μ](fun x=>a i*AddCircle.fourier (n i) x):=
    (Lp.coeFn_smul _ _).trans ((hvCoe i).fun_comp (fun z=>a i*z))
  have hF:((f):AddCircle (1:ℝ)→ℂ)=ᵐ[μ]haarLaurent n a:=by
    unfold f
    have H:((∑i,a i • v i:Lp ℂ 2 μ):AddCircle (1:ℝ)→ℂ)=ᵐ[μ]∑i,((a i • v i:Lp ℂ 2 μ):AddCircle (1:ℝ)→ℂ):=Lp.coeFn_finsetSum _ _
    refine H.trans ((eventuallyEq_sum fun i _=>hTerm i).trans (Filter.Eventually.of_forall ?_))
    intro x
    simp[haarLaurent,Finset.sum_apply]
  have hB:∀ᵐ x ∂μ,‖f x‖≤circleNorm n a:=by
    filter_upwards [hF] with x hx
    rw[hx,haarLaurent_toCircle]
    exact circleNorm_bound n a _ (Circle.norm_coe _)
  have hNorm:‖f‖≤circleNorm n a:=by
    have H:=Lp.norm_le_of_ae_bound (circleNorm_nonneg n a) hB
    simpa [μ,MeasureTheory.measureUnivNNReal] using H
  rw[←hEq]
  exact pow_le_pow_left₀ (norm_nonneg _) hNorm 2

theorem actual_four_mass_le_two_norm (n:Fin 4→ℤ)(hn:Function.Injective n)(a:Fin 4→ℂ):
    coefficientMass a≤2*circleNorm n a:=by
  have hP:=laurent_parseval_bound n hn a
  unfold coefficientMass
  rw[Fin.sum_univ_four] at hP ⊢
  have hA:0≤‖a 0‖+‖a 1‖+‖a 2‖+‖a 3‖:=by positivity
  have hB:0≤2*circleNorm n a:=by positivity [circleNorm_nonneg n a]
  have hCS:(‖a 0‖+‖a 1‖+‖a 2‖+‖a 3‖)^2≤4*(‖a 0‖^2+‖a 1‖^2+‖a 2‖^2+‖a 3‖^2):=by
    nlinarith[sq_nonneg (‖a 0‖-‖a 1‖),sq_nonneg (‖a 0‖-‖a 2‖),sq_nonneg (‖a 0‖-‖a 3‖),
      sq_nonneg (‖a 1‖-‖a 2‖),sq_nonneg (‖a 1‖-‖a 3‖),sq_nonneg (‖a 2‖-‖a 3‖)]
  nlinarith

theorem actual_four_sidon_le_two (n:Fin 4→ℤ)(hn:Function.Injective n):sidonConstant n≤2:=by
  apply (sidonConstant_isLeast (by decide :0<4) n hn).2
  intro a M hM
  exact (actual_four_mass_le_two_norm n hn a).trans (mul_le_mul_of_nonneg_left (circleNorm_le_of_bound n a hM) (by norm_num))

end
end R533.Actual
