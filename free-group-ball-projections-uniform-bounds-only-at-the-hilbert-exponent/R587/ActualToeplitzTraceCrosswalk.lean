module
public import R587.ActualToeplitzPairing
public import R587.ActualAmplifiedNorm
@[expose] public section
noncomputable section
namespace R587
open Matrix Complex
open scoped InnerProductSpace BigOperators ENNReal

theorem groupVectorTrace_pair {Γ:Type*}[Group Γ][DecidableEq Γ](A B:GroupOp Γ):
    groupVectorTrace (star B*A)=∑' g,star ((B deltaIdentity) g)*(A deltaIdentity) g:=by
  unfold groupVectorTrace
  change ⟪(deltaIdentity:GroupHilbert Γ),ContinuousLinearMap.adjoint B (A deltaIdentity)⟫_ℂ=_
  rw [ContinuousLinearMap.adjoint_inner_right,lp.inner_eq_tsum]
  congr with g
  simp [RCLike.inner_apply,mul_comm]

theorem ampVectorTrace_pair {Γ:Type*}[Group Γ][DecidableEq Γ]{k:ℕ}
    (A B:Matrix (Fin k) (Fin k) (GroupOp Γ)):
    ampVectorTrace (star (ampBlock B)*ampBlock A)=
      (∑ x:Fin k×Fin k,∑' g:Γ,star ((B x.1 x.2 deltaIdentity) g)*(A x.1 x.2 deltaIdentity) g)/(k:ℂ):=by
  rw [←ampBlock_star,←ampBlock_mul,ampVectorTrace_block]
  have he:∀j:Fin k,groupVectorTrace ((star B*A) j j)=∑i:Fin k,groupVectorTrace (star (B i j)*A i j):=by
    intro j
    unfold groupVectorTrace
    simp only [Matrix.mul_apply,Matrix.star_apply,_root_.sum_apply,inner_sum]
  simp_rw [he,groupVectorTrace_pair]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  ring

theorem toeplitzScalarCoeff_norm_bound (I:Set ℝ)(l:ℤ)(hIf:MeasureTheory.volume I<⊤):
    ‖toeplitzScalarCoeff I l‖≤ (MeasureTheory.volume.real I)/(2*Real.pi):=by
  unfold toeplitzScalarCoeff
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h:=MeasureTheory.norm_integral_le_integral_norm (μ:=(MeasureTheory.volume:MeasureTheory.Measure ℝ).restrict I)
    (fun t=>toeplitzPhase (-(l:ℝ)*t))
  simpa only [toeplitzPhase_norm,MeasureTheory.integral_const,MeasureTheory.measureReal_restrict_apply_univ,smul_eq_mul,mul_one] using h

/-- Exact normalized trace-pairing crosswalk on actual amplified
operators with the paper's entry Fourier coefficients. The only input
here is those actual coefficients; the numerical pairing is derived. -/
theorem actual_toeplitz_amplified_trace_pair {Γ:Type*}[Group Γ][DecidableEq Γ]{k:ℕ}
    (A B:Matrix (Fin k) (Fin k) (GroupOp Γ))(z:Γ→ℂ)(r a:Γ→ℤ)(I J:Set ℝ)
    (hIf:MeasureTheory.volume I<⊤)(hJf:MeasureTheory.volume J<⊤)
    (hz:Summable (fun g=>‖z g‖^2))
    (hA:∀i j g,(A i j deltaIdentity) g=
      if r g+a g≤(i.val:ℤ)-j.val then z g*toeplitzScalarCoeff I ((i.val:ℤ)-j.val-r g) else 0)
    (hB:∀i j g,(B i j deltaIdentity) g=z g*toeplitzScalarCoeff J ((i.val:ℤ)-j.val-r g)):
    (ampVectorTrace (star (ampBlock B)*ampBlock A)).im=
      toeplitzScalarWeightedPair k r a (fun g=>‖z g‖^2) I J:=by
  classical
  let f:Fin k×Fin k→Γ→ℂ:=fun x g=>if r g+a g≤(x.1.val:ℤ)-x.2.val then
      (‖z g‖^2:ℝ)* (toeplitzScalarCoeff I ((x.1.val:ℤ)-x.2.val-r g)*
        star (toeplitzScalarCoeff J ((x.1.val:ℤ)-x.2.val-r g))) else 0
  have hident:∀x g,star ((B x.1 x.2 deltaIdentity) g)*(A x.1 x.2 deltaIdentity) g=f x g:=by
    intro x g
    rw [hA,hB]
    unfold f
    split_ifs
    · simp only [star_mul]
      have hz':star (z g)*z g=((‖z g‖^2:ℝ):ℂ):=by
        rw [←Complex.normSq_eq_norm_sq]
        exact Complex.normSq_eq_conj_mul_self.symm
      rw [←hz']
      ring
    · simp
  have hf:∀x,Summable (f x):=by
    intro x
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _
       (hz.mul_right ((MeasureTheory.volume.real I/(2*Real.pi))*(MeasureTheory.volume.real J/(2*Real.pi))))
    intro g
    unfold f
    split_ifs
    · rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      gcongr
      · exact toeplitzScalarCoeff_norm_bound I _ hIf
      · exact toeplitzScalarCoeff_norm_bound J _ hJf
    · rw [norm_zero]
      positivity
  rw [ampVectorTrace_pair]
  simp_rw [hident]
  rw [←Summable.tsum_finsetSum (fun x _=>hf x)]
  rw [←tsum_div_const]
  have hFin:∀s:Finset (Fin k×Fin k),Summable (fun g=>∑ x∈s,f x g):=by
    intro s
    induction s using Finset.induction_on with
    | empty=>simp
    | insert a s ha ih=>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  have hsum:Summable (fun g=>(∑ x:Fin k×Fin k,f x g)/(k:ℂ)):=
    (hFin Finset.univ).div_const _
  have him:=Complex.imCLM.map_tsum hsum
  change (∑' g, (∑ x:Fin k×Fin k,f x g)/(k:ℂ)).im=
      ∑' g,((∑ x:Fin k×Fin k,f x g)/(k:ℂ)).im at him
  rw [him]
  unfold toeplitzScalarWeightedPair
  apply tsum_congr
  intro g
  have he:(∑ x:Fin k×Fin k,f x g)/(k:ℂ)=
      (‖z g‖^2:ℝ)*toeplitzScalarEntryPair k (r g) (a g) I J:=by
    unfold toeplitzScalarEntryPair
    rw [←mul_div_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    unfold f
    split_ifs <;> simp
  rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

end R587
