module
public import R587.PublicPaperVocabulary
public import R587.ActualToeplitzMultiplicity
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Complex
open scoped BigOperators ENNReal

-- R587.toeplitzScalarCoeff is defined in the literal public mathematical vocabulary.

theorem toeplitzPhase_add (x y:ℝ):toeplitzPhase (x+y)=toeplitzPhase x*toeplitzPhase y:=by
  unfold toeplitzPhase
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]

theorem toeplitzPhase_conj (x:ℝ):star (toeplitzPhase x)=toeplitzPhase (-x):=by
  unfold toeplitzPhase
  rw [Complex.star_def,←Complex.exp_conj]
  congr 1
  simp

theorem toeplitzScalarCoeff_conj (I:Set ℝ)(l:ℤ):
    star (toeplitzScalarCoeff I l)=(∫ t in I,toeplitzPhase ((l:ℝ)*t))/(2*Real.pi:ℝ):=by
  unfold toeplitzScalarCoeff
  rw [Complex.star_def,map_div₀,←integral_conj]
  congr 1
  · apply integral_congr_ae
    exact ae_of_all _ (fun t=>by
      change star (toeplitzPhase (-(l:ℝ)*t))=toeplitzPhase ((l:ℝ)*t)
      rw [toeplitzPhase_conj]
      congr 1
      ring)
  · exact Complex.conj_ofReal (2*Real.pi)

theorem toeplitzScalarCoeff_pair (I J:Set ℝ)(l:ℤ):
    toeplitzScalarCoeff I l*star (toeplitzScalarCoeff J l)=
      (∫ z in I×ˢJ,toeplitzPhase ((l:ℝ)*(z.2-z.1)) ∂(volume.prod volume))/
        ((2*Real.pi:ℝ)^2):=by
  rw [toeplitzScalarCoeff,toeplitzScalarCoeff_conj]
  have hProd:=integral_prod_mul (μ:=(volume:Measure ℝ).restrict I) (ν:=(volume:Measure ℝ).restrict J)
      (fun s=>toeplitzPhase (-(l:ℝ)*s)) (fun t=>toeplitzPhase ((l:ℝ)*t))
  rw [Measure.prod_restrict] at hProd
  have he:(fun z:ℝ×ℝ=>toeplitzPhase (-(l:ℝ)*z.1)*toeplitzPhase ((l:ℝ)*z.2))=
      fun z:ℝ×ℝ=>toeplitzPhase ((l:ℝ)*(z.2-z.1)):=by
    funext z
    rw [←toeplitzPhase_add]
    congr 1
    ring
  rw [he] at hProd
  rw [hProd]
  ring

/-- Coefficient pairing for one frequency label, with original k²
entries and normalized trace factor 1/k. -/
def toeplitzScalarEntryPair (k:ℕ)(r a:ℤ)(I J:Set ℝ):ℂ:=
  (∑ x:Fin k×Fin k, if r+a≤(x.1.val:ℤ)-x.2.val then
      toeplitzScalarCoeff I ((x.1.val:ℤ)-x.2.val-r)*
        star (toeplitzScalarCoeff J ((x.1.val:ℤ)-x.2.val-r)) else 0)/(k:ℂ)

theorem toeplitzScalarEntryPair_integral {k:ℕ}(hk:0<k)(r a:ℤ)(I J:Set ℝ)
    (hI:MeasurableSet I)(hJ:MeasurableSet J)(hIf:volume I<⊤)(hJf:volume J<⊤):
    toeplitzScalarEntryPair k r a I J=
      (∫ z in I×ˢJ,toeplitzKernel k r a (toeplitzPhase (z.2-z.1)) ∂(volume.prod volume))/
        ((2*Real.pi:ℝ)^2):=by
  classical
  let μ:Measure (ℝ×ℝ):=(volume:Measure ℝ).prod volume
  let R:=I×ˢJ
  have hR:MeasurableSet R:=hI.prod hJ
  have hRf:μ R<⊤:=by change (volume.prod volume) (I×ˢJ)<⊤;rw [Measure.prod_prod];exact ENNReal.mul_lt_top hIf hJf
  let ν:=μ.restrict R
  haveI:IsFiniteMeasure ν:=⟨by unfold ν;rw [Measure.restrict_apply MeasurableSet.univ,univ_inter];exact hRf⟩
  let G:Fin k×Fin k→ℝ×ℝ→ℂ:=fun x z=>if r+a≤(x.1.val:ℤ)-x.2.val then
    toeplitzPhase ((((x.1.val:ℤ)-x.2.val-r:ℤ):ℝ)*(z.2-z.1)) else 0
  have hG:∀x,Integrable (G x) ν:=by
    intro x
    dsimp [G]
    split_ifs
    · apply Integrable.of_bound (toeplitzPhase_continuous.comp (continuous_const.mul (continuous_snd.sub continuous_fst))).aestronglyMeasurable 1
      exact ae_of_all _ (fun _=>(toeplitzPhase_norm _).le)
    · exact integrable_const 0
  have hEq:∀x:Fin k×Fin k,(if r+a≤(x.1.val:ℤ)-x.2.val then
      toeplitzScalarCoeff I ((x.1.val:ℤ)-x.2.val-r)*
        star (toeplitzScalarCoeff J ((x.1.val:ℤ)-x.2.val-r)) else 0)=
      (∫ z,G x z ∂ν)/((2*Real.pi:ℝ)^2):=by
    intro x
    dsimp [G,ν,μ,R]
    split_ifs
    · exact toeplitzScalarCoeff_pair I J _
    · simp
  unfold toeplitzScalarEntryPair
  simp_rw [hEq]
  rw [←Finset.sum_div,←integral_finsetSum _ (fun i _=>hG i)]
  have hPoint:∀z:ℝ×ℝ,(∑ x:Fin k×Fin k,G x z)/(k:ℂ)=
      toeplitzKernel k r a (toeplitzPhase (z.2-z.1)):=by
    intro z
    unfold G
    simp_rw [←toeplitzPhase_pow]
    exact toeplitz_kernel_matrix hk r a _
  rw [div_right_comm,←integral_div (r:=(k:ℂ))]
  simp_rw [hPoint]
  rfl

end R587
