module
public import R587.ActualCircleFourierExpansion
public import R587.ActualCircleProductNorms
@[expose] public section
noncomputable section
namespace R587
open Set
open scoped CStarAlgebra ComplexOrder

abbrev CircleExponentIndex:=ℕ⊕ℕ

def circleSignedExponent : CircleExponentIndex→ℤ
  | .inl m=>m
  | .inr m=>-((m+1:ℕ):ℤ)

def circleSignedDegree (i:CircleExponentIndex):ℕ:=(circleSignedExponent i).natAbs

theorem circleSignedExponent_injective : Function.Injective circleSignedExponent:=by
  intro i j h
  rcases i with i|i <;> rcases j with j|j <;> simp [circleSignedExponent] at h ⊢ <;> omega

def circleSignedCoeffReal (δ:ℝ):CircleExponentIndex→ℝ
  | .inl 0=>1-2*δ
  | .inl (m+1)=>blaschkeCoeff δ (m+1)
  | .inr m=>blaschkeCoeff δ (m+1)

def circleSignedCoeff (δ α:ℝ)(j:CircleExponentIndex):ℂ:=
  ((Real.sqrt (circleWaveNormSq δ))⁻¹:ℝ) •
    ((circleSignedCoeffReal δ j:ℂ)*toeplitzPhase (-α)^circleSignedDegree j)

theorem circleSignedDegree_inl (m:ℕ):circleSignedDegree (.inl m)=m:=by simp [circleSignedDegree,circleSignedExponent]
theorem circleSignedDegree_inr (m:ℕ):circleSignedDegree (.inr m)=m+1:=by
  change Int.natAbs (-((m+1:ℕ):ℤ))=m+1
  rw [Int.natAbs_neg,Int.natAbs_natCast]

theorem circleSignedCoeff_norm (δ α:ℝ)(j:CircleExponentIndex):
    ‖circleSignedCoeff δ α j‖=(Real.sqrt (circleWaveNormSq δ))⁻¹*|circleSignedCoeffReal δ j|:=by
  rw [circleSignedCoeff,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_mul,norm_pow,
    toeplitzPhase_norm,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem circleSignedCoeff_normSq (δ α:ℝ)(j:CircleExponentIndex):
    ‖circleSignedCoeff δ α j‖^2=(circleSignedCoeffReal δ j)^2/circleWaveNormSq δ:=by
  rw [circleSignedCoeff_norm,mul_pow,inv_pow,Real.sq_sqrt (circleWaveNormSq_pos δ).le,sq_abs]
  ring

theorem circleSignedCoeff_abs_summable (δ α:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    Summable (fun j=>‖circleSignedCoeff δ α j‖):=by
  have H:Summable (fun m:ℕ=>|blaschkeCoeff δ (m+1)|):=
    (summable_nat_add_iff 1).mpr (blaschkeCoeff_abs_summable δ hδ hδ1)
  have hL:Summable ((fun j=>‖circleSignedCoeff δ α j‖) ∘ Sum.inl):=by
    apply (summable_nat_add_iff 1).mp
    convert H.mul_left (Real.sqrt (circleWaveNormSq δ))⁻¹ using 1
    funext m
    simp only [Function.comp_apply,circleSignedCoeff_norm,circleSignedCoeffReal]
  have hR:Summable ((fun j=>‖circleSignedCoeff δ α j‖) ∘ Sum.inr):=by
    convert H.mul_left (Real.sqrt (circleWaveNormSq δ))⁻¹ using 1
    funext m
    simp [circleSignedCoeff_norm,circleSignedCoeffReal]
  exact (hL.hasSum.sum hR.hasSum).summable

theorem circleSignedCoeff_mass (δ α:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    HasSum (fun j=>‖circleSignedCoeff δ α j‖^2) 1:=by
  have H:HasSum (fun m:ℕ=>(blaschkeCoeff δ (m+1))^2) (2*δ-δ^2):=by
    have H':=(hasSum_nat_add_iff' 1).mpr (blaschkeCoeff_mass hδ hδ1)
    simpa [blaschkeCoeff] using H'
  have hL:HasSum ((fun j=>‖circleSignedCoeff δ α j‖^2) ∘ Sum.inl)
      (((1-2*δ)^2+(2*δ-δ^2))/circleWaveNormSq δ):=by
    apply (hasSum_nat_add_iff' 1).mp
    have H':=H.div_const (circleWaveNormSq δ)
    convert H' using 1
    · funext m
      simp [circleSignedCoeff_normSq,circleSignedCoeffReal]
    · simp [circleSignedCoeff_normSq,circleSignedCoeffReal]
      ring
  have hR:HasSum ((fun j=>‖circleSignedCoeff δ α j‖^2) ∘ Sum.inr)
      ((2*δ-δ^2)/circleWaveNormSq δ):=by
    convert H.div_const (circleWaveNormSq δ) using 1
    funext m
    simp [circleSignedCoeff_normSq,circleSignedCoeffReal]
  convert hL.sum hR using 1
  unfold circleWaveNormSq
  field_simp [show 1+2*δ^2≠0 by nlinarith [sq_nonneg δ]]
  <;> ring

theorem circleSignedCoeff_degree_mass (δ α:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    HasSum (fun j=>(circleSignedDegree j:ℝ)*‖circleSignedCoeff δ α j‖^2)
      (2/circleWaveNormSq δ):=by
  have H:HasSum (fun m:ℕ=>((m+1:ℕ):ℝ)*(blaschkeCoeff δ (m+1))^2) 1:=by
    have H':=(hasSum_nat_add_iff' 1).mpr (blaschkeCoeff_first_moment hδ hδ1)
    simpa using H'
  have hL:HasSum ((fun j=>(circleSignedDegree j:ℝ)*‖circleSignedCoeff δ α j‖^2) ∘ Sum.inl)
      (1/circleWaveNormSq δ):=by
    apply (hasSum_nat_add_iff' 1).mp
    convert H.div_const (circleWaveNormSq δ) using 1
    · funext m
      simp [circleSignedDegree_inl,circleSignedCoeff_normSq,circleSignedCoeffReal]
      ring
    · simp [circleSignedDegree_inl]
  have hR:HasSum ((fun j=>(circleSignedDegree j:ℝ)*‖circleSignedCoeff δ α j‖^2) ∘ Sum.inr)
      (1/circleWaveNormSq δ):=by
    convert H.div_const (circleWaveNormSq δ) using 1
    funext m
    simp [circleSignedDegree_inr,circleSignedCoeff_normSq,circleSignedCoeffReal]
    ring
  convert hL.sum hR using 1
  ring

def circleSignedWaveTerm (δ α t:ℝ)(j:CircleExponentIndex):C(Circle,ℂ):=
  (circleSignedCoeff δ α j*toeplitzPhase t^circleSignedDegree j)•circleMode (circleSignedExponent j)

theorem circleSignedWaveTerm_norm (δ α t:ℝ)(j:CircleExponentIndex):
    ‖circleSignedWaveTerm δ α t j‖=‖circleSignedCoeff δ α j‖:=by
  rw [circleSignedWaveTerm,norm_smul,norm_mul,norm_pow,toeplitzPhase_norm,one_pow,mul_one,circleMode_norm,mul_one]

theorem circleSignedWaveTerm_hasSum (δ α t:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    HasSum (circleSignedWaveTerm δ α t) (circleNormalizedWave δ (t-α) hδ hδ1):=by
  let c:ℂ:=(Real.sqrt (circleWaveNormSq δ))⁻¹
  have hL:HasSum ((circleSignedWaveTerm δ α t) ∘ Sum.inl)
      (c•(1-(δ:ℂ)•(1:C(Circle,ℂ))+circleWave δ (t-α) hδ hδ1)):=by
    have H:=(hasSum_nat_add_iff' 1).mpr (circleWave_hasSum δ (t-α) hδ hδ1)
    have H':=HasSum.const_smul c H
    apply (hasSum_nat_add_iff' 1).mp
    convert H' using 1
    · funext m
      simp only [Function.comp_apply,circleSignedWaveTerm,circleSignedCoeff,circleSignedCoeffReal,circleSignedDegree_inl,
        circleSignedExponent,circleWaveTerm,smul_smul]
      rw [sub_eq_add_neg,←toeplitzPhase_mul_add,mul_pow]
      congr 1
      simp only [Complex.real_smul]
      dsimp [c]
      push_cast
      ring
    · have he:circleSignedWaveTerm δ α t (.inl 0)=c•((1-2*(δ:ℂ))•(1:C(Circle,ℂ))):=by
        unfold circleSignedWaveTerm circleSignedCoeff
        simp only [circleSignedCoeffReal,circleSignedDegree_inl,circleSignedExponent,pow_zero,mul_one,Int.ofNat_zero,circleMode_zero]
        dsimp [c]
        push_cast
        simp only [Complex.real_smul,smul_smul]
      have he':circleWaveTerm δ (t-α) 0=(-(δ:ℂ))•(1:C(Circle,ℂ)):=by
        simp [circleWaveTerm,blaschkeCoeff,circleMode_zero]
      simp only [Finset.sum_range_one,Function.comp_apply,he,he']
      module
  have hR:HasSum ((circleSignedWaveTerm δ α t) ∘ Sum.inr)
      (c•(circleWaveReverse δ (t-α) hδ hδ1+(δ:ℂ)•(1:C(Circle,ℂ)))):=by
    have H:=(hasSum_nat_add_iff' 1).mpr (circleWaveReverse_hasSum δ (t-α) hδ hδ1)
    have H':=HasSum.const_smul c H
    convert H' using 1
    · funext m
      simp only [Function.comp_apply,circleSignedWaveTerm,circleSignedCoeff,circleSignedCoeffReal,circleSignedDegree_inr,
        circleSignedExponent,circleWaveReverseTerm,smul_smul]
      rw [sub_eq_add_neg,←toeplitzPhase_mul_add,mul_pow]
      congr 1
      simp only [Complex.real_smul]
      dsimp [c]
      push_cast
      ring
    · simp [Finset.sum_range_one,circleWaveReverseTerm,blaschkeCoeff,circleMode_zero]
  convert hL.sum hR using 1
  unfold circleNormalizedWave circleWavePair
  dsimp [c]
  module

end R587
