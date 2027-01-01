module
public import R587.ActualArbitraryCornerMomentCrosswalk
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder

theorem paper_corner_scale_exact (k:ℝ)(hk:1<k)(m:ℕ):
    (Real.sqrt (1+cornerSigma k⁻¹))⁻¹*((cornerRoot k⁻¹)⁻¹)^(m+1)=
      k^(m+1)/Real.sqrt (2*k*(2*k-1)^m):=by
  have hK:0<k:=by linarith
  have hD:0<2*k-1:=by linarith
  have hS:1+cornerSigma k⁻¹=2*k/(2*k-1):=by
    unfold cornerSigma
    have hne:2-k⁻¹≠0:=by
      have H:=inv_lt_one_of_one_lt₀ hk
      linarith
    field_simp [hK.ne',hD.ne',hne]
    rw [show k*2-1=2*k-1 by ring]
    field_simp [hD.ne']
    <;> ring
  have hR:k⁻¹*(2-k⁻¹)=(2*k-1)/k^2:=by
    field_simp [hK.ne']
  unfold cornerRoot
  rw [hS,hR]
  have hs:0<Real.sqrt (2*k/(2*k-1)):=Real.sqrt_pos.mpr (by positivity)
  have hr:0<Real.sqrt ((2*k-1)/k^2):=Real.sqrt_pos.mpr (by positivity)
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  have es:(Real.sqrt (2*k/(2*k-1)))⁻¹^2=(2*k/(2*k-1))⁻¹:=by rw [inv_pow,Real.sq_sqrt (by positivity)]
  have er:(Real.sqrt ((2*k-1)/k^2))⁻¹^2=((2*k-1)/k^2)⁻¹:=by rw [inv_pow,Real.sq_sqrt (by positivity)]
  have ep (a:ℝ):(a^(m+1))^2=(a^2)^(m+1):=by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  rw [mul_pow,es,ep,er,div_pow,Real.sq_sqrt (by positivity:0≤2*k*(2*k-1)^m)]
  rw [inv_div,inv_div,div_pow,←pow_mul,pow_succ,show 2*(m+1)=2*m+2 by omega,pow_add]
  field_simp [hK.ne',hD.ne']
  <;> ring

namespace ArbitraryGap
universe u
variable {E:Type u}[Group E][DecidableEq E]
variable {n:ℕ}

/-- Equation (3.1) with its literal k-dependent coefficient in the
original arbitrary group, not only in the cyclic projection model.
The identity follows by genuine algebraic recurrence, rather than
assuming it as a freeness or trace-transport hypothesis. -/
theorem paperLemma3_1_original_expansion
    (k:ℕ)(hk:2≤k)(Q:TracialProjection (GroupVNType E))
    (hQ:groupVNComplexTrace.complexTrace Q.val=Complex.ofReal ((k:ℝ)⁻¹)):
    ∃Q':TracialProjection (GroupVNType (G E (ExactJ E n))),
      (∀g:E,publicCoeff Q'.val (base g)=publicCoeff Q.val g) ∧
      (∀g:G E (ExactJ E n),g∉(base (E:=E) (J:=ExactJ E n)).range→publicCoeff Q'.val g=0) ∧
      ∀i:Fin n,∀m:ℕ,
        ((Polynomial.aeval (actualCornerRadial Q' (finiteU (exactLabels E n)) ((k:ℝ)⁻¹) i.val)
          (cornerScalarPoly (cornerSigma ((k:ℝ)⁻¹)) (m+1)):CornerType Q'):GroupVNType (G E (ExactJ E n)))=
          ((k:ℝ)^(m+1)/Real.sqrt (2*(k:ℝ)*(2*(k:ℝ)-1)^m))•
            ((allCornerSigns (m+1)).map (cornerWord Q'.val
              (cornerOrient (finiteU (exactLabels E n)) i.val) ((k:ℝ)⁻¹))).sum:=by
  have hkR:(2:ℝ)≤k:=by exact_mod_cast hk
  have hp:0<(k:ℝ):=by linarith
  have ht:(k:ℝ)⁻¹<1:=inv_lt_one_of_one_lt₀ (by linarith)
  let D:ProjectionData E:=⟨Q,(k:ℝ)⁻¹,inv_pos.mpr hp,ht,hQ⟩
  refine ⟨projected D,?_,?_,?_⟩
  · intro g;exact actualSubgroupVN_coeff base base_injective Q.val g
  · intro g hg;exact actualSubgroupVN_coeff_off base base_injective Q.val hg
  · intro i m
    rw [actualCorner_aeval_P,actualCornerRadial_coe]
    have hU₁:cornerOrient (finiteU (E:=E) (exactLabels E n)) i.val false*
      cornerOrient (finiteU (E:=E) (exactLabels E n)) i.val true=1:=
        (finiteU (E:=E) (exactLabels E n) i.val).property.2
    have hU₂:cornerOrient (finiteU (E:=E) (exactLabels E n)) i.val true*
      cornerOrient (finiteU (E:=E) (exactLabels E n)) i.val false=1:=
        (finiteU (E:=E) (exactLabels E n) i.val).property.1
    rw [cornerChebP_expansion _ _ D.t_pos (by linarith [D.t_lt_one]) (projected (J:=ExactJ E n) D).idem hU₁ hU₂ m,
      paper_corner_scale_exact (k:ℝ) (by linarith) m]

end ArbitraryGap
end R587
