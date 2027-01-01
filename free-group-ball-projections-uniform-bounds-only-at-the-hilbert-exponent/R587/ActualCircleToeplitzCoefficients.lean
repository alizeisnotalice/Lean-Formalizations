module
public import R587.ActualPhysicalToeplitzCLM
public import R587.ActualToeplitzTraceCrosswalk
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set
open scoped CStarAlgebra ComplexOrder
variable {k:ℕ}

def circlePaperWordCoeff (M:ℕ)(hM:0<M)(g:PaperGroup):ℂ:=by
  classical
  exact if h:g∈range (circleTupleGroupWord (M^3)) then
    circleTupleCoefficient (circlePaperDelta M) (paperTimeAlpha M hM) 0 (M^3) h.choose else 0

theorem circlePaperWordCoeff_word (M:ℕ)(hM:0<M)(x:CircleTuple (M^3)):
    circlePaperWordCoeff M hM (circleTupleGroupWord (M^3) x)=
      circleTupleCoefficient (circlePaperDelta M) (paperTimeAlpha M hM) 0 (M^3) x:=by
  classical
  unfold circlePaperWordCoeff
  rw [dif_pos (mem_range_self x)]
  congr 1
  exact circleTupleGroupWord_injective (M^3) (mem_range_self x).choose_spec

theorem circlePaperWordCoeff_outside (M:ℕ)(hM:0<M){g:PaperGroup}(hg:g∉range (circleTupleGroupWord (M^3))):
    circlePaperWordCoeff M hM g=0:=by
  classical
  unfold circlePaperWordCoeff
  rw [dif_neg hg]

theorem circlePaperZTerm_angle (M:ℕ)(hM:0<M)(x:CircleTuple (M^3))(t:ℝ):
    circlePaperZTerm M hM x (Circle.exp t)=
      (circleTupleCoefficient (circlePaperDelta M) (paperTimeAlpha M hM) 0 (M^3) x*
        toeplitzPhase ((FreeGroup.norm (circleTupleGroupWord (M^3) x):ℝ)*t))•
        (groupLeftUnitary (circleTupleGroupWord (M^3) x):PaperVN):=by
  rw [circlePaperZTerm_formula,circleMode_exp_nat,circleTupleGroupWord_norm]
  congr 1
  rw [←zpow_natCast (toeplitzPhase t),toeplitzPhase_pow]
  push_cast
  rfl

theorem physicalToeplitzZTerm_coeff (M:ℕ)(hM:0<M)(x:CircleTuple (M^3))
    (S:Set ℝ)(hS:IsCompact S)(hs:S⊆Ico 0 (2*Real.pi))(i j:Fin k)(g:PaperGroup):
    groupVNCoeffCLM g (physicalToeplitzMatrix S (circlePaperZTerm M hM x) i j)=
      if g=circleTupleGroupWord (M^3) x then
      circleTupleCoefficient (circlePaperDelta M) (paperTimeAlpha M hM) 0 (M^3) x*
        toeplitzScalarCoeff S ((i:ℤ)-(j:ℤ)-(FreeGroup.norm g:ℤ)) else 0:=by
  let d:=FreeGroup.norm (circleTupleGroupWord (M^3) x)
  let c:=circleTupleCoefficient (circlePaperDelta M) (paperTimeAlpha M hM) 0 (M^3) x
  let w:=circleTupleGroupWord (M^3) x
  rw [physicalToeplitzMatrix_entry S hS hs]
  have hc:Continuous (fun t:ℝ=>toeplitzPhase ((((j:ℤ)-(i:ℤ):ℤ):ℝ)*t)•circlePaperZTerm M hM x (Circle.exp t)):=
    (by unfold toeplitzPhase;fun_prop : Continuous (fun t:ℝ=>toeplitzPhase ((((j:ℤ)-(i:ℤ):ℤ):ℝ)*t))).smul
      ((circlePaperZTerm M hM x).continuous.comp Circle.exp.continuous)
  have hI:=hc.continuousOn.integrableOn_compact (μ:=volume) hS
  have hSmul:∀(a:ℝ)(X:PaperVN),groupVNCoeffCLM g (a•X)=a•groupVNCoeffCLM g X:=
    fun a X=>(groupVNCoeffCLM g).toLinearMap.map_smul_of_tower a X
  rw [hSmul,←(groupVNCoeffCLM g).integral_comp_comm hI]
  simp_rw [circlePaperZTerm_angle,map_smul,groupVNCoeffCLM_unitary]
  by_cases hg:g=w
  · have hg':g=circleTupleGroupWord (M^3) x:=hg
    simp only [if_pos hg',smul_eq_mul,mul_one]
    have H:∀t:ℝ,toeplitzPhase ((((j:ℤ)-(i:ℤ):ℤ):ℝ)*t)*(c*toeplitzPhase ((d:ℝ)*t))=
        c*toeplitzPhase (-(((i:ℤ)-(j:ℤ)-(d:ℤ):ℤ):ℝ)*t):=by
      intro t
      have he:toeplitzPhase ((((j:ℤ)-(i:ℤ):ℤ):ℝ)*t)*toeplitzPhase ((d:ℝ)*t)=
        toeplitzPhase (-(((i:ℤ)-(j:ℤ)-(d:ℤ):ℤ):ℝ)*t):=by
          rw [←toeplitzPhase_add]
          congr 1
          push_cast
          ring
      calc
        _=c*(toeplitzPhase ((((j:ℤ)-(i:ℤ):ℤ):ℝ)*t)*toeplitzPhase ((d:ℝ)*t)):=by ring
        _=_:=by rw [he]
    change (2*Real.pi)⁻¹ • ∫t in S,toeplitzPhase ((((j:ℤ)-(i:ℤ):ℤ):ℝ)*t)*
      (c*toeplitzPhase ((d:ℝ)*t))=c*toeplitzScalarCoeff S ((i:ℤ)-(j:ℤ)-(FreeGroup.norm g:ℤ))
    simp_rw [H]
    rw [integral_const_mul,show FreeGroup.norm g=d from congrArg FreeGroup.norm hg,toeplitzScalarCoeff]
    rw [Complex.real_smul,Complex.ofReal_inv]
    push_cast
    ring
  · simp [show g≠circleTupleGroupWord (M^3) x from hg]

theorem physicalToeplitzZ_coeff (M:ℕ)(hM:0<M)(hk:0<k)
    (S:Set ℝ)(hS:IsCompact S)(hne:S.Nonempty)(hs:S⊆Ico 0 (2*Real.pi))(i j:Fin k)(g:PaperGroup):
    groupVNCoeffCLM g (physicalToeplitzMatrix S (circlePaperZ M hM) i j)=
      circlePaperWordCoeff M hM g*toeplitzScalarCoeff S ((i:ℤ)-(j:ℤ)-(FreeGroup.norm g:ℤ)):=by
  let L:= (groupVNCoeffCLM g).comp ((matrixEntryCLM i j).comp (physicalToeplitzCLM hk S hS hne hs))
  have H:=(circlePaperZTerm_hasSum M hM).mapL L
  have he:∀x:CircleTuple (M^3), L (circlePaperZTerm M hM x)=
      if g=circleTupleGroupWord (M^3) x then circleTupleCoefficient (circlePaperDelta M) (paperTimeAlpha M hM) 0 (M^3) x*
        toeplitzScalarCoeff S ((i:ℤ)-(j:ℤ)-(FreeGroup.norm g:ℤ)) else 0:=
    fun x=>physicalToeplitzZTerm_coeff M hM x S hS hs i j g
  change HasSum (fun x=>L (circlePaperZTerm M hM x)) (L (circlePaperZ M hM)) at H
  simp_rw [he] at H
  change L (circlePaperZ M hM)=_
  rw [←H.tsum_eq]
  by_cases hg:g∈range (circleTupleGroupWord (M^3))
  · obtain ⟨x,rfl⟩:=hg
    rw [tsum_eq_single x,if_pos rfl,circlePaperWordCoeff_word]
    intro y hy
    apply if_neg
    exact fun h=>hy ((circleTupleGroupWord_injective (M^3) h).symm)
  · rw [circlePaperWordCoeff_outside M hM hg,zero_mul]
    have hz:∀x:CircleTuple (M^3),g≠circleTupleGroupWord (M^3) x:=fun x he=>hg ⟨x,he.symm⟩
    simp [hz]

end R587
