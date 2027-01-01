module
public import R587.ActualArbitraryGapCoefficients
public import R587.ActualGapChoiceProbability
@[expose] public section
noncomputable section
namespace R587
namespace ArbitraryGap
open Set
open scoped ENNReal InnerProductSpace CStarAlgebra ComplexOrder
universe u
variable {E J:Type u}[Group E][DecidableEq E][DecidableEq J]

def gapMass (D:ProjectionData E ) (b:Bool):ℝ:=
  if b then D.t*(1-D.t) else D.t

theorem gapMass_pos (D:ProjectionData E ) (b:Bool):0<gapMass D b:=by
  cases b
  · exact D.t_pos
  · exact mul_pos D.t_pos (sub_pos.mpr D.t_lt_one)

theorem projection_column_mass (D:ProjectionData E):
    ‖(D.Q.val:GroupOp E) deltaIdentity‖^2=D.t:=by
  have H:=groupVectorTrace_star_mul (D.Q.val:GroupOp E)
  have hstar:star (D.Q.val:GroupOp E)=(D.Q.val:GroupOp E):=
    congrArg Subtype.val D.Q.selfadjoint.star_eq
  have hidem:(D.Q.val:GroupOp E)*D.Q.val=D.Q.val:=congrArg Subtype.val D.Q.idem
  have htr:groupVectorTrace (D.Q.val:GroupOp E)=(D.t:ℂ):=D.trace
  rw [hstar,hidem,htr] at H
  exact_mod_cast H.symm

theorem centered_column_mass (D:ProjectionData E):
    ‖((originalGap D true:GroupVNType E):GroupOp E) deltaIdentity‖^2=D.t*(1-D.t):=by
  let P:GroupOp E:=D.Q.val
  let q:ℝ:=D.t
  have hs:star P=P:=congrArg Subtype.val D.Q.selfadjoint.star_eq
  have hi:P*P=P:=congrArg Subtype.val D.Q.idem
  have ht:groupVectorTrace P=(q:ℂ):=D.trace
  have hC:((originalGap D true:GroupVNType E):GroupOp E)=P-q•1:=by rfl
  rw [hC]
  have hS:star (P-q•(1:GroupOp E))=P-q•1:=by
    rw [star_sub,hs,star_smul,star_one,star_trivial]
  have hE:(P-q•(1:GroupOp E))*(P-q•1)=(1-2*q)•P+q^2•1:=by
    rw [sub_mul,mul_sub,mul_sub,hi,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_one,one_mul,one_mul,smul_smul]
    rw [sub_smul,one_smul,mul_smul,pow_two]
    module
  have H:=groupVectorTrace_star_mul (P-q•(1:GroupOp E))
  rw [hS,hE,groupVectorTrace_add,groupVectorTrace_real_smul,groupVectorTrace_real_smul,ht,groupVectorTrace_one] at H
  change ((1-2*q:ℝ):ℂ)*(q:ℂ)+((q^2:ℝ):ℂ)*1=((‖(P-q•(1:GroupOp E)) deltaIdentity‖^2:ℝ):ℂ) at H
  rw [mul_one,←Complex.ofReal_mul,←Complex.ofReal_add] at H
  have hh':(1-2*q)*q+q^2=‖(P-q•(1:GroupOp E)) deltaIdentity‖^2:=by exact_mod_cast H
  change ‖(P-q•(1:GroupOp E)) deltaIdentity‖^2=q*(1-q)
  nlinarith

theorem gapColumnMass (D:ProjectionData E ) (b:Bool):
    ‖((originalGap D b:GroupVNType E):GroupOp E) deltaIdentity‖^2=gapMass D b:=by
  cases b
  · exact projection_column_mass D
  · exact centered_column_mass D

theorem squareColumn_summable {Γ:Type u}[Group Γ](x:GroupHilbert Γ):
    Summable (fun g:Γ=>‖x g‖^2):=by
  have H:Summable (fun g:Γ=>‖x g‖^(2:ℝ≥0∞).toReal):=(lp.memℓp x).summable (by norm_num)
  simpa [Real.rpow_natCast] using H

theorem squareColumn_sum {Γ:Type u}[Group Γ](x:GroupHilbert Γ):
    (∑'g:Γ,‖x g‖^2)=‖x‖^2:=by
  have H:=lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) x
  simpa [Real.rpow_natCast] using H.symm

def gapWeight (D:ProjectionData E ) (b:Bool ) (g:E):ℝ:=
  ‖groupVNCoeffCLM g (originalGap D b)‖^2 / gapMass D b

theorem gapWeight_nonneg (D:ProjectionData E ) (b:Bool ) (g:E):0≤gapWeight D b g:=
  div_nonneg (sq_nonneg _) (gapMass_pos D b).le

theorem gapWeight_summable (D:ProjectionData E ) (b:Bool):Summable (gapWeight D b):=by
  unfold gapWeight
  exact (squareColumn_summable (((originalGap D b:GroupVNType E):GroupOp E) deltaIdentity)).div_const _

theorem gapWeight_sum (D:ProjectionData E ) (b:Bool):(∑'g,gapWeight D b g)=1:=by
  unfold gapWeight
  rw [tsum_div_const]
  change (∑'g:E,‖((originalGap D b:GroupVNType E):GroupOp E) deltaIdentity g‖^2)/gapMass D b=1
  rw [squareColumn_sum,gapColumnMass,div_self (gapMass_pos D b).ne']

/-- Actual squared-coefficient PMF on an arbitrary (possibly
uncountable) discrete group. The summability proof uses the true ℓ² column. -/
def law (D:ProjectionData E ) (b:Bool):PMF E:=
  ⟨fun g=>ENNReal.ofReal (gapWeight D b g),by
    apply (CompleteLattice.summable : Summable (fun g=>ENNReal.ofReal (gapWeight D b g))).hasSum_iff.mpr
    rw [←ENNReal.ofReal_tsum_of_nonneg (gapWeight_nonneg D b) (gapWeight_summable D b),gapWeight_sum]
    simp⟩

theorem gapWeight_allowed_hasSum (D:ProjectionData E ) (b:Bool):
    HasSum (fun g:{g:E//allowed b g}=>gapWeight D b g.val) 1:=by
  have H:Summable (fun g:{g:E//allowed b g}=>gapWeight D b g.val):=
    (gapWeight_summable D b).comp_injective Subtype.val_injective
  have hS:Function.support (gapWeight D b)⊆{g|allowed b g}:=by
    intro x hx
    change allowed b x
    intro h
    subst b
    intro he
    subst x
    apply hx
    unfold gapWeight
    rw [originalGap_center_identity]
    simp
  have hEq:(∑'g:{g:E//allowed b g},gapWeight D b g.val)=1:=
    (tsum_subtype_eq_of_support_subset hS).trans (gapWeight_sum D b)
  rw [←hEq]
  exact H.hasSum

def Choice.weight (D:ProjectionData E){w:List (J×Bool)}{b:Bool}:Choice E J w b→ℝ
  | .last g _=>gapWeight D b g
  | .next g _ T=>gapWeight D b g*T.weight D

def choiceMass (D:ProjectionData E):(w:List (J×Bool))→Bool→ℝ
  | [],b=>gapMass D b
  | a::w,b=>gapMass D b*choiceMass D w (nextFlag a w)

theorem choiceMass_pos (D:ProjectionData E ) (w:List (J×Bool) ) (b:Bool):0<choiceMass D w b:=by
  induction w generalizing b with
  | nil=>exact gapMass_pos D b
  | cons a w ih=>exact mul_pos (gapMass_pos D b) (ih (nextFlag a w))

theorem singleWeight (D:ProjectionData E ) (b:Bool ) (g:E):
    ‖groupVNCoeffCLM g (originalGap D b)‖^2=gapMass D b*gapWeight D b g:=by
  unfold gapWeight
  field_simp [(gapMass_pos D b).ne']

theorem gapFactor_sq_mass (D:ProjectionData E){w:List (J×Bool)}{b:Bool}(C:Choice E J w b):
    ‖groupVNCoeffCLM C.groupWord (gapFactor D w b)‖^2=choiceMass D w b*C.weight D:=by
  rw [gapFactor_coeff]
  induction C with
  | last g h=>exact singleWeight D _ _
  | @next a w b g hg C ih=>
    rw [Choice.coefficient,norm_mul,mul_pow,singleWeight,ih,Choice.weight,choiceMass]
    ring

def choiceLastEquiv (b:Bool):Choice E J [] b≃{g:E//allowed b g} where
  toFun C:=⟨C.headGap,C.headAllowed⟩
  invFun g:=Choice.last g.val g.property
  left_inv C:=by cases C;rfl
  right_inv _:=rfl

def choiceNextEquiv {a:J×Bool}{w:List (J×Bool)}{b:Bool}:
    Choice E J (a::w) b≃{g:E//allowed b g}×Choice E J w (nextFlag a w) where
  toFun C:=match C with | .next g h tail=>(⟨g,h⟩,tail)
  invFun x:=Choice.next x.1.val x.1.property x.2
  left_inv C:=by cases C;rfl
  right_inv _:=rfl

theorem choiceWeight_nonneg (D:ProjectionData E){w:List (J×Bool)}{b:Bool}(C:Choice E J w b):
    0≤C.weight D:=by
  induction C with
  | last g h=>exact gapWeight_nonneg _ _ _
  | next g h C ih=>exact mul_nonneg (gapWeight_nonneg D _ _) ih

theorem choiceWeight_hasSum (D:ProjectionData E ) (w:List (J×Bool) ) (b:Bool):
    HasSum (fun C:Choice E J w b=>C.weight D) 1:=by
  induction w generalizing b with
  | nil=>
    have h:=(choiceLastEquiv (E:=E) (J:=J) b).hasSum_iff.mpr (gapWeight_allowed_hasSum D b)
    convert h using 1
    funext C;cases C;rfl
  | cons a w ih=>
    let e:=choiceNextEquiv (E:=E) (a:=a) (w:=w) (b:=b)
    let f:=fun x:{g:E//allowed b g}×Choice E J w (nextFlag a w)=>gapWeight D b x.1.val*x.2.weight D
    have hRows:∀g:{g:E//allowed b g},HasSum (fun C:Choice E J w (nextFlag a w)=>f (g,C)) (gapWeight D b g.val):=by
      intro g
      have H:=(ih (nextFlag a w)).mul_left (gapWeight D b g.val)
      simpa [f] using H
    have hSum:Summable f:=by
      apply (summable_prod_of_nonneg (fun x=>mul_nonneg (gapWeight_nonneg D _ _) (choiceWeight_nonneg D _))).mpr
      refine ⟨fun g=>(hRows g).summable,?_⟩
      have he:∀g:{g:E//allowed b g},(∑'C,f (g,C))=gapWeight D b g.val:=fun g=>(hRows g).tsum_eq
      convert (gapWeight_allowed_hasSum D b).summable using 1
      funext g
      exact he g
    have hTotal:(∑'x,f x)=1:=by
      rw [hSum.tsum_prod]
      have he:∀g:{g:E//allowed b g},(∑'C,f (g,C))=gapWeight D b g.val:=fun g=>(hRows g).tsum_eq
      simp_rw [he]
      exact (gapWeight_allowed_hasSum D b).tsum_eq
    have H:HasSum f 1:=hTotal ▸ hSum.hasSum
    apply e.hasSum_iff.mpr at H
    convert H using 1
    funext C
    cases C
    rfl

/-- Normalized actual coefficient law on each skeleton, exactly the
independent product of single-gap laws. -/
theorem conditional_gap_mass (D:ProjectionData E ) (w:List (J×Bool) ) (b:Bool):
    HasSum (fun C:Choice E J w b=>‖groupVNCoeffCLM C.groupWord (gapFactor D w b)‖^2/
      choiceMass D w b) 1:=by
  have he:∀C:Choice E J w b,‖groupVNCoeffCLM C.groupWord (gapFactor D w b)‖^2 /
      choiceMass D w b=C.weight D:=by
    intro C
    rw [gapFactor_sq_mass,mul_comm,mul_div_cancel_right₀ _ (choiceMass_pos D w b).ne']
  simp_rw [he]
  exact choiceWeight_hasSum D w b

end ArbitraryGap
end R587
