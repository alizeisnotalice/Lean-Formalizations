module
public import R587.ActualCircleTupleMass
public import R587.ActualCircleWordDecoding
public import R587.ActualTracialSpectralInvariance
@[expose] public section
noncomputable section
namespace R587
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 300000
open scoped CStarAlgebra ComplexOrder

abbrev PaperGroup:=FreeGroup TargetLetter
abbrev PaperVN:=GroupVNType PaperGroup

def paperConjugateUnitary (a:ℕ):unitary PaperVN:=groupLeftUnitary (circleConjugate a)
def paperTimeAlpha (M:ℕ)(hM:0<M)(i:ℕ):ℝ:=paperTimeCenter M circlePaperH (circlePaperClass M hM i)

theorem freePrefixProduct_cons {A:Type*}[CStarAlgebra A](V:ℕ→A)(n:ℕ):
    freePrefixProduct V (n+1)=V 0*freePrefixProduct (fun i=>V (i+1)) n:=by
  induction n with
  | zero=>simp [freePrefixProduct]
  | succ n ih=>rw [freePrefixProduct,ih,freePrefixProduct,mul_assoc]

theorem circleTupleProduct_angle (M:ℕ)(hM:0<M)(t:ℝ):
    ∀n a:ℕ,circleTupleProduct paperConjugateUnitary (circlePaperDelta M) (paperTimeAlpha M hM) a n (Circle.exp t)=
      freePrefixProduct (fun i=>circlePaperFactor M hM t (a+i)) n:=by
  intro n
  induction n with
  | zero=>intro a;rfl
  | succ n ih=>
    intro a
    change circleFactorTime (paperConjugateUnitary a) (circlePaperDelta M) (paperTimeAlpha M hM a) (Circle.exp t)*
      circleTupleProduct paperConjugateUnitary (circlePaperDelta M) (paperTimeAlpha M hM) (a+1) n (Circle.exp t)=_
    rw [circleFactorTime_angle _ _ _ _ (circlePaperDelta_pos M hM)
      ((circlePaperDelta_small M hM).trans (by norm_num)),ih,freePrefixProduct_cons]
    have he:(fun i=>circlePaperFactor M hM t (a+1+i))=(fun i=>circlePaperFactor M hM t (a+(i+1))):=by
      funext i;congr 1;omega
    rw [he,Nat.add_zero]
    rfl

def circlePaperZ (M:ℕ)(hM:0<M):C(Circle,PaperVN):=
  ⟨fun z=>circleMode (M^3:ℕ) z•
    (circleTupleProduct paperConjugateUnitary (circlePaperDelta M) (paperTimeAlpha M hM) 0 (M^3) z*
      (groupLeftUnitary ((FreeGroup.of targetY)^(M^3)):PaperVN)),
    (circleMode ((M^3:ℕ):ℤ)).continuous.smul ((circleTupleProduct _ _ _ _ _).continuous.mul continuous_const)⟩

theorem circlePaperZ_angle (M:ℕ)(hM:0<M)(t:ℝ):
    circlePaperZ M hM (Circle.exp t)=toeplitzPhase t^(M^3)•
      (circlePaperProduct M hM t*(groupLeftUnitary ((FreeGroup.of targetY)^(M^3)):PaperVN)):=by
  change circleMode ((M^3:ℕ):ℤ) (Circle.exp t)• (circleTupleProduct paperConjugateUnitary (circlePaperDelta M) (paperTimeAlpha M hM) 0 (M^3) (Circle.exp t)*(groupLeftUnitary ((FreeGroup.of targetY)^(M^3)):PaperVN))=_
  rw [circleMode_exp_nat,circleTupleProduct_angle]
  simp [circlePaperProduct]

theorem circleTupleUnitary_conjugate (n a:ℕ)(x:CircleTuple n):
    circleTupleUnitary paperConjugateUnitary a n x=groupLeftUnitary (conjugatePowers a (circleTupleWords n x)):=by
  induction n generalizing a with
  | zero=>change (1:unitary PaperVN)=groupLeftUnitary (1:PaperGroup);exact (map_one groupLeftUnitaryHom).symm
  | succ n ih=>
    change paperConjugateUnitary a^circleSignedExponent x.1*circleTupleUnitary paperConjugateUnitary (a+1) n x.2=
      groupLeftUnitary ((FreeGroup.of targetY)^a*(FreeGroup.of targetX)^circleSignedExponent x.1*
        ((FreeGroup.of targetY)^a)⁻¹*conjugatePowers (a+1) (circleTupleWords n x.2))
    rw [ih]
    change (groupLeftUnitaryHom (Γ:=PaperGroup) (circleConjugate a))^circleSignedExponent x.1*
      groupLeftUnitaryHom (conjugatePowers (a+1) (circleTupleWords n x.2))=_
    rw [←map_zpow,←map_mul,circleConjugate_zpow]
    rfl

def circleTupleGroupWord (n:ℕ)(x:CircleTuple n):PaperGroup:=FreeGroup.mk (circleWord (circleTupleWords n x))

theorem circleTupleGroupWord_injective (n:ℕ):Function.Injective (circleTupleGroupWord n):=
  circleGroupWord_injective.comp (circleTupleWords_injective n)

theorem circleTupleGroupWord_norm (n:ℕ)(x:CircleTuple n):
    FreeGroup.norm (circleTupleGroupWord n x)=n+circleTupleDegree n x:=by
  unfold circleTupleGroupWord
  rw [norm_mk_clean _ (circleWord_clean _),circleWord_length,circleTupleWords_length,circleTupleDegree_length]

theorem circleTupleUnitary_final (n:ℕ)(x:CircleTuple n):
    circleTupleUnitary paperConjugateUnitary 0 n x*
      groupLeftUnitary ((FreeGroup.of targetY)^n)=groupLeftUnitary (circleTupleGroupWord n x):=by
  rw [circleTupleUnitary_conjugate]
  change groupLeftUnitaryHom (conjugatePowers 0 (circleTupleWords n x))*
    groupLeftUnitaryHom ((FreeGroup.of targetY)^n)=_
  rw [←map_mul]
  have he:=conjugatePowers_zero_word (circleTupleWords n x)
  rw [circleTupleWords_length] at he
  rw [he]
  rfl

def circlePaperZTerm (M:ℕ)(hM:0<M)(x:CircleTuple (M^3)):C(Circle,PaperVN):=
  ⟨fun z=>circleMode ((M^3:ℕ):ℤ) z•
    (circleTupleTerm paperConjugateUnitary (circlePaperDelta M) (paperTimeAlpha M hM) 0 (M^3) x z*
      (groupLeftUnitary ((FreeGroup.of targetY)^(M^3)):PaperVN)),
    (circleMode ((M^3:ℕ):ℤ)).continuous.smul ((circleTupleTerm _ _ _ _ _ x).continuous.mul continuous_const)⟩

theorem circlePaperZTerm_formula (M:ℕ)(hM:0<M)(x:CircleTuple (M^3))(z:Circle):
    circlePaperZTerm M hM x z=
      (circleTupleCoefficient (circlePaperDelta M) (paperTimeAlpha M hM) 0 (M^3) x*
        circleMode (((M^3+circleTupleDegree (M^3) x:ℕ):ℤ)) z)•(groupLeftUnitary (circleTupleGroupWord (M^3) x):PaperVN):=by
  change circleMode ((M^3:ℕ):ℤ) z•
      (circleTupleTerm _ _ _ _ _ x z*(groupLeftUnitary ((FreeGroup.of targetY)^(M^3)):PaperVN))=_
  rw [circleTupleTerm_formula,smul_mul_assoc,smul_smul,←show
    ((circleTupleUnitary paperConjugateUnitary 0 (M^3) x:PaperVN)*(groupLeftUnitary ((FreeGroup.of targetY)^(M^3)):PaperVN))=
      (groupLeftUnitary (circleTupleGroupWord (M^3) x):PaperVN) from congrArg Subtype.val (circleTupleUnitary_final (M^3) x)]
  simp only [Nat.cast_add,circleMode_add,ContinuousMap.mul_apply]
  congr 1;ring

theorem circlePaperZTerm_hasSum (M:ℕ)(hM:0<M):
    HasSum (circlePaperZTerm M hM) (circlePaperZ M hM):=by
  let U:C(Circle,PaperVN):=ContinuousMap.const Circle ((groupLeftUnitary ((FreeGroup.of targetY)^(M^3)):PaperVN))
  let L:C(Circle,ℂ):=circleMode ((M^3:ℕ):ℤ)
  have H:=circleTupleTerm_hasSum paperConjugateUnitary (circlePaperDelta M) (paperTimeAlpha M hM)
    (circlePaperDelta_pos M hM) ((circlePaperDelta_small M hM).trans (by norm_num)) (M^3) 0
  have HR:=H.mul_right U
  let S : C(Circle,PaperVN)→ₗ[ℂ]C(Circle,PaperVN):={
    toFun:=fun f=>⟨fun z=>L z•f z,L.continuous.smul f.continuous⟩
    map_add':=by intro f g;apply ContinuousMap.ext;intro z;change L z•(f z+g z)=L z•f z+L z•g z;exact smul_add _ _ _
    map_smul':=by intro c f;apply ContinuousMap.ext;intro z;change L z•(c•f z)=c•(L z•f z);exact smul_comm _ _ _ }
  let C:=S.mkContinuous 1 (fun f=>by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
    intro z
    change ‖L z•f z‖≤‖f‖
    rw [norm_smul]
    have h:=ContinuousMap.norm_coe_le_norm L z
    rw [circleMode_norm] at h
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (by simpa using f.norm_coe_le_norm z))
  have H':=HR.mapL C
  convert H' using 1 <;> ext z <;> rfl

end R587
