module
public import R587.ActualCornerSpectralSupport
public import R587.ActualCornerFreeFamily
public import R587.ActualTracialNormContinuous
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
variable {A B:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
  [CStarAlgebra B][PartialOrder B][StarOrderedRing B]

def cornerProjectionMap (e:A→⋆ₐ[ℂ]B)(Q:TracialProjection A):TracialProjection B where
  val:=e Q.val
  selfadjoint:=by rw [IsSelfAdjoint,←map_star,show star Q.val=Q.val from Q.selfadjoint]
  idem:=by rw [←map_mul,Q.idem]

def cornerEmbed (e:A→⋆ₐ[ℂ]B)(Q:TracialProjection A):
    CornerType Q→⋆ₐ[ℂ]CornerType (cornerProjectionMap e Q) where
  toFun x:=⟨e (x:A),by
    change e Q.val*e (x:A)=e (x:A)∧e (x:A)*e Q.val=e (x:A)
    rw [←map_mul,←map_mul,x.property.1,x.property.2]
    exact ⟨rfl,rfl⟩⟩
  map_one':=by apply Subtype.ext;change e ((1:CornerType Q):A)=((1:CornerType (cornerProjectionMap e Q)):B);rw [actualCorner_one,actualCorner_one];rfl
  map_zero':=Subtype.ext (map_zero e)
  map_add' x y:=Subtype.ext (map_add e (x:A) (y:A))
  map_mul' x y:=Subtype.ext (map_mul e (x:A) (y:A))
  map_star' x:=Subtype.ext (map_star e (x:A))
  commutes' z:=by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    apply Subtype.ext
    change e (z•((1:CornerType Q):A))=z•((1:CornerType (cornerProjectionMap e Q)):B)
    rw [map_smul,actualCorner_one,actualCorner_one];rfl

theorem cornerEmbed_coe (e:A→⋆ₐ[ℂ]B)(Q:TracialProjection A)(x:CornerType Q):
    (cornerEmbed e Q x:B)=e (x:A):=rfl

theorem cornerEmbed_injective (e:A→⋆ₐ[ℂ]B)(he:Function.Injective e)(Q:TracialProjection A):
    Function.Injective (cornerEmbed e Q):=by
  intro x y h
  apply Subtype.ext
  exact he (congrArg Subtype.val h)

theorem cornerEmbed_trace (τ:ComplexTracialState A)(ρ:ComplexTracialState B)
    (e:A→⋆ₐ[ℂ]B)(he:∀x,ρ.complexTrace (e x)=τ.complexTrace x)
    (Q:TracialProjection A)(hQ:0<τ.realTrace Q.val)(hQ':0<ρ.realTrace (cornerProjectionMap e Q).val)
    (x:CornerType Q):
    (actualCornerTrace ρ (cornerProjectionMap e Q) hQ').complexTrace (cornerEmbed e Q x)=
      (actualCornerTrace τ Q hQ).complexTrace x:=by
  change actualCornerComplexTraceCLM ρ _ _=actualCornerComplexTraceCLM τ _ _
  rw [actualCornerComplexTraceCLM_apply,actualCornerComplexTraceCLM_apply,cornerEmbed_coe,he]
  have H:ρ.realTrace (cornerProjectionMap e Q).val=τ.realTrace Q.val:=by
    rw [←ρ.re_eq,←τ.re_eq]
    change (ρ.complexTrace (e Q.val)).re=_
    rw [he]
  rw [H]

theorem cornerEmbed_trace_real (τ:ComplexTracialState A)(ρ:ComplexTracialState B)
    (e:A→⋆ₐ[ℂ]B)(he:∀x,ρ.complexTrace (e x)=τ.complexTrace x)
    (Q:TracialProjection A)(hQ:0<τ.realTrace Q.val)(hQ':0<ρ.realTrace (cornerProjectionMap e Q).val)
    (x:CornerType Q):
    (actualCornerTrace ρ (cornerProjectionMap e Q) hQ').realTrace (cornerEmbed e Q x)=
      (actualCornerTrace τ Q hQ).realTrace x:=by
  rw [←(actualCornerTrace ρ _ hQ').re_eq,←(actualCornerTrace τ _ hQ).re_eq,cornerEmbed_trace τ ρ e he]

theorem cornerEmbed_cfc (e:A→⋆ₐ[ℂ]B)(Q:TracialProjection A)(x:CornerType Q)(hx:IsSelfAdjoint x)
    (f:ℝ→ℝ)(hf:Continuous f):
    cornerEmbed e Q (cfc f x)=cfc f (cornerEmbed e Q x):=by
  have H:Continuous (cornerEmbed e Q):=by fun_prop
  exact (cornerEmbed e Q).map_cfc f x hf.continuousOn H hx (by rw [IsSelfAdjoint,←map_star,show star x=x from hx])

theorem cornerEmbed_radial (e:A→⋆ₐ[ℂ]B)(Q:TracialProjection A)(U:ℕ→unitary A)(V:ℕ→unitary B)
    (t:ℝ)(i:ℕ)(hUV:e (U i:A)=(V i:B)):
    cornerEmbed e Q (actualCornerRadial Q U t i)=actualCornerRadial (cornerProjectionMap e Q) V t i:=by
  apply Subtype.ext
  rw [cornerEmbed_coe]
  unfold actualCornerRadial
  change e ((1/(2*cornerRoot t):ℝ)•(Q.val*(U i:A)*Q.val+Q.val*star (U i:A)*Q.val))=
    (1/(2*cornerRoot t):ℝ)•(e Q.val*(V i:B)*e Q.val+e Q.val*star (V i:B)*e Q.val)
  have hMap (c:ℝ)(a:A):e (c•a)=c•e a:=e.toLinearMap.map_smul_of_tower c a
  simp only [hMap,map_add,map_mul,map_star,hUV]

end R587
