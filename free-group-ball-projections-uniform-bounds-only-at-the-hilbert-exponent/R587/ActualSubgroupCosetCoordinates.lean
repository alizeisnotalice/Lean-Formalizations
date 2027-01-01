module
public import R587.ActualGroupComplexTrace
@[expose] public section
noncomputable section
namespace R587
open Set
variable {Γ Δ:Type*}[Group Γ][Group Δ]

/-- Right cosets of the actual inclusion; each fiber is exactly a copy
of the original group, not a finite quotient or an approximation. -/
def subgroupRightSetoid (i:Γ→*Δ):Setoid Δ where
  r x y:=x*y⁻¹∈i.range
  iseqv:=⟨fun x=>by change x*x⁻¹∈i.range;rw [mul_inv_cancel];exact i.range.one_mem,
    fun h=>by have H:=i.range.inv_mem h;simpa [mul_inv_rev] using H,
    fun {x y z} hx hy=>by
      have H:=i.range.mul_mem hx hy
      convert H using 1
      group⟩

abbrev SubgroupRightCoset (i:Γ→*Δ):=Quotient (subgroupRightSetoid i)

def subgroupCoset (i:Γ→*Δ)(x:Δ):SubgroupRightCoset i:=Quotient.mk _ x

def subgroupRep (i:Γ→*Δ)(c:SubgroupRightCoset i):Δ:=Quotient.out c

theorem subgroupRep_coset (i:Γ→*Δ)(c:SubgroupRightCoset i):subgroupCoset i (subgroupRep i c)=c:=
  Quotient.out_eq c

theorem subgroupCoset_mul (i:Γ→*Δ)(g:Γ)(x:Δ):subgroupCoset i (i g*x)=subgroupCoset i x:=by
  apply Quotient.sound
  change (i g*x)*x⁻¹∈i.range
  rw [mul_assoc,mul_inv_cancel,mul_one]
  exact ⟨g,rfl⟩

theorem subgroupCoordinate_exists (i:Γ→*Δ)(x:Δ):
    ∃g:Γ,i g=x*(subgroupRep i (subgroupCoset i x))⁻¹:=by
  have h:subgroupCoset i x=subgroupCoset i (subgroupRep i (subgroupCoset i x)):=(subgroupRep_coset i _).symm
  exact Quotient.exact h

def subgroupCoordinate (i:Γ→*Δ)(x:Δ):Γ:=(subgroupCoordinate_exists i x).choose

theorem subgroupCoordinate_eq (i:Γ→*Δ)(x:Δ):
    i (subgroupCoordinate i x)=x*(subgroupRep i (subgroupCoset i x))⁻¹:=(subgroupCoordinate_exists i x).choose_spec

def subgroupCosetEquiv (i:Γ→*Δ)(hi:Function.Injective i):Δ≃SubgroupRightCoset i×Γ where
  toFun x:=(subgroupCoset i x,subgroupCoordinate i x)
  invFun x:=i x.2*subgroupRep i x.1
  left_inv x:=by
    change i (subgroupCoordinate i x)*subgroupRep i (subgroupCoset i x)=x
    rw [subgroupCoordinate_eq]
    group
  right_inv x:=by
    apply Prod.ext
    · exact (subgroupCoset_mul i x.2 _).trans (subgroupRep_coset i x.1)
    · change subgroupCoordinate i (i x.2*subgroupRep i x.1)=x.2
      apply hi
      rw [subgroupCoordinate_eq,subgroupCoset_mul,subgroupRep_coset]
      group

theorem subgroupCosetEquiv_mul (i:Γ→*Δ)(hi:Function.Injective i)(g:Γ)(x:Δ):
    subgroupCosetEquiv i hi (i g*x)=(subgroupCoset i x,g*subgroupCoordinate i x):=by
  apply Prod.ext
  · exact subgroupCoset_mul i g x
  · apply hi
    change i (subgroupCoordinate i (i g*x))=i (g*subgroupCoordinate i x)
    rw [subgroupCoordinate_eq,subgroupCoset_mul,map_mul,subgroupCoordinate_eq,mul_assoc]

end R587
