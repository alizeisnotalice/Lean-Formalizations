module
public import R587.ActualArbitraryCornerPublicBridge
public import R587.ActualCornerFiniteTransfer
@[expose] public section
noncomputable section
namespace R587
namespace ArbitraryGap
open Monoid.CoprodI Set
open scoped CStarAlgebra ComplexOrder
universe u
variable {E:Type u}[Group E][DecidableEq E]
variable {n:ℕ}

/-- Append countably many free Haar factors without changing the given
finite original free product. The projection still comes from E. -/
abbrev BigFactors (E:Type u):ℕ→Type u
  | 0=>E
  | _+1=>FreeGroup (ULift.{u} Unit)
instance bigFactorsGroup (i:ℕ):Group (BigFactors E i):=by cases i <;> dsimp [BigFactors] <;> infer_instance
instance bigFactorsDecEq (i:ℕ):DecidableEq (BigFactors E i):=by cases i <;> dsimp [BigFactors] <;> infer_instance
abbrev BigG (E:Type u)[Group E]:=Monoid.CoprodI (BigFactors E)

def bigBase : E→*BigG E:=Monoid.CoprodI.of (M:=BigFactors E) (i:=0)
def bigGen (E:Type u)[Group E](i:ℕ):BigG E:=
  Monoid.CoprodI.of (M:=BigFactors E) (i:=i+1) (FreeGroup.of (⟨()⟩:ULift.{u} Unit))

def bigMapParts (E:Type u)[Group E](n:ℕ):(b:Bool)→factors E (ExactJ E n) b→*BigG E
  | false=>bigBase
  | true=>FreeGroup.lift (fun j=>bigGen E j.down.val)

def bigMap (E:Type u)[Group E](n:ℕ):G E (ExactJ E n)→*BigG E:=
  Monoid.CoprodI.lift (bigMapParts E n)

theorem bigMap_base (g:E):bigMap E n (base g)=bigBase g:=Monoid.CoprodI.lift_of _ _

theorem bigMap_letter (j:ExactJ E n):bigMap E n (letters (FreeGroup.of j))=bigGen E j.down.val:=by
  rw [bigMap,letters,Monoid.CoprodI.lift_of]
  exact FreeGroup.lift_apply_of

def bigRetractParts (E:Type u)[Group E](n:ℕ):(i:ℕ)→BigFactors E i→*G E (ExactJ E n)
  | 0=>base
  | i+1=>FreeGroup.lift (fun _=>if hi:i<n then letters (FreeGroup.of (⟨⟨i,hi⟩⟩:ExactJ E n)) else 1)

def bigRetract (E:Type u)[Group E](n:ℕ):BigG E→*G E (ExactJ E n):=
  Monoid.CoprodI.lift (bigRetractParts E n)

theorem bigRetract_base (g:E):bigRetract E n (bigBase g)=base g:=Monoid.CoprodI.lift_of _ _

theorem bigRetract_gen (j:ExactJ E n):bigRetract E n (bigGen E j.down.val)=letters (FreeGroup.of j):=by
  rw [bigRetract,bigGen,Monoid.CoprodI.lift_of]
  change FreeGroup.lift (fun _ : ULift Unit=>if h:j.down.val<n then
    letters (FreeGroup.of (⟨⟨j.down.val,h⟩⟩:ExactJ E n)) else 1) (FreeGroup.of ⟨()⟩)=_
  rw [FreeGroup.lift_apply_of,dif_pos j.down.isLt]

theorem bigMap_injective (E:Type u)[Group E][DecidableEq E](n:ℕ):Function.Injective (bigMap E n):=by
  have h:(bigRetract E n).comp (bigMap E n)=MonoidHom.id _:=by
    apply Monoid.CoprodI.ext_hom
    intro i
    cases i
    · ext g
      change bigRetract E n (bigMap E n (base g))=base g
      rw [bigMap_base,bigRetract_base]
    · apply FreeGroup.ext_hom
      intro j
      change bigRetract E n (bigMap E n (letters (FreeGroup.of j)))=letters (FreeGroup.of j)
      rw [bigMap_letter,bigRetract_gen]
  apply Function.LeftInverse.injective (g:=bigRetract E n)
  intro x
  exact congrArg (fun f:G E (ExactJ E n)→*G E (ExactJ E n)=>f x) h

def bigEmbed (E:Type u)[Group E][DecidableEq E](n:ℕ):
    GroupVNType (G E (ExactJ E n))→⋆ₐ[ℂ]GroupVNType (BigG E):=
  actualSubgroupVNStarHom (bigMap E n) (bigMap_injective E n)

def bigFineAlgebra (E:Type u)[Group E][DecidableEq E](i:ℕ):StarSubalgebra ℂ (GroupVNType (BigG E)):=
  groupSupportedAlgebra (coprodFactor (BigFactors E) i)

theorem bigFineAlgebra_free :
    FreeFamily (groupVNComplexTrace (Γ:=BigG E)) (bigFineAlgebra E):=
  coprod_groupVN_free (BigFactors E)

def bigU (E:Type u)[Group E][DecidableEq E](i:ℕ):unitary (GroupVNType (BigG E)):=
  groupLeftUnitary (bigGen E i)

theorem bigU_mem (i:ℕ):(bigU E i:GroupVNType (BigG E))∈bigFineAlgebra E (i+1):=by
  apply groupLeftUnitary_mem_supported
  exact ⟨_,Subgroup.mem_top _,rfl⟩

theorem bigU_haar (i:ℕ):TracialHaarUnitary groupVNComplexTrace (bigU E i):=by
  apply groupLeftUnitary_haar
  intro z hz he
  have ht:(FreeGroup.of (⟨()⟩:ULift.{u} Unit))^z=1:=by
    apply Monoid.CoprodI.of_injective (M:=BigFactors E) (i+1)
    rw [map_zpow,map_one]
    exact he
  let f:FreeGroup (ULift.{u} Unit)→*Multiplicative ℤ:=FreeGroup.lift (fun _=>Multiplicative.ofAdd 1)
  have H:=congrArg f ht
  rw [map_zpow,map_one,show f (FreeGroup.of ⟨()⟩)=Multiplicative.ofAdd 1 by simp [f]] at H
  change z*(1:ℤ)=0 at H
  exact hz (by simpa using H)

theorem bigEmbed_unitary {i:ℕ}(hi:i<n):
    bigEmbed E n (finiteU (E:=E) (exactLabels E n) i:GroupVNType (G E (ExactJ E n)))=bigU E i:=by
  apply Subtype.ext
  rw [finiteU,dif_pos hi]
  change subgroupInduced (bigMap E n) (bigMap_injective E n) (leftRegular (letters (FreeGroup.of (exactLabels E n ⟨i,hi⟩))))=
    leftRegular (bigGen E i)
  rw [subgroupInduced_leftRegular,bigMap_letter]
  rfl

theorem bigProjection_mem (D:ProjectionData E):
    (cornerProjectionMap (bigEmbed E n) (projected (J:=ExactJ E n) D)).val∈bigFineAlgebra E 0:=by
  change groupColumnSupported (bigEmbed E n (projected D).val) (↑(coprodFactor (BigFactors E) 0):Set (BigG E))
  intro g hg
  change groupVNCoeffCLM g (actualSubgroupVN (bigMap E n) (bigMap_injective E n) (projected D).val)=0
  by_cases h:g∈(bigMap E n).range
  · obtain ⟨x,rfl⟩:=h
    rw [actualSubgroupVN_coeff]
    by_cases hx:x∈(base (E:=E) (J:=ExactJ E n)).range
    · obtain ⟨y,rfl⟩:=hx
      exfalso
      apply hg
      rw [bigMap_base]
      exact ⟨y,Subgroup.mem_top _,rfl⟩
    · exact actualSubgroupVN_coeff_off base base_injective _ hx
  · exact actualSubgroupVN_coeff_off _ _ _ h

end ArbitraryGap
end R587
