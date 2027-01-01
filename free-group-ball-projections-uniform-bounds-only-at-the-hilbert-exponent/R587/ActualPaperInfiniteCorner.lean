module
public import R587.PublicPaperVocabulary
public import R587.ActualPaperGroupFactors
public import R587.ActualCornerFiniteTransfer
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open scoped CStarAlgebra ComplexOrder
open FreeGroup
variable {n k:ℕ}

/-- Auxiliary countably many free Haar labels to invoke the general free
corner law without adding any artificial projection or freeness premise to
the finite original group. The finite source is embedded injectively. -/
inductive BigPaperLetter (k:ℕ)
  | base0 | base1 | u (i:ℕ) | row (i:Fin k) | col (j:Fin k)
deriving DecidableEq

def bigLetterMap :PaperGenerator n k→BigPaperLetter k
  | base0=>.base0
  | base1=>.base1
  | u i=>.u i.val
  | row i=>.row i
  | col j=>.col j

theorem bigLetterMap_injective :Function.Injective (bigLetterMap (n:=n) (k:=k)):=by
  intro a b h
  cases a <;> cases b <;> simp [bigLetterMap] at h ⊢
  all_goals first | assumption | exact Fin.ext h

def paperBigGroupMap (n k:ℕ):PaperGroup n k→*FreeGroup (BigPaperLetter k):=FreeGroup.map bigLetterMap

theorem paperBigGroupMap_injective:Function.Injective (paperBigGroupMap n k):=
  FreeGroup.map_injective bigLetterMap_injective

def paperBigEmbed (n k:ℕ):PaperVN n k→⋆ₐ[ℂ]GroupVNType (FreeGroup (BigPaperLetter k)):=
  actualSubgroupVNStarHom (paperBigGroupMap n k) paperBigGroupMap_injective

theorem paperBigEmbed_trace (X:PaperVN n k):
    groupVNComplexTrace.complexTrace (paperBigEmbed n k X)=groupVNComplexTrace.complexTrace X:=
  actualSubgroupVN_trace _ _ _

theorem paperBigEmbed_unitary (a:PaperGenerator n k):
    paperBigEmbed n k (paperUnitary a:PaperVN n k)=
      (groupLeftUnitary (FreeGroup.of (bigLetterMap a)):GroupVNType (FreeGroup (BigPaperLetter k))):=by
  apply Subtype.ext
  change subgroupInduced (paperBigGroupMap n k) paperBigGroupMap_injective (leftRegular (FreeGroup.of a))=
    leftRegular (FreeGroup.of (bigLetterMap a))
  rw [subgroupInduced_leftRegular]
  congr 1

-- R587.PaperGenerator.paperFiniteU is defined in the literal public mathematical vocabulary.

def paperBigU (k:ℕ)(i:ℕ):unitary (GroupVNType (FreeGroup (BigPaperLetter k))):=
  groupLeftUnitary (FreeGroup.of (.u i))

theorem paperBigEmbed_U {i:ℕ}(hi:i<n):
    paperBigEmbed n k (paperFiniteU n k i:PaperVN n k)=paperBigU k i:=by
  rw [paperFiniteU,dif_pos hi,paperBigEmbed_unitary]
  rfl

def bigFineIndex :BigPaperLetter k→ℕ
  | .u i=>i+1
  | _=>0

def bigFineAlgebra (k:ℕ)(i:ℕ):StarSubalgebra ℂ (GroupVNType (FreeGroup (BigPaperLetter k))):=
  groupSupportedAlgebra (freeLetterFactor bigFineIndex i)

theorem bigFineAlgebra_free:
    FreeFamily (groupVNComplexTrace (Γ:=FreeGroup (BigPaperLetter k))) (bigFineAlgebra k):=
  groupSupportedAlgebra_free _ (freeLetterFactors_independent _)

theorem paperBigU_mem (i:ℕ):(paperBigU k i:GroupVNType (FreeGroup (BigPaperLetter k)))∈bigFineAlgebra k (i+1):=
  groupLeftUnitary_mem_supported (freeLetterFactor_of (bigFineIndex (k:=k)) (.u i))

theorem paperBigU_haar (i:ℕ):TracialHaarUnitary groupVNComplexTrace (paperBigU k i):=by
  apply groupLeftUnitary_haar
  intro z hz he
  let f:FreeGroup (BigPaperLetter k)→*Multiplicative ℤ:=FreeGroup.lift (fun _=>Multiplicative.ofAdd 1)
  have H:=congrArg f he
  rw [f.map_zpow,f.map_one] at H
  have hF:f (FreeGroup.of (.u i))=Multiplicative.ofAdd 1:=by simp [f]
  rw [hF] at H
  change z*(1:ℤ)=0 at H
  exact hz (by simpa using H)

theorem paperBigProjection_mem (D:SmallRadialProjection k):
    (cornerProjectionMap (paperBigEmbed n k) (paperProjection n D)).val∈bigFineAlgebra k 0:=by
  change groupColumnSupported (paperBigEmbed n k (paperProjection n D).val)
    (↑(freeLetterFactor (bigFineIndex (k:=k)) 0):Set (FreeGroup (BigPaperLetter k)))
  intro g hg
  by_cases h:g∈(paperBigGroupMap n k).range
  · obtain ⟨x,rfl⟩:=h
    rw [←groupVNCoeffCLM_apply]
    change groupVNCoeffCLM _ (actualSubgroupVN (paperBigGroupMap n k) paperBigGroupMap_injective _)=0
    rw [actualSubgroupVN_coeff]
    by_cases hx:x∈(paperBaseMap n k).range
    · obtain ⟨y,rfl⟩:=hx
      exfalso
      apply hg
      apply freeLetterFactor_of_word
      rw [show (paperBigGroupMap n k (paperBaseMap n k y)).toWord=
        (paperBaseMap n k y).toWord.map (fun a=>(bigLetterMap a.1,a.2)) from freeMap_toWord _ bigLetterMap_injective _,
        paperBaseMap_word]
      intro a ha
      simp only [baseWord,List.map_map,Function.comp_def] at ha
      obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
      unfold baseLabel
      split <;> rfl
    · change groupVNCoeffCLM _ (actualSubgroupVN (paperBaseMap n k) paperBaseMap_injective ⟨D.Q,D.mem⟩)=0
      exact actualSubgroupVN_coeff_off _ _ _ hx
  · exact actualSubgroupVN_coeff_off (paperBigGroupMap n k) paperBigGroupMap_injective (paperProjection n D).val h

end PaperGenerator
end R587
