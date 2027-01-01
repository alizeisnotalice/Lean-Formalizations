module
public import R587.PublicPaperVocabulary
public import R587.ActualFreeLetterFactors
public import R587.ActualSubgroupVNTrace
public import R587.ActualCodingGapProduct
public import R587.ActualCircleFactorOperator
public import R587.ActualCornerTrace
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open scoped CStarAlgebra ComplexOrder
open FreeGroup
variable {n k:ℕ}
-- R587.PaperGenerator.PaperGroup is defined in the literal public mathematical vocabulary.
-- R587.PaperGenerator.PaperVN is defined in the literal public mathematical vocabulary.

def paperFineIndex :PaperGenerator n k→ℕ
  | base0=>0
  | base1=>0
  | u i=>i.val+1
  | row _=>n+1
  | col _=>n+2

def paperLabelIndex :PaperGenerator n k→ℕ
  | base0=>0
  | base1=>0
  | u _=>0
  | row _=>1
  | col _=>2

def paperFineAlgebra (n k:ℕ)(i:ℕ):StarSubalgebra ℂ (PaperVN n k):=
  groupSupportedAlgebra (freeLetterFactor paperFineIndex i)

def paperLabelAlgebra (n k:ℕ)(i:ℕ):StarSubalgebra ℂ (PaperVN n k):=
  groupSupportedAlgebra (freeLetterFactor paperLabelIndex i)

theorem paperFineAlgebra_free:
    FreeFamily (groupVNComplexTrace (Γ:=PaperGroup n k)) (paperFineAlgebra n k):=
  groupSupportedAlgebra_free _ (freeLetterFactors_independent _)

theorem paperLabelAlgebra_free:
    FreeFamily (groupVNComplexTrace (Γ:=PaperGroup n k)) (paperLabelAlgebra n k):=
  groupSupportedAlgebra_free _ (freeLetterFactors_independent _)

-- R587.PaperGenerator.paperBaseMap is defined in the literal public mathematical vocabulary.

theorem paperBaseMap_injective:Function.Injective (paperBaseMap n k):=
  FreeGroup.map_injective baseLabel_injective

theorem paperBaseMap_word (g:FreeRankTwo):(paperBaseMap n k g).toWord=baseWord g:=
  freeMap_toWord baseLabel baseLabel_injective g

theorem paperBaseMap_mem_fine (g:FreeRankTwo):
    paperBaseMap n k g∈freeLetterFactor paperFineIndex 0:=by
  apply freeLetterFactor_of_word
  rw [paperBaseMap_word]
  intro a ha
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
  unfold baseLabel
  split <;> rfl

theorem paperBaseMap_mem_label (g:FreeRankTwo):
    paperBaseMap n k g∈freeLetterFactor paperLabelIndex 0:=by
  apply freeLetterFactor_of_word
  rw [paperBaseMap_word]
  intro a ha
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
  unfold baseLabel
  split <;> rfl

def paperBaseEmbed (n k:ℕ):GroupVNType FreeRankTwo→⋆ₐ[ℂ]PaperVN n k:=
  actualSubgroupVNStarHom (paperBaseMap n k) paperBaseMap_injective

theorem paperBaseEmbed_mem_fine (X:GroupVNType FreeRankTwo):
    paperBaseEmbed n k X∈paperFineAlgebra n k 0:=by
  change groupColumnSupported (paperBaseEmbed n k X) (↑(freeLetterFactor (paperFineIndex (n:=n) (k:=k)) 0):Set (PaperGroup n k))
  intro g hg
  have h:g∉(paperBaseMap n k).range:=fun ht=>by obtain ⟨x,rfl⟩:=ht;exact hg (paperBaseMap_mem_fine x)
  exact actualSubgroupVN_coeff_off (paperBaseMap n k) paperBaseMap_injective X h

theorem paperBaseEmbed_mem_label (X:GroupVNType FreeRankTwo):
    paperBaseEmbed n k X∈paperLabelAlgebra n k 0:=by
  change groupColumnSupported (paperBaseEmbed n k X) (↑(freeLetterFactor (paperLabelIndex (n:=n) (k:=k)) 0):Set (PaperGroup n k))
  intro g hg
  have h:g∉(paperBaseMap n k).range:=fun ht=>by obtain ⟨x,rfl⟩:=ht;exact hg (paperBaseMap_mem_label x)
  exact actualSubgroupVN_coeff_off (paperBaseMap n k) paperBaseMap_injective X h

def paperProjection (n:ℕ)(D:SmallRadialProjection k):TracialProjection (PaperVN n k) where
  val:=paperBaseEmbed n k ⟨D.Q,D.mem⟩
  selfadjoint:=by
    change star (paperBaseEmbed n k ⟨D.Q,D.mem⟩)=_
    rw [←map_star]
    congr 1
    exact Subtype.ext D.selfadjoint
  idem:=by
    let X:GroupVNType FreeRankTwo:=⟨D.Q,D.mem⟩
    change paperBaseEmbed n k X*paperBaseEmbed n k X=paperBaseEmbed n k X
    have h: X*X=X:=Subtype.ext D.idem
    exact (_root_.map_mul (paperBaseEmbed n k) X X).symm.trans (congrArg (paperBaseEmbed n k) h)

theorem paperProjection_trace (n:ℕ)(D:SmallRadialProjection k):
    groupVNComplexTrace.complexTrace (paperProjection n D).val=(1/(k:ℝ):ℝ):=by
  rw [show (paperProjection n D).val=actualSubgroupVN (paperBaseMap n k) paperBaseMap_injective ⟨D.Q,D.mem⟩ from rfl,
    actualSubgroupVN_trace]
  exact D.trace

theorem paperProjection_realTrace (n:ℕ)(D:SmallRadialProjection k):
    groupVNComplexTrace.realTrace (paperProjection n D).val=(k:ℝ)⁻¹:=by
  rw [←groupVNComplexTrace.re_eq,paperProjection_trace]
  simp [one_div]

-- R587.PaperGenerator.paperUnitary is defined in the literal public mathematical vocabulary.

theorem paperUnitary_fine (a:PaperGenerator n k):
    (paperUnitary a:PaperVN n k)∈paperFineAlgebra n k (paperFineIndex a):=
  groupLeftUnitary_mem_supported (freeLetterFactor_of _ _)

theorem paperUnitary_label (a:PaperGenerator n k):
    (paperUnitary a:PaperVN n k)∈paperLabelAlgebra n k (paperLabelIndex a):=
  groupLeftUnitary_mem_supported (freeLetterFactor_of _ _)

theorem paperUnitary_haar (a:PaperGenerator n k):
    TracialHaarUnitary groupVNComplexTrace (paperUnitary a):=by
  apply groupLeftUnitary_haar
  intro z hz he
  let f:PaperGroup n k→*Multiplicative ℤ:=FreeGroup.lift (fun _=>Multiplicative.ofAdd 1)
  have H:=congrArg f he
  rw [f.map_zpow,f.map_one] at H
  have hF:f (FreeGroup.of a)=Multiplicative.ofAdd 1:=by simp [f]
  rw [hF] at H
  change z*(1:ℤ)=0 at H
  exact hz (by simpa using H)

theorem paperUnitary_centered (a:PaperGenerator n k):
    groupVNComplexTrace.complexTrace (paperUnitary a:PaperVN n k)=0:=by
  simpa using paperUnitary_haar a 1 (by norm_num)

end PaperGenerator
end R587
