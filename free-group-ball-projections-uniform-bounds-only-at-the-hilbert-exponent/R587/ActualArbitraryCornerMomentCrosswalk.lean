module
public import R587.OriginalScopeArbitraryVocabulary
public import R587.ActualCornerRawMomentTransport
@[expose] public section
noncomputable section
namespace R587
namespace ArbitraryGap
open Set
open scoped CStarAlgebra ComplexOrder
universe u v
variable {E:Type u}[Group E][DecidableEq E]
variable {E':Type v}[Group E'][DecidableEq E']
variable {n:ℕ}

-- Definition is in the shared original-scope vocabulary.

theorem bigEmbed_cornerLetterProd (D:ProjectionData E)
    (w:List CornerLetter)(hw:∀a∈w,cornerLabelValid n a):
    bigEmbed E n (cornerLetterProd (projected (J:=ExactJ E n) D).val
      (finiteU (exactLabels E n)) w)=
      cornerLetterProd (cornerProjectionMap (bigEmbed E n) (projected D)).val (bigU E) w:=by
  unfold cornerLetterProd
  rw [map_list_prod,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro a ha
  cases a
  · rfl
  · rename_i i b
    have hi:i<n:=hw _ ha
    cases b
    · exact bigEmbed_unitary hi
    · change bigEmbed E n (star ((finiteU (E:=E) (exactLabels E n) i):GroupVNType (G E (ExactJ E n))))=
        star ((bigU E i):GroupVNType (BigG E))
      rw [map_star,bigEmbed_unitary hi]

theorem arbitrary_corner_joint_moments (D:ProjectionData E)(D':ProjectionData E')
    (ht:D.t=D'.t)(w:List CornerLetter)(hw:∀a∈w,cornerLabelValid n a):
    groupVNComplexTrace.complexTrace (cornerLetterProd (projected (J:=ExactJ E n) D).val
      (finiteU (exactLabels E n)) w)=
      groupVNComplexTrace.complexTrace (cornerLetterProd (projected (J:=ExactJ E' n) D').val
      (finiteU (exactLabels E' n)) w):=by
  let Q:=cornerProjectionMap (bigEmbed E n) (projected D)
  let R:=cornerProjectionMap (bigEmbed E' n) (projected D')
  have hR:groupVNComplexTrace.complexTrace R.val=(D.t:ℂ):=by rw [ht];exact bigProjection_trace D'
  have H:=actual_raw_corner_joint_moment_transport groupVNComplexTrace groupVNComplexTrace
    (bigFineAlgebra E) (bigFineAlgebra E') bigFineAlgebra_free bigFineAlgebra_free
    Q.val R.val D.t (bigProjection_mem D) (bigProjection_mem D')
    (bigProjection_trace D) hR Q.idem R.idem (bigU E) (bigU E')
    bigU_mem bigU_mem bigU_haar bigU_haar w
  change groupVNComplexTrace.complexTrace (cornerLetterProd (cornerProjectionMap (bigEmbed E n) (projected D)).val (bigU E) w)=
    groupVNComplexTrace.complexTrace (cornerLetterProd (cornerProjectionMap (bigEmbed E' n) (projected D')).val (bigU E') w) at H
  rw [←bigEmbed_cornerLetterProd D w hw,←bigEmbed_cornerLetterProd D' w hw,
    bigEmbed_trace,bigEmbed_trace] at H
  exact H

/-- True original mixed star moment transport from any given second
discrete-group model, in particular the cyclic k-group projection model,
to arbitrary E/Q, preserving every original Fourier coefficient. -/
theorem paperLemma3_1_arbitrary_joint_moment_transport
    (k:ℕ)(hk:2≤k)(Q:TracialProjection (GroupVNType E))
    (R:TracialProjection (GroupVNType E'))
    (hQ:groupVNComplexTrace.complexTrace Q.val=Complex.ofReal ((k:ℝ)⁻¹))
    (hR:groupVNComplexTrace.complexTrace R.val=Complex.ofReal ((k:ℝ)⁻¹)):
    ∃Q':TracialProjection (GroupVNType (G E (ExactJ E n))),
    ∃R':TracialProjection (GroupVNType (G E' (ExactJ E' n))),
      (∀g:E,publicCoeff Q'.val (base g)=publicCoeff Q.val g) ∧
      (∀g:E',publicCoeff R'.val (base g)=publicCoeff R.val g) ∧
      (∀g:G E (ExactJ E n),g∉(base (E:=E) (J:=ExactJ E n)).range→publicCoeff Q'.val g=0) ∧
      (∀g:G E' (ExactJ E' n),g∉(base (E:=E') (J:=ExactJ E' n)).range→publicCoeff R'.val g=0) ∧
      (∀w:List CornerLetter,(∀a∈w,cornerLabelValid n a)→
        groupVNComplexTrace.complexTrace (cornerLetterProd Q'.val (finiteU (exactLabels E n)) w)=
        groupVNComplexTrace.complexTrace (cornerLetterProd R'.val (finiteU (exactLabels E' n)) w)):=by
  have hkR:(2:ℝ)≤k:=by exact_mod_cast hk
  have hp:0<(k:ℝ):=by linarith
  have ht:(k:ℝ)⁻¹<1:=inv_lt_one_of_one_lt₀ (by linarith)
  let D:ProjectionData E:=⟨Q,(k:ℝ)⁻¹,inv_pos.mpr hp,ht,hQ⟩
  let D':ProjectionData E':=⟨R,(k:ℝ)⁻¹,inv_pos.mpr hp,ht,hR⟩
  refine ⟨projected D,projected D',?_,?_,?_,?_,?_⟩
  · intro g;exact actualSubgroupVN_coeff base base_injective Q.val g
  · intro g;exact actualSubgroupVN_coeff base base_injective R.val g
  · intro g hg;exact actualSubgroupVN_coeff_off base base_injective Q.val hg
  · intro g hg;exact actualSubgroupVN_coeff_off base base_injective R.val hg
  · exact arbitrary_corner_joint_moments D D' rfl

end ArbitraryGap
end R587
