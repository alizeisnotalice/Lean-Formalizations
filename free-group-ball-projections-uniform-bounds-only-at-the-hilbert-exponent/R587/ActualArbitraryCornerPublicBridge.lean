module
public import R587.OriginalScopeArbitraryVocabulary
public import R587.ActualArbitraryCornerWordLaw
@[expose] public section
noncomputable section
namespace R587
namespace ArbitraryGap
open PaperGenerator Set
open scoped CStarAlgebra ComplexOrder
universe u

-- Definition is in the shared original-scope vocabulary.
-- Definition is in the shared original-scope vocabulary.

theorem exactLabels_injective (E:Type u)(n:ℕ):Function.Injective (exactLabels E n):=
  fun a b h=>congrArg ULift.down h

variable {E:Type u}[Group E][DecidableEq E]
variable {n:ℕ}

-- Definition is in the shared original-scope vocabulary.

-- Definition is in the shared original-scope vocabulary.

-- Definition is in the shared original-scope vocabulary.

-- Definition is in the shared original-scope vocabulary.

/-- The original Lemma 3.1 word clause with the actual arbitrary discrete
base group, arbitrary projection of trace 1/k, and exactly n free
generators. The existential projected Q' is tied to every Fourier
coefficient of Q and has no off-base support. Every nonzero product
coefficient has the exact signed count and a unique gap encoding;
the conditional law is the actual positive normalized squared mass
on each fixed sign skeleton, with the exact product factors. -/
theorem paperLemma3_1_arbitrary_word_law
    (k:ℕ)(hk:2≤k)(Q:TracialProjection (GroupVNType E))
    (hQ:groupVNComplexTrace.complexTrace Q.val=Complex.ofReal ((k:ℝ)⁻¹))(m:Fin n→ℕ):
    ∃ Q':TracialProjection (GroupVNType (G E (ExactJ E n))),
      groupVNComplexTrace.complexTrace Q'.val=Complex.ofReal ((k:ℝ)⁻¹) ∧
      (∀g:E,publicCoeff Q'.val (base g)=publicCoeff Q.val g) ∧
      (∀g:G E (ExactJ E n),g∉(base (E:=E) (J:=ExactJ E n)).range→publicCoeff Q'.val g=0) ∧
      (∀b:Bool,HasSum (publicGapWeight Q ((k:ℝ)⁻¹) b) 1) ∧
      (∀g:G E (ExactJ E n),publicCoeff (publicDegreeProduct Q' ((k:ℝ)⁻¹) m) g≠0 →
        ∃w:List (Fin n×Bool),w∈paperPrefixBlocks m n ∧
          (∀i:Fin n,(w.filter (fun a=>a.1=i)).length=m i) ∧
          ∃C:Choice E (ExactJ E n) (w.map (labeledToken (exactLabels E n))) false,C.groupWord=g) ∧
      (∀w∈paperPrefixBlocks m n,
        ∃A:ℝ,0<A ∧
          HasSum (fun C:Choice E (ExactJ E n) (w.map (labeledToken (exactLabels E n))) false=>
            ‖publicCoeff (publicDegreeProduct Q' ((k:ℝ)⁻¹) m) C.groupWord‖^2) A ∧
          ∀C:Choice E (ExactJ E n) (w.map (labeledToken (exactLabels E n))) false,
            ‖publicCoeff (publicDegreeProduct Q' ((k:ℝ)⁻¹) m) C.groupWord‖^2/A=
            (List.zipWith (publicGapWeight Q ((k:ℝ)⁻¹))
              (flags (w.map (labeledToken (exactLabels E n))) false) C.gaps).prod):=by
  have hkR:(2:ℝ)≤k:=by exact_mod_cast hk
  have hpos:0<(k:ℝ):=by linarith
  have ht: (k:ℝ)⁻¹<1:=by
    rw [←one_div]
    exact (div_lt_iff₀ hpos).mpr (by linarith)
  let D:ProjectionData E:=⟨Q,(k:ℝ)⁻¹,inv_pos.mpr hpos,ht,hQ⟩
  let f:=exactLabels E n
  refine ⟨projected D,projected_trace D,?_,?_,?_,?_⟩
  · intro g
    exact actualSubgroupVN_coeff base base_injective Q.val g
  · intro g hg
    exact actualSubgroupVN_coeff_off base base_injective Q.val hg
  · intro b
    have H:=gapWeight_summable D b
    rw [←gapWeight_sum D b]
    exact H.hasSum
  · exact actual_arbitrary_degree_word_law D (exactLabels_injective E n) m

end ArbitraryGap
end R587
