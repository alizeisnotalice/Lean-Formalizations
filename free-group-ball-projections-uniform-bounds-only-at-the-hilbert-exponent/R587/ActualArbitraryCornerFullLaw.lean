module
public import R587.ActualArbitraryCornerFreeModel
public import R587.PaperCornerBridge
@[expose] public section
noncomputable section
namespace R587
namespace ArbitraryGap
open MeasureTheory Set
open scoped CStarAlgebra ComplexOrder
universe u
variable {E:Type u}[Group E][DecidableEq E]
variable {n:ℕ}

theorem projected_positive (D:ProjectionData E):
    0<groupVNComplexTrace.realTrace (projected (J:=ExactJ E n) D).val:=by
  rw [←groupVNComplexTrace.re_eq,projected_trace]
  exact D.t_pos

theorem bigEmbed_trace (X:GroupVNType (G E (ExactJ E n))):
    groupVNComplexTrace.complexTrace (bigEmbed E n X)=groupVNComplexTrace.complexTrace X:=
  actualSubgroupVN_trace _ _ _

theorem bigProjection_trace (D:ProjectionData E):
    groupVNComplexTrace.complexTrace (cornerProjectionMap (bigEmbed E n) (projected D)).val=(D.t:ℂ):=by
  change groupVNComplexTrace.complexTrace (bigEmbed E n (projected D).val)=_
  rw [bigEmbed_trace,projected_trace]

theorem bigProjection_positive (D:ProjectionData E):
    0<groupVNComplexTrace.realTrace (cornerProjectionMap (bigEmbed E n) (projected D)).val:=by
  rw [←groupVNComplexTrace.re_eq,bigProjection_trace]
  exact D.t_pos

def arbitraryCornerTrace (D:ProjectionData E)(n:ℕ):
    ComplexTracialState (CornerType (projected (J:=ExactJ E n) D)):=
  actualCornerTrace groupVNComplexTrace (projected D) (projected_positive D)

/-- Genuine freeness for the finite original free product of an
arbitrary discrete E and the designated n free generators. -/
theorem arbitrary_corner_freePrefix (D:ProjectionData E):
    FreeFamilyPrefix (arbitraryCornerTrace D n)
      (actualCornerRadialAlgebra (projected D) (finiteU (exactLabels E n)) D.t) n:=by
  have H:=actual_corner_free_family groupVNComplexTrace (bigFineAlgebra E) bigFineAlgebra_free
    (cornerProjectionMap (bigEmbed E n) (projected D)) D.t_pos D.t_lt_one
    (bigProjection_mem D) (bigProjection_trace D) (bigProjection_positive D)
    (bigU E) bigU_mem bigU_haar
  exact cornerEmbed_freePrefix groupVNComplexTrace groupVNComplexTrace (bigEmbed E n) bigEmbed_trace
    (projected D) (projected_positive D) (bigProjection_positive D)
    (finiteU (exactLabels E n)) (bigU E) D.t n (fun i hi=>bigEmbed_unitary hi) H

theorem arbitrary_corner_continuous_law (D:ProjectionData E){i:ℕ}(hi:i<n)
    (f:ℝ→ℝ)(hf:Continuous f):
    (arbitraryCornerTrace D n).realTrace
      (cfc f (actualCornerRadial (projected D) (finiteU (exactLabels E n)) D.t i))=
      ∫θ,f (Real.cos θ) ∂cornerAngleMeasure (cornerSigma D.t):=by
  have H:=cornerEmbed_continuous_law_transfer groupVNComplexTrace groupVNComplexTrace
    (bigEmbed E n) bigEmbed_trace (projected D) (projected_positive D)
    (bigProjection_positive D) (finiteU (exactLabels E n)) (bigU E) D.t i (bigEmbed_unitary hi) f hf
  unfold arbitraryCornerTrace
  rw [H]
  exact actual_corner_continuous_law groupVNComplexTrace (bigFineAlgebra E) bigFineAlgebra_free
    (cornerProjectionMap (bigEmbed E n) (projected D)) D.t_pos D.t_lt_one
    (bigProjection_mem D) (bigProjection_trace D) (bigProjection_positive D)
    (bigU E) bigU_mem bigU_haar i f hf

/-- Original Lemma 3.1's free and continuous spectral law, with the very
same projection lifted from E and tied to all original coefficients. -/
theorem paperLemma3_1_arbitrary_free_and_law
    (k:ℕ)(hk:2≤k)(Q:TracialProjection (GroupVNType E))
    (hQ:groupVNComplexTrace.complexTrace Q.val=Complex.ofReal ((k:ℝ)⁻¹)):
    ∃Q':TracialProjection (GroupVNType (G E (ExactJ E n))),
      groupVNComplexTrace.complexTrace Q'.val=Complex.ofReal ((k:ℝ)⁻¹) ∧
      (∀g:E,publicCoeff Q'.val (base g)=publicCoeff Q.val g) ∧
      (∀g:G E (ExactJ E n),g∉(base (E:=E) (J:=ExactJ E n)).range→publicCoeff Q'.val g=0) ∧
      ∃hPos:0<groupVNComplexTrace.realTrace Q'.val,
        (∀w:List (ℕ×CornerType Q'),w≠[]→
          (∀x∈w,x.1<n ∧ x.2∈paperCornerPolynomialSet Q' (finiteU (exactLabels E n)) ((k:ℝ)⁻¹) x.1 ∧
            (actualCornerTrace groupVNComplexTrace Q' hPos).complexTrace x.2=0)→
          w.IsChain (fun a b=>a.1≠b.1)→
          (actualCornerTrace groupVNComplexTrace Q' hPos).complexTrace (freeWordValue w)=0) ∧
        (∀i:ℕ,i<n→∀f:ℝ→ℝ,Continuous f→
          (actualCornerTrace groupVNComplexTrace Q' hPos).realTrace
            (cfc f (actualCornerRadial Q' (finiteU (exactLabels E n)) ((k:ℝ)⁻¹) i))=
            ∫θ,f (Real.cos θ) ∂cornerAngleMeasure (cornerSigma ((k:ℝ)⁻¹))):=by
  have hkR:(2:ℝ)≤k:=by exact_mod_cast hk
  have hp:0<(k:ℝ):=by linarith
  have ht:(k:ℝ)⁻¹<1:=inv_lt_one_of_one_lt₀ (by linarith)
  let D:ProjectionData E:=⟨Q,(k:ℝ)⁻¹,inv_pos.mpr hp,ht,hQ⟩
  refine ⟨projected D,projected_trace D,?_,?_,projected_positive D,?_,?_⟩
  · intro g
    exact actualSubgroupVN_coeff base base_injective Q.val g
  · intro g hg
    exact actualSubgroupVN_coeff_off base base_injective Q.val hg
  · intro w hw hmem hchain
    apply arbitrary_corner_freePrefix D w hw
    refine ⟨⟨?_,hchain⟩,fun x hx=>(hmem x hx).1⟩
    intro x hx
    exact ⟨(hmem x hx).2.1,(hmem x hx).2.2⟩
  · intro i hi f hf
    exact arbitrary_corner_continuous_law D hi f hf

end ArbitraryGap
end R587
