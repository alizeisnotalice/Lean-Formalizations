module
public import R532.ActualAnnularPaperOriginal
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

@[expose] public section
namespace R532
open MeasureTheory Set Filter Function Metric FourierTransform
open R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform SchwartzMap ContDiff
noncomputable section

/-- Exact graph pushforward when the graph is defined only on the
measurable parameter subset, with its genuine restricted Lebesgue
measure. The globally-defined measurable extensions agree on E. -/
theorem paperAnnular_subtype_map {E:Set ℝ}(hE:MeasurableSet E)
    {X T:E→ℝ}{X' T':ℝ→ℝ}(hX':Measurable X')(hT':Measurable T')
    (eX:X'∘Subtype.val=X)(eT:T'∘Subtype.val=T):
    Measure.map (fun w:E=>(X w,T w)) (Measure.comap Subtype.val (volume:Measure ℝ))=
      Measure.map (fun w:ℝ=>(X' w,T' w)) (volume.restrict E):=by
  rw [←map_comap_subtypeVal hE (volume:Measure ℝ),Measure.map_map (hX'.prodMk hT') measurable_subtypeVal]
  congr 1
  funext w
  exact Prod.ext (congr_fun eX w).symm (congr_fun eT w).symm

/-- Original Proposition 3.1 with arbitrary measurable graph on its
actual parameter domain E; no global extension is hypothesized. -/
theorem actual_paper_prop31_mixed_subtype (C:ℕ→ℝ)(c Cstar p:ℝ)(hc:0<c)(hp:2≤p)(hp3:p<3)
    (hC:∀j,0≤C j):
    ∃A>0,∀{E:Set ℝ},MeasurableSet E→∀{φ:ℝ→ℝ},ActualCFJLZPhaseClass C c φ→
      ∀(X T:E→ℝ),Measurable X→Measurable T→∀a b R:ℝ,|a|≤1→1≤R→
      (∀w:E,|T w|≤R)→(∀w:E,(w:ℝ)=a*X w+b*T w)→
      (∀ξ∈phaseDomain,|b-a*deriv φ ξ|≤Cstar)→∀g:LinePacket,paperAnnularSupport g→∀t>0,
      Measure.map (fun w:E=>(X w,T w)) (Measure.comap Subtype.val (volume:Measure ℝ))
        {z|t<‖paperAnnularEvolution φ g z‖}≤
        ENNReal.ofReal ((A*R^(1/2-1/p)*paperAnnularPNorm p g/t)^(2*p/(p-1))):=by
  obtain ⟨A,hA,H⟩:=actual_paper_prop31_mixed_raw C c Cstar p hc hp hp3 hC
  refine ⟨A,hA,?_⟩
  intro E hE φ hφ X T hX hT a b R ha hR hTime hGraph hSlope g hg t ht
  obtain ⟨X',hX',eX⟩:=(MeasurableEmbedding.subtypeVal hE).exists_measurable_extend hX (fun _=>⟨(0:ℝ)⟩)
  obtain ⟨T',hT',eT⟩:=(MeasurableEmbedding.subtypeVal hE).exists_measurable_extend hT (fun _=>⟨(0:ℝ)⟩)
  have HT:∀w∈E,|T' w|≤R:=by
    intro w hw
    have h:=congr_fun eT (⟨w,hw⟩:E)
    change T' w=T ⟨w,hw⟩ at h
    rw [h]
    exact hTime _
  have HG:∀w∈E,w=a*X' w+b*T' w:=by
    intro w hw
    have h:=congr_fun eX (⟨w,hw⟩:E)
    have h':=congr_fun eT (⟨w,hw⟩:E)
    change X' w=X ⟨w,hw⟩ at h
    change T' w=T ⟨w,hw⟩ at h'
    rw [h,h']
    exact hGraph ⟨w,hw⟩
  rw [paperAnnular_subtype_map hE hX' hT' eX eT]
  exact H hE hφ X' T' hX' hT' a b R ha hR HT HG hSlope g hg t ht

theorem actual_paper_prop31_cubic_subtype (C:ℕ→ℝ)(c Cstar q:ℝ)(hc:0<c)(hq:3<q)
    (hC:∀j,0≤C j):
    ∃A>0,∀{E:Set ℝ},MeasurableSet E→∀{φ:ℝ→ℝ},ActualCFJLZPhaseClass C c φ→
      ∀(X T:E→ℝ),Measurable X→Measurable T→∀a b R:ℝ,|a|≤1→1≤R→
      (∀w:E,|T w|≤R)→(∀w:E,(w:ℝ)=a*X w+b*T w)→
      (∀ξ∈phaseDomain,|b-a*deriv φ ξ|≤Cstar)→∀g:LinePacket,paperAnnularSupport g→∀t>0,
      Measure.map (fun w:E=>(X w,T w)) (Measure.comap Subtype.val (volume:Measure ℝ))
        {z|t<‖paperAnnularEvolution φ g z‖}≤
        ENNReal.ofReal ((A*R^(1/6:ℝ)*paperAnnularPNorm 3 g/t)^q):=by
  obtain ⟨A,hA,H⟩:=actual_paper_prop31_cubic_raw C c Cstar q hc hq hC
  refine ⟨A,hA,?_⟩
  intro E hE φ hφ X T hX hT a b R ha hR hTime hGraph hSlope g hg t ht
  obtain ⟨X',hX',eX⟩:=(MeasurableEmbedding.subtypeVal hE).exists_measurable_extend hX (fun _=>⟨(0:ℝ)⟩)
  obtain ⟨T',hT',eT⟩:=(MeasurableEmbedding.subtypeVal hE).exists_measurable_extend hT (fun _=>⟨(0:ℝ)⟩)
  have HT:∀w∈E,|T' w|≤R:=by
    intro w hw
    have h:=congr_fun eT (⟨w,hw⟩:E)
    change T' w=T ⟨w,hw⟩ at h
    rw [h]
    exact hTime _
  have HG:∀w∈E,w=a*X' w+b*T' w:=by
    intro w hw
    have h:=congr_fun eX (⟨w,hw⟩:E)
    have h':=congr_fun eT (⟨w,hw⟩:E)
    change X' w=X ⟨w,hw⟩ at h
    change T' w=T ⟨w,hw⟩ at h'
    rw [h,h']
    exact hGraph ⟨w,hw⟩
  rw [paperAnnular_subtype_map hE hX' hT' eX eT]
  exact H hE hφ X' T' hX' hT' a b R ha hR HT HG hSlope g hg t ht

end
end R532
