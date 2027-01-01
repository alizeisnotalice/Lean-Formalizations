module
public import R604.ActualPhysicalSampleMarkFormula

@[expose] public section
namespace R604
open Set
open scoped Classical InnerProductSpace
noncomputable section

def SamplingPreparedCell.reindex {m n s E:ℕ}{α β:Type*}(P:SamplingPreparedCell m n s E α)
    (z:β→α):SamplingPreparedCell m n s E β where
  b:=P.b
  V:=P.V
  S:=P.S
  X:=P.X
  A:=P.A
  hAS:=P.hAS
  hAD:=P.hAD
  hA:=P.hA
  y:=P.y∘z
  hy:=fun u=>P.hy (z u)
  a:=P.a∘z
  c:=P.c∘z
  t:=P.t∘z
  D:=fun u=>P.D (z u)
  hac:=fun u=>P.hac (z u)
  ht:=fun u=>P.ht (z u)
  hb:=fun u=>P.hb (z u)
  hDom:=fun u=>P.hDom (z u)
  hX:=fun u=>P.hX (z u)
  Aleft:=P.Aleft
  Aright:=P.Aright
  hLeft:=P.hLeft
  hRight:=P.hRight
  hLS:=P.hLS
  hLD:=P.hLD
  hRS:=P.hRS
  hRD:=P.hRD
  hLa:=fun u=>P.hLa (z u)
  hRc:=fun u=>P.hRc (z u)
  K:=P.K
  hK:=P.hK
  dw:=fun u=>P.dw (z u)
  hwDer:=fun u=>P.hwDer (z u)
  hRel:=fun u=>P.hRel (z u)

/-- Fibers with coincident actual base coordinates have the same
sentinels and physical root sets. Their potentially distinct labels
and derivative-chain representations do not affect these objects. -/
theorem actual_sampling_same_base {m n s E:ℕ}{α:Type*}
    (P:SamplingPreparedCell m n s E α){u v:α}(hy:P.y u=P.y v):
    P.a u=P.a v∧P.c u=P.c v∧∀ξ:Ambient n,actualFiberMarkers (P.D u) ξ=actualFiberMarkers (P.D v) ξ:=by
  have ha:P.a u=P.a v:=by
    apply (sampling_endpoint_graph_exact P v _).1.mp
    rw [←hy]
    exact P.hLa u
  have hc:P.c u=P.c v:=by
    apply (sampling_endpoint_graph_exact P v _).2.mp
    rw [←hy]
    exact P.hRc u
  refine ⟨ha,hc,fun ξ=>?_⟩
  have hF:∀i j,j≤P.b i→∀t∈Ioo (P.a u) (P.c u),
      chainExtended (P.D u i) j t=chainExtended (P.D v i) j t:=by
    intro i j hj t ht
    have hu:j≤(P.D u i).b:=by rw [P.hb];exact hj
    have hv:j≤(P.D v i).b:=by rw [P.hb];exact hj
    have ht':t∈Ioo (P.a v) (P.c v):=by rwa [←ha,←hc]
    rw [chainExtended_agrees _ (P.hac u) _ hu ht,chainExtended_agrees _ (P.hac v) _ hv ht',
      ←P.hX u i j hu t ht,←P.hX v i j hv t ht',hy]
  ext t
  constructor
  · rintro ⟨ht,i,j,hj,hZero⟩
    have hb:j≤P.b i:=by rw [←P.hb u i];exact hj.trans (min_le_left _ _)
    exact ⟨by rwa [←ha,←hc],i,j,by simpa [P.hb] using hj,by rw [←hF i j hb t ht];exact hZero⟩
  · rintro ⟨ht,i,j,hj,hZero⟩
    have hb:j≤P.b i:=by rw [←P.hb v i];exact hj.trans (min_le_left _ _)
    have ht':t∈Ioo (P.a u) (P.c u):=by rwa [ha,hc]
    exact ⟨ht',i,j,by simpa [P.hb] using hj,by rw [hF i j hb t ht'];exact hZero⟩

theorem actual_sampling_same_base_ordered_height {m n s E:ℕ}{α:Type*}
    (P:SamplingPreparedCell m n s E α){u v:α}(hy:P.y u=P.y v)(ξ:Ambient n)(j:ℕ):
    orderedMarkerHeight (P.D u) ξ j=orderedMarkerHeight (P.D v) ξ j:=by
  obtain ⟨ha,hc,hroot⟩:=actual_sampling_same_base P hy
  induction j with
  | zero=>exact ha
  | succ j ih=>
    simp only [orderedMarkerHeight,nextMarkerHeight]
    rw [ih,hroot ξ,hc]

end
end R604
