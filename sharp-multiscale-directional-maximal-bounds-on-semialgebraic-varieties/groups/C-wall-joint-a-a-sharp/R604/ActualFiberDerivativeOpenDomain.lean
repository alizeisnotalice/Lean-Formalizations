module
public import R604.ActualUniformLogPreparation

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_fiber_derivative_iff_polynomial_open {g:ℝ→ℝ}{S:Set ℝ}{t h:ℝ}(ht:S∈𝓝 t):
    HasDerivAt g h t↔∀ε:ℝ,0<ε→∃δ:ℝ,0<δ∧∀s∈S,
      0<(s-t)^2→(s-t)^2<δ^2→(g s-g t-h*(s-t))^2<ε^2*(s-t)^2:=by
  obtain ⟨e,he,hE⟩:=Metric.mem_nhds_iff.mp ht
  have hSub:Ioo (t-e) (t+e)⊆S:=by
    intro s hs
    apply hE
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hs.1,hs.2]
  have hT:t∈Ioo (t-e) (t+e):=⟨by linarith,by linarith⟩
  constructor
  · intro hd
    have H:∀ε:ℝ,0<ε→∃δ:ℝ,0<δ∧∀s∈Ioo (t-e) (t+e),0<(s-t)^2→(s-t)^2<δ^2→(g s-g t-h*(s-t))^2<ε^2*(s-t)^2:=(actual_fiber_derivative_iff_polynomial hT).mp hd
    intro ε hε
    obtain ⟨δ,hδ,Hδ⟩:=H ε hε
    let d:=min δ e
    have hd':0<d:=lt_min hδ he
    refine ⟨d,hd',?_⟩
    intro s hs hne hDist
    have hAbs:|s-t|<d:=by rw [sq_lt_sq,abs_of_pos hd'] at hDist;exact hDist
    have hA:|s-t|<e:=hAbs.trans_le (min_le_right _ _)
    have hI:s∈Ioo (t-e) (t+e):=by have K:=abs_lt.mp hA;constructor <;> linarith [K.1,K.2]
    have hD:|s-t|<δ:=hAbs.trans_le (min_le_left _ _)
    have hSq:(s-t)^2<δ^2:=by rw [sq_lt_sq,abs_of_pos hδ];exact hD
    exact Hδ s hI hne hSq
  · intro H
    apply (actual_fiber_derivative_iff_polynomial hT).mpr
    intro ε hε
    obtain ⟨δ,hδ,h⟩:=H ε hε
    exact ⟨δ,hδ,fun s hs=>h s (hSub hs)⟩

def parameterizedScalarGraphOn {n:ℕ}(V:Set (Ambient n))(S:Ambient n→Set ℝ)(g:Ambient n→ℝ→ℝ):Set (Ambient (n+2)):=
  {z|∃y∈V,∃t∈S y,z=cadTuplePoint y ![t,g y t]}

theorem parameterizedScalarGraphOn_tuple_exact {n:ℕ}{V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ}
    (y:Ambient n)(t u:ℝ):cadTuplePoint y ![t,u]∈parameterizedScalarGraphOn V S g↔y∈V∧t∈S y∧u=g y t:=by
  constructor
  · rintro ⟨y',hy',s,hs,he⟩
    obtain ⟨hy,hP⟩:=concatAmbient_injective_pair he
    subst y'
    have hT:t=s:=congrArg (fun z:Ambient 2=>z 0) hP
    have hU:u=g y s:=congrArg (fun z:Ambient 2=>z 1) hP
    subst s
    exact ⟨hy',hs,hU⟩
  · rintro ⟨hy,ht,rfl⟩
    exact ⟨y,hy,t,ht,rfl⟩

theorem parameterizedScalarGraphOn_section {n:ℕ}{V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ}{y:Ambient n}(hy:y∈V):
    (concatAmbient (m:=2) y) ⁻¹' parameterizedScalarGraphOn V S g=scalarGraphOn (g y) (S y):=by
  ext x
  constructor
  · rintro ⟨y',_,t,ht,he⟩
    rw [cadTuplePoint_scalarGraph] at he
    obtain ⟨rfl,rfl⟩:=concatAmbient_injective_pair he
    exact ⟨t,ht,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨y,hy,t,ht,(cadTuplePoint_scalarGraph y t _).symm⟩

end
end R604
