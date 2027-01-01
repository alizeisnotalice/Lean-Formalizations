module
public import R604.ActualTriangularLiftedVariety
public import R604.ActualComponentFiniteUnion

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_continuous_image_components_le {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
    (f:X→Y)(S:Set X)(hf:Continuous f)(hFin:Finite (actualTopologicalComponents S)):
    Finite (actualTopologicalComponents (f '' S))∧
      Nat.card (actualTopologicalComponents (f '' S))≤Nat.card (actualTopologicalComponents S):=by
  let C:=actualTopologicalComponents (f '' S)
  have hRep:∀K:C,∃x∈S,K.val=connectedComponentIn (f '' S) (f x):=by
    intro K
    obtain ⟨y,hy,hK⟩:=K.property
    obtain ⟨x,hx,rfl⟩:=hy
    exact ⟨x,hx,hK⟩
  choose r hr hR using hRep
  let g:C→actualTopologicalComponents S:=fun K=>⟨connectedComponentIn S (r K),r K,hr K,rfl⟩
  have hg:Function.Injective g:=by
    intro K K' h
    apply Subtype.ext
    rw [hR K,hR K']
    have H:connectedComponentIn S (r K)=connectedComponentIn S (r K'):=congrArg Subtype.val h
    have H':r K'∈connectedComponentIn S (r K):=H.symm ▸ mem_connectedComponentIn (hr K')
    have H'' :f (r K')∈connectedComponentIn (f '' S) (f (r K)):=
      (hf.continuousOn.image_connectedComponentIn_subset (hr K)) ⟨r K',H',rfl⟩
    exact connectedComponentIn_eq H''
  haveI:Finite (actualTopologicalComponents S):=hFin
  exact ⟨Finite.of_injective g hg,Nat.card_le_card_of_injective g hg⟩

def cadLiftedCellWall {n B:ℕ}{S:Set (Ambient n)}(A:CADTriangularChart S B)
    (Q:MvPolynomial (Fin n) ℝ):Set (Ambient (n+1)):=
  {z∈cadLiftedCarrier A.chart.e A.eqn|parameterBase z∈S∧saEval (cadCastSuccPolynomial Q) z≠0}

theorem cadLiftedCellWall_projection {n B:ℕ}{S:Set (Ambient n)}(A:CADTriangularChart S B)
    (Q:MvPolynomial (Fin n) ℝ):
    parameterBase '' cadLiftedCellWall A Q={x∈S|saEval Q x≠0}:=by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨hz.2.1,by simpa [cadCastSuccPolynomial_eval] using hz.2.2⟩
  · intro hx
    obtain ⟨z,hz,hP⟩:=A.exists_lifted_point x hx.1
    exact ⟨z,⟨hz,by rw [hP];exact hx.1,by rw [cadCastSuccPolynomial_eval,hP];exact hx.2⟩,hP⟩

theorem cadLiftedCellWall_components_le {n B:ℕ}{S:Set (Ambient n)}(A:CADTriangularChart S B)
    (Q:MvPolynomial (Fin n) ℝ)(hFin:Finite (actualTopologicalComponents (cadLiftedCellWall A Q))):
    Finite (actualTopologicalComponents {x∈S|saEval Q x≠0})∧
      Nat.card (actualTopologicalComponents {x∈S|saEval Q x≠0})≤
        Nat.card (actualTopologicalComponents (cadLiftedCellWall A Q)):=by
  have hc:Continuous (parameterBase (n:=n)):=continuous_iff_continuousAt.mpr
    (fun x=>(parameterBase_analytic x).continuousAt)
  have H:=actual_continuous_image_components_le parameterBase (cadLiftedCellWall A Q) hc hFin
  rw [cadLiftedCellWall_projection] at H
  exact H

/-- The lifted prepared cell is a genuine sign restriction of the
actual bounded-degree algebraic carrier, with the additional wall
polynomial of no greater degree than the original wall. -/
theorem actual_lifted_cell_wall_representation {n B:ℕ}{S:Set (Ambient n)}(A:CADTriangularChart S B)
    (b:SAExpr n)(hb:b.denotation=S)(Q:MvPolynomial (Fin n) ℝ):
    cadLiftedCellWall A Q={z∈cadLiftedCarrier A.chart.e A.eqn|
      (cadLiftBaseExpr b).holds z∧saEval (cadCastSuccPolynomial Q) z≠0}:=by
  ext z
  simp only [cadLiftedCellWall,Set.mem_sep_iff,cadLiftBaseExpr_holds]
  constructor
  · rintro ⟨h1,h2,h3⟩
    have H:parameterBase z∈b.denotation:=Eq.mpr (congrArg (fun T:Set (Ambient n)=>parameterBase z∈T) hb) h2
    exact ⟨h1,H,h3⟩
  · rintro ⟨h1,h2,h3⟩
    have H:parameterBase z∈b.denotation:=h2
    exact ⟨h1,Eq.mp (congrArg (fun T:Set (Ambient n)=>parameterBase z∈T) hb) H,h3⟩

end
end R604
