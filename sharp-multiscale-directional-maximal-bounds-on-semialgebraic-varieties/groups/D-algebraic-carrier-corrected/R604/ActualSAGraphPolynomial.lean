module
public import R604.ActualSAAtomPolynomial
public import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Topology
noncomputable section

/-- A graph with single-valued last coordinate: fixing all preceding
coordinates fixes the entire point. -/
def lastCoordinateGraph {n:ℕ}(S:Set (Ambient (n+1))):Prop:=
    ∀x∈S,∀y∈S,(∀i:Fin n,x i.castSucc=y i.castSucc)→x=y

theorem lastCoordinateGraph_emptyInterior {n:ℕ}{S:Set (Ambient (n+1))}(hS:lastCoordinateGraph S):
    interior S=∅:=by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε,hε,hBall⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let y:=x+(ε/2) • flatCoordinate (Fin.last n)
  have hX:x∈S:=interior_subset hx
  have hY:y∈S:=by
    apply hBall
    rw [Metric.mem_ball,dist_eq_norm]
    have hD:y-x=(ε/2) • flatCoordinate (Fin.last n):=by dsimp [y];abel
    rw [hD,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity:0<ε/2)]
    have H:‖flatCoordinate (Fin.last n)‖=1:=by
      apply (sq_eq_sq₀ (norm_nonneg _) (show (0:ℝ)≤1 by norm_num)).mp
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [flatCoordinate]
    rw [H,mul_one]
    linarith
  have hSame:∀i:Fin n,x i.castSucc=y i.castSucc:=by
    intro i
    have hi:i.castSucc≠Fin.last n:=Fin.castSucc_ne_last i
    simp [y,flatCoordinate,hi]
  have hEq:=hS x hX y hY hSame
  have H:=congrArg (fun x:Ambient (n+1)=>x (Fin.last n)) hEq
  simp [y,flatCoordinate] at H
  linarith

theorem actual_semialgebraic_graph_polynomial {n D:ℕ}{S:Set (Ambient (n+1))}
    (hS:SemialgebraicComplexity D S)(hGraph:lastCoordinateGraph S):
    ∃p:MvPolynomial (Fin (n+1)) ℝ,p≠0∧p.totalDegree≤D^2∧
      ∀x∈S,saEval p x=0:=
  actual_semialgebraic_emptyInterior_polynomial hS (lastCoordinateGraph_emptyInterior hGraph)

end
end R604
