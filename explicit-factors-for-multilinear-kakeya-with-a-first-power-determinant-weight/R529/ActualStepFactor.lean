module
public import R529.StepFactorBound

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter
open scoped Topology BigOperators ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
variable {n:ℕ}

namespace StepDensity

def degree (P:StepDensity n):ℕ:=Nat.ceil (2*P.radius*((n:ℝ)^2/P.side))+1

lemma degree_pos (P:StepDensity n):0<P.degree:=Nat.succ_pos _
lemma degree_size (P:StepDensity n):2*P.radius*((n:ℝ)^2/P.side)≤P.degree:=by
  unfold degree
  have H:=Nat.le_ceil (2*P.radius*((n:ℝ)^2/P.side))
  exact H.trans (by exact_mod_cast Nat.le_succ _)

lemma actual_step_matrix (P:StepDensity n):
    ∃A:RadialMatrix n P.degree,IsUnit A∧radialTarget A P.tripleMeasure:=by
  apply actual_radial_isotropy_matrix P.tripleCorner P.weight (s:=3*P.side) (R:=P.radius+P.side)
    (by linarith [P.side_pos]) (by linarith [P.radius_pos,P.side_pos]) P.weight_nonneg P.weight_sum
  · intro i j
    dsimp [tripleCorner]
    linarith [(P.corner_bounds i j).1]
  · intro i j
    dsimp [tripleCorner]
    linarith [(P.corner_bounds i j).2]

theorem actual_step_directional_factor (P:StepDensity n)(hn:0<n):
    ∃G:Coord n×Space n→ℝ≥0∞,Measurable G ∧ (∀p,G p<∞) ∧
      (∀x:Coord n,∀v:Space n,‖v‖=1→∫⁻t:ℝ,G (x+t•WithLp.ofLp v,v)≤1) ∧
      (∀x:Coord n,∀v:Fin n→Space n,(∀i,‖v i‖=1)→
        ENNReal.ofReal (P.value x)*ENNReal.ofReal |(columns (fun i=>WithLp.ofLp (v i))).det|≤
          (ENNReal.ofReal (stepAbsoluteConstant*n))^n*∏i,G (x,v i)) ∧
      (∀x:Coord n,∀v:Space n,‖v‖=1→G (x,v)≤∑i:Fin n,G (x,coordinateUnit i)):=by
  obtain ⟨A,hA,hM⟩:=P.actual_step_matrix
  refine ⟨P.factor A,P.factor_measurable A hA,fun _=>ENNReal.ofReal_lt_top,?_,?_,?_⟩
  · intro x v hv
    exact P.rawFactor_line A hA P.degree_pos P.degree_size x v hv
  · intro x v hv
    have H:=P.rawFactor_point A hA hn P.degree_pos hM x v hv
    unfold factor
    rw [←ENNReal.ofReal_mul (P.value_nonneg _),←ENNReal.ofReal_pow (by unfold stepAbsoluteConstant;positivity),
      ←ENNReal.ofReal_prod_of_nonneg (fun i _=>P.rawFactor_nonneg A x (v i)),←ENNReal.ofReal_mul (pow_nonneg (by unfold stepAbsoluteConstant;positivity) _)]
    exact ENNReal.ofReal_le_ofReal H
  · intro x v hv
    exact P.factor_coord_dom A hA hn x v hv

end StepDensity
end
end R529
