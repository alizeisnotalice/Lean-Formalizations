module
public import R604.ActualGroupDimensionOne

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- Intrinsic dimension zero, in an arbitrary parameter ambient space.
The chart cover is finite independently of the label count and each
actual chart image contains at most one parameter. -/
theorem actual_group_dimensionZero_square (a n s:ℕ):
    ∀{D:ℕ}{S:Set (Ambient a)}{V:Ambient a→Fin s→Ambient (n+1)}
      (H:GroupCarrier D 0 S V){α:Type*}(E:Finset α)(y:α→Ambient a)(hy:∀z∈E,y z∈S)
      (f:AmbientL2 (n+1)),
      (∫⁻x,(groupMaximal E (fun z=>V (y z)) f x)^2∂volume)≤
        24^s*(cadBudget a D:ℝ≥0∞)*ENNReal.ofReal ‖f‖^2:=by
  intro D S V H α E y hy f
  obtain ⟨F,hFC,hCov,hChart⟩:=actual_group_chart_collection H E y hy
  have hEach:∀A∈F,(∫⁻x,(groupMaximal (chartPieceLabels E y A) (fun z=>V (y z)) f x)^2∂volume)≤
      24^s*ENNReal.ofReal ‖f‖^2:=by
    intro A hA
    obtain ⟨m,hm,U,W,J,hG,hJ,hJC,hEq⟩:=hChart A hA
    rw [hEq]
    have h:m=0:=by omega
    subst m
    have hCard:J.card≤1:=by simpa using Finset.card_le_univ J
    exact (groupMaximalL2_integral_square J W f).trans
      (mul_le_mul' ((mul_le_mul' (show (J.card:ℝ≥0∞)≤1 from by exact_mod_cast hCard) (le_refl ((24:ℝ≥0∞)^s))).trans_eq (one_mul _)) le_rfl)
  apply (lintegral_mono (groupMaximal_biUnion_square E F (chartPieceLabels E y) hCov (fun z=>V (y z)) f)).trans
  rw [lintegral_finsetSum' _ (fun A _=>(groupMaximalL2_aemeasurable (chartPieceLabels E y A) (fun z=>V (y z)) f).pow_const 2)]
  calc
    _≤∑A∈F,24^s*ENNReal.ofReal ‖f‖^2:=Finset.sum_le_sum hEach
    _=24^s*(F.card:ℝ≥0∞)*ENNReal.ofReal ‖f‖^2:=by rw [Finset.sum_const,nsmul_eq_mul];ring
    _≤_:=mul_le_mul' (mul_le_mul' le_rfl (by exact_mod_cast hFC)) le_rfl

end
end R604
