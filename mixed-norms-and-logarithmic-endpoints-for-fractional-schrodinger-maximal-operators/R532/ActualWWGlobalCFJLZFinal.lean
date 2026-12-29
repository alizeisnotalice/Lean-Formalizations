module
public import R532.ActualWWGlobalCFJLZSmallScale

@[expose] public section
namespace R532.OS29
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 6500000

/-- Literal CFJLZ Lemma 2.3 from the uniform finite WW grid theorem.
The Euclidean measure, raw labels, actual slopes and two-ends
quantifiers are preserved. No additional density or support premise
has been imposed. -/
theorem wwCFJLZ_literal_lemma23_of_grid {t η V:ℝ}(ht:0<t)(ht2:t<2)(hη:0<η)(hη1:η<1/4)(hV:0 ≤ V)
    (hWW:∀e:ℝ,0<e → ∃c:ℝ,0<c ∧ WWCFJLZGridGain t (e^2) e c):
    ∃δ₀ cInc:ℝ,0<δ₀∧0<cInc ∧
      ∀δ:ℝ,0<δ → δ ≤ δ₀ → ∀{α:Type} (μ:Measure (ℝ×ℝ))(P:Set (ℝ×ℝ))(hP:MeasurableSet P)
      (hBox:P⊆Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1)(C u B F:ℝ),0<C → 0<u → 0<B → 1 ≤ F →
      (∀q:ℝ×ℝ,∀r:ℝ,δ ≤ r → r ≤ 1 → μ (cfjlzEuclideanBall q r) ≤ ENNReal.ofReal (C*r^t)) →
      ∀(v b:α → ℝ)(L:(ℝ×ℝ) → Finset α)(A:Finset α),
      (∀z ∈ P,L z⊆A∧u ≤ ((L z).card:ℝ)) →
      (∀z ∈ P,∀a ∈ L z,|v a| ≤ V ∧ |z.1-z.2*v a-b a| ≤ F*δ) →
      (∀z ∈ P,∀a ∈ L z,∀b ∈ L z,a≠b → 10*δ ≤ |v a-v b|) →
      (∀z ∈ P,∀a b:ℝ,δ ≤ b-a → b-a ≤ 1 → (((L z).filter (fun l=>v l ∈ Icc a b)).card:ℝ) ≤ B*((b-a)/δ)^(min t (2-t))) →
      (∀z ∈ P,∀a b:ℝ,δ ≤ b-a → b-a ≤ 1 → (((L z).filter (fun l=>v l ∈ Icc a b)).card:ℝ) ≤ ((L z).card:ℝ)*δ^(-η^3)*(b-a)^η) →
      cInc*δ^(2*η-t/2)*B^(-1/2:ℝ)*u^(3/2:ℝ)*μ.real P/C ≤ F*A.card:=by
  let e:=η/8
  let γ:=e^2
  let κ:=wwCFJLZScale V
  have he:0<e:=by unfold e;positivity
  have he1:e ≤ 1:=by unfold e;linarith
  have hesmall:e ≤ η/4:=by unfold e;linarith
  have hγ:0 ≤ γ:=by unfold γ;positivity
  have hγsmall:γ ≤ η/4:=by unfold γ e;nlinarith [mul_lt_mul_of_pos_right hη1 hη]
  have hγ1:γ ≤ 1:=by linarith
  have hGap:γ<η-η^2:=by nlinarith [hγsmall,mul_lt_mul_of_pos_right hη1 hη]
  have hκ:0<κ:=wwCFJLZScale_pos hV
  have hκ1:κ ≤ 1/16:=(wwCFJLZScale_bound hV).1
  obtain ⟨c,hc,hGrid⟩:=hWW e he
  obtain ⟨δ₀,hδ₀,hδ₀1,hSmall⟩:=wwCFJLZ_small_scale hη hη1 hγ hγsmall hκ hκ1
  let cInc:=wwCFJLZIncConstant t e V c
  refine ⟨δ₀,cInc,hδ₀,wwCFJLZIncConstant_pos hV hc,?_⟩
  intro δ hδ hδ₁ α μ P hP hBox C u B F hC hu hB hF hGrowth v b L A hLA hIv hSv hAbs hRel
  have hδ1:=hδ₁.trans hδ₀1
  by_cases hM:0<μ.real P
  · obtain ⟨T,hT,hTm,hSep,hBall⟩:=cfjlzMeasure_closed_separated_points hP hBox hδ hδ1 hC ht ht2 hGrowth
    have hT0:T.Nonempty:=Finset.card_pos.mp (by
      have H:0<μ.real P/(90*C*δ^t):=by positivity
      exact_mod_cast H.trans_le hTm)
    have hTBox:(↑T:Set (ℝ×ℝ))⊆Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1:=hT.trans hBox
    obtain ⟨N,hdlo,hdhi⟩:=wwCFJLZ_choose_grid hδ hδ1 hV
    obtain ⟨hCsmall,hMesh,hLoss⟩:=hSmall δ hδ hδ₁ N hdlo hdhi
    have H:=wwCFJLZ_physical_grid_reduction N hδ hδ1 hη ht ht2 hγ hγ1 hGap hu hB hF hV he.le he1 hc hGrid
      hdlo hdhi hCsmall hMesh T hT0 hTBox hSep hBall v b L A
      (fun z hz=>hLA z (hT hz)) (fun z hz=>hIv z (hT hz)) (fun z hz=>hSv z (hT hz))
      (fun z hz=>hAbs z (hT hz)) (fun z hz=>hRel z (hT hz))
    have hGain:c*(delta N)^e*wwGlobalQuantity (delta N) t (3*(⌈2*V⌉₊+1:ℝ)*B) u T.card ≤
       ((8*10^9:ℝ)*((N+1:ℝ)*(N+6))*140*δ^(-η*(t+3*γ)/2))*(35*F*A.card):=by
      convert H using 1 <;> ring
    exact wwCFJLZ_scalar_finish hδ hδ1 hη hη1 ht ht2 hγ hγsmall he.le hesmall hu hB hF hV hc hC
      hM.le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (delta_pos N) hdlo hTm hLoss hGain
  · have hZero:μ.real P=0:=le_antisymm (le_of_not_gt hM) ENNReal.toReal_nonneg
    rw [hZero,mul_zero,zero_div]
    positivity [show 0 ≤ F by linarith]

end
end R532.OS29
