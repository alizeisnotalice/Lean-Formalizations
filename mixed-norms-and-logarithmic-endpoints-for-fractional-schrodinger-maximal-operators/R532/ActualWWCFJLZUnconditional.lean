module
public import R532.ActualWWGridFinal
public import R532.ActualWWGlobalCFJLZFinal

@[expose] public section
namespace R532.OS29
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 6000000

/-- Exact fixed-constant physical grid specialization. No target
incidence theorem or separate geometric hypothesis. -/
theorem actual_WW_CFJLZ_grid {t e:ℝ}(ht:0 < t)(ht2:t < 2)(he:0 < e):
    ∃c:ℝ,0 < c ∧ WWCFJLZGridGain t (e^2) e c:=by
  obtain ⟨η,L,c,hη,hη1,hL,hc,H⟩:=actual_WW_grid_at_all ht ht2 he (sq_pos_of_pos he)
  let c':=c*((6*140*4160:ℝ)^(-L))
  have hc':0 < c':=by dsimp[c'];positivity
  refine ⟨c',hc',?_⟩
  intro n Γ hΓ M hM D hKT hAbs hRel
  have hρ:delta n ≤ (delta n)^η:=by simpa only [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_ge (delta_pos n) (delta_le_one n) hη1)
  have H':=H n 6 140 4160 Γ (delta n) (by norm_num) (by norm_num) (by norm_num) hΓ le_rfl hρ M hM D hKT hAbs hRel
  simpa only [c',wwGlobalQuantity,wwIncidenceQuantity] using (by convert H' using 1 <;> ring :
    c'*(delta n)^e*wwIncidenceQuantity (delta n) t Γ M D.P.card ≤ D.U.card)

/-- The literal original physical incidence theorem, including the
full Euclidean measure, F tolerance, and relative two-ends. -/
theorem actual_CFJLZ_lemma23 {t η V:ℝ}(ht:0 < t)(ht2:t < 2)(hη:0 < η)(hη1:η < 1/4)(hV:0 ≤ V):
    ∃δ₀ cInc:ℝ,0 < δ₀ ∧ 0 < cInc  ∧ 
      ∀δ:ℝ,0 < δ  →  δ ≤ δ₀  →  ∀{α:Type} (μ:Measure (ℝ×ℝ))(P:Set (ℝ×ℝ))(hP:MeasurableSet P)
      (hBox:P ⊆ Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1)(C u B F:ℝ),0 < C  →  0 < u  →  0 < B  →  1 ≤ F  → 
      (∀q:ℝ×ℝ,∀r:ℝ,δ ≤ r  →  r ≤ 1  →  μ (cfjlzEuclideanBall q r) ≤ ENNReal.ofReal (C*r^t))  → 
      ∀(v b:α  →  ℝ)(L:(ℝ×ℝ) → Finset α)(A:Finset α),
      (∀z ∈ P,L z ⊆ A ∧ u ≤ ((L z).card:ℝ))  → 
      (∀z ∈ P,∀a ∈ L z,|v a| ≤ V  ∧  |z.1-z.2*v a-b a| ≤ F*δ)  → 
      (∀z ∈ P,∀a ∈ L z,∀b ∈ L z,a≠b  →  10*δ ≤ |v a-v b|)  → 
      (∀z ∈ P,∀a b:ℝ,δ ≤ b-a  →  b-a ≤ 1  →  (((L z).filter (fun l=>v l ∈ Icc a b)).card:ℝ) ≤ B*((b-a)/δ)^(min t (2-t)))  → 
      (∀z ∈ P,∀a b:ℝ,δ ≤ b-a  →  b-a ≤ 1  →  (((L z).filter (fun l=>v l ∈ Icc a b)).card:ℝ) ≤ ((L z).card:ℝ)*δ^(-η^3)*(b-a)^η)  → 
      cInc*δ^(2*η-t/2)*B^(-1/2:ℝ)*u^(3/2:ℝ)*μ.real P/C ≤ F*A.card :=
  wwCFJLZ_literal_lemma23_of_grid ht ht2 hη hη1 hV (fun e he=>actual_WW_CFJLZ_grid ht ht2 he)

end
end R532.OS29
