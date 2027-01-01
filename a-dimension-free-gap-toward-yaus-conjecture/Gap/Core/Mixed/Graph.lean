module
public import Gap.Core.Mixed.Continuity

/-! # The uniform estimate for all closed-graph one-forms -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Mixed
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint
variable {n : ℕ} {A : Amb n → End n} {ρ a b f g u w z : Amb n → ℝ}
  {α η : Amb n → Amb n} {s : ℝ}

def bound (ρ : Amb n → ℝ) (A : Amb n → End n) (s : ℝ) (q : Form n) (d : Two n) :=
  Real.sqrt (intrinsic ρ A q) + Real.sqrt s * (‖q‖ + dNorm d)

theorem quantitative_class (hn : 2 ≤ n) (h : SmoothPair ρ A) (hs : 0 < s)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hab : Charge ρ s a b)
    (hα : ContDiff ℝ ∞ α) (ht : Tangent α) :
    |mixedStressPair (weighted ρ) A a (classOf hα) - (s/2) * mixedRoundPair a (classOf hα)| ≤
      10 * Real.sqrt (err ρ A a b) * bound ρ A s (classOf hα) (dClass hα) := by
  have he := classOf_ae hα
  have he' : classOf hα =ᵐ[weighted ρ] α := (withDensity_absolutelyContinuous _ _) he
  have hw : mixedStressPair (weighted ρ) A a (classOf hα) = mixedStressPair (weighted ρ) A a α :=
    integral_congr_ae (he'.mono fun x hx => by simp only [hx])
  have hr : mixedRoundPair a (classOf hα) = mixedRoundPair a α :=
    integral_congr_ae (he.mono fun x hx => by simp only [hx])
  have hI : intrinsic ρ A (classOf hα) = intrinsic ρ A α :=
    integral_congr_ae (he'.mono fun x hx => by simp only [hx])
  rw [hw,hr,bound,hI,dClass_norm]
  apply (quantitative hn h hs ha hb hab hα ht).trans
  unfold J
  have hz := Real.sqrt_nonneg (err ρ A a b)
  linarith only [mul_nonneg hz (Real.sqrt_nonneg (intrinsic ρ A α)),
    mul_nonneg (mul_nonneg hz (Real.sqrt_nonneg s)) (norm_nonneg (classOf hα))]

theorem quantitative_graph (hn : 2 ≤ n) (h : SmoothPair ρ A) (hs : 0 < s)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hab : Charge ρ s a b)
    {q : Form n} {d : Two n} (hq : Exterior q d) :
    |mixedStressPair (weighted ρ) A a q - (s/2) * mixedRoundPair a q| ≤
      10 * Real.sqrt (err ρ A a b) * bound ρ A s q d := by
  obtain ⟨β,hsβ,htβ,hq',hd⟩ := hq
  obtain ⟨hI,hW,hR⟩ := three_continuous h ha
  have hL := ((hW.continuousAt.tendsto.comp hq').sub
    ((hR.continuousAt.tendsto.comp hq').const_mul (s/2))).abs
  have hD := ((hd.norm.pow 2).const_mul (1/2:ℝ)).sqrt
  have hB := (hI.continuousAt.tendsto.comp hq').sqrt.add
    ((hq'.norm.add hD).const_mul (Real.sqrt s))
  exact le_of_tendsto_of_tendsto' hL (hB.const_mul (10 * Real.sqrt (err ρ A a b)))
    (fun j => quantitative_class hn h hs ha hb hab (hsβ j) (htβ j))

end YauGap.Mixed
