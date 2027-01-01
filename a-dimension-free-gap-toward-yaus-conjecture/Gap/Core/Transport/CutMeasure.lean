module
public import Gap.Core.Transport.Cutoff

/-! # Measurability of the cutoff derivative and passage from the Fisher estimate -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transport
open scoped ENNReal
open YauGap.Comparison YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  {c C T D t l r : ℝ} {Z : ℝ → Amb n → ℝ}
  {S : CommonPhysicalSources hn p h s ι}
variable (B : Range S c C T)

variable {ψ : ℝ → Amb n → ℝ} {dψ : ℝ → Amb n → Amb n}
open scoped TensorProduct

theorem commonGradient_measurable (S : CommonPhysicalSources hn p h s ι) :
    AEStronglyMeasurable (commonGradient S) (weighted ρ) := by
  apply Finset.aestronglyMeasurable_fun_sum
  intro i _
  let a := S.component i
  have hU := Lp.aestronglyMeasurable (weightedH2Value p a.u)
  have hG : AEStronglyMeasurable (⇑(roundH2Gradient (n := n) a.u)) (weighted ρ) :=
    (Lp.aestronglyMeasurable _).mono_ac (withDensity_absolutelyContinuous _ _)
  have hc : Continuous (fun z : ℝ => 4 * (max (z - a.b) 0)^3) := by fun_prop
  exact (aestronglyMeasurable_const (b := S.c i)).smul ((hc.comp_aestronglyMeasurable hU).smul hG)

theorem cut_derivative_measurable (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    (hψ : AEStronglyMeasurable (Function.uncurry ψ) ((logTime T).prod (weighted ρ)))
    (hd : AEStronglyMeasurable (Function.uncurry dψ) ((logTime T).prod (weighted ρ))) :
    AEStronglyMeasurable (Function.uncurry (cutDerivative S ψ dψ))
      ((logTime T).prod (weighted ρ)) := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  have hw := (S.weight_bounded hs.le).2.1
  have hg := commonGradient_measurable S
  have hg' : AEStronglyMeasurable (fun q : ℝ × Amb n => commonGradient S q.2)
      ((logTime T).prod (weighted ρ)) := hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hw' : AEStronglyMeasurable (fun q : ℝ × Amb n => S.weight q.2)
      ((logTime T).prod (weighted ρ)) := hw.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  exact (hψ.smul hg').add (hw'.smul hd)

theorem eval_measurable {D : Type*} [TopologicalSpace D]
    (F : Amb n × Amb n → D) (hF : Continuous F) (V : ℝ → Amb n → Amb n)
    (hV : AEStronglyMeasurable (Function.uncurry V) ((logTime T).prod (weighted ρ))) :
    AEStronglyMeasurable (Function.uncurry (fun t y => F (y,V t y))) ((logTime T).prod (weighted ρ)) := by
  have h2 : AEStronglyMeasurable (fun q : ℝ × Amb n => q.2) ((logTime T).prod (weighted ρ)) :=
    continuous_snd.aestronglyMeasurable
  exact hF.comp_aestronglyMeasurable (h2.prodMk hV)

theorem bivec_map_continuous (hA : Continuous A) :
    Continuous (fun q : Amb n × Amb n => sphereBivectorCLM n q.1 (A q.1 q.2)) :=
  ((sphereBivectorCLM_continuous n).comp continuous_fst).clm_apply
    ((hA.comp continuous_fst).clm_apply continuous_snd)

theorem cut_source_measurable (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    (hψ : AEStronglyMeasurable (Function.uncurry ψ) ((logTime T).prod (weighted ρ)))
    (hd : AEStronglyMeasurable (Function.uncurry dψ) ((logTime T).prod (weighted ρ))) :
    AEStronglyMeasurable (Function.uncurry (bivectorSource S ψ dψ))
      ((logTime T).prod (weighted ρ)) := by
  exact eval_measurable _ (bivec_map_continuous h.2.1.continuous)
    (cutDerivative S ψ dψ) (cut_derivative_measurable S hs hψ hd)

include B in
theorem M20_cut (hr : r ∈ Ioc 0 1)
    (hψ : AEStronglyMeasurable (Function.uncurry ψ) ((logTime T).prod (weighted ρ)))
    (hd : AEStronglyMeasurable (Function.uncurry dψ) ((logTime T).prod (weighted ρ)))
    (hpos : ∀ᵐ t ∂logTime T, ∀ᵐ x ∂weighted ρ, ψ t x ∈ Icc 0 1 ∧ (ψ t x = 0 → dψ t x = 0))
    (hband : ∀ᵐ t ∂logTime T, ∀ᵐ x ∂weighted ρ,
      x ∉ centralBand c C s S.scale t → ψ t x = 0 ∧ dψ t x = 0)
    (hi : fisherCost S T ψ dψ ≠ ⊤) :
    (∫⁻ x, ‖projected s r T ρ (bivectorSource S ψ dψ) x‖ₑ^2 ∂S.law) ≤
      ENNReal.ofReal (transportConstant C*residence c C*r^(2*gainExponent))*fisherCost S T ψ dψ := by
  have hcost := cut_source_cost S B.hs hpos
  exact (M20_trace B hr (cut_source_measurable S B.hs hψ hd) (cut_source_central S hband)
    (ne_top_of_le_ne_top hi hcost)).2.trans (mul_le_mul_right hcost _)

end YauGap.Transport
