module
public import Gap.Core.Transfer.Integrals

/-! # Joint Borel densities for the two fixed bivector targets -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open Heat TensorProduct
variable {X : Type*} [MeasurableSpace X] {l : X → ℝ} {x a : X → Amb n}
  {q : X → Amb n → ℝ}

theorem moving_normal (h : SmoothPair ρ A) (hl : Measurable l)
    (hx : Measurable x) (hq : Measurable (Function.uncurry q)) :
    Measurable (fun r => normalCost n (l r) ρ A (q r) (x r)) := by
  exact moving_observable h hl hx hq hx (roundNormalTraceAngle n A)
    (roundNormalTraceAngle_continuous h.2.1.continuous).measurable

theorem moving_wedge (h : SmoothPair ρ A) (hl : Measurable l)
    (hx : Measurable x) (ha : Measurable a) (hq : Measurable (Function.uncurry q)) :
    Measurable (fun r => wedgeDensity n (l r) ρ A (q r) (x r) (a r)) := by
  let _ := h.2.2.1.1
  have hs : Continuous (fun p : Amb n × Amb n => sphereBivector n p.1 p.2) :=
    sphereBivector_continuous continuous_fst continuous_snd
  have hL : Continuous (fun z : RoundBivector n => lineTensor z) :=
    (TensorProduct.mkL ℝ (RoundBivector n) (RoundBivector n)).continuous.clm_apply continuous_id
  have hR : Continuous (fun y : Amb n => (Real.sqrt (n : ℝ))⁻¹ • y) :=
    continuous_id.const_smul ((Real.sqrt (n : ℝ))⁻¹ : ℝ)
  have hB := continuous_bivectorTensor (Heat.basis n) hR (continuous_complement h.2.1.continuous)
  have hv : Continuous (fun p : (Amb n × Amb n) × Amb n =>
      roundBivectorStressQuad n A p.2 (sphereBivector n p.1.1 p.1.2)) :=
    ((hs.norm.pow 2).comp continuous_fst).sub
      (((hL.comp hs).comp continuous_fst).inner (hB.comp continuous_snd))
  exact moving_observable h hl hx hq (hx.prodMk ha)
    (fun p y => roundBivectorStressQuad n A y (sphereBivector n p.1 p.2)) hv.measurable

end YauGap.Transfer
