module
public import Gap.Core.Transfer.PositiveJoint
public import Gap.Endpoint.HeatDisplacement

/-! # Log-time integration for variable physical resolvent markers -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {l B : ℝ}

theorem Cost.dominated {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b : X → ℝ}
    (ha : Cost μ a K) (hb : AEStronglyMeasurable b μ)
    (he : ∀ᵐ x ∂μ, 0 ≤ b x ∧ b x ≤ a x) : Cost μ b K := by
  have hi : Integrable b μ := ha.int.mono' hb (he.mono fun x hx => by
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2)
  exact ⟨hi,ha.upper hi (he.mono fun _ h => h.2)⟩

structure Marked (ρ : Amb n → ℝ) (A : Amb n → End n) (s M H : ℝ)
    (W F G : Amb n → ℝ) : Prop where
  eqn : Marker ρ s F G
  sup : Bounded M G
  support : Supported W M G
  dom : ∀ᵐ x ∂weighted ρ, (G x)^2 ≤ M*W x
  budget : massSq (weighted ρ) G + energy (weighted ρ) A G ≤ H

theorem variable_transfer {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {k e l : X → ℝ} {q v g : X → Amb n → ℝ}
    (hn : 0 < n) (h : SmoothPair ρ A) (hs : 0 < s)
    (hM : 0 ≤ M) (hW : ∀ᵐ x ∂weighted ρ, 0 ≤ W x) (hB : 0 ≤ B)
    (hl : Measurable l) (hq : Measurable (Function.uncurry q))
    (hv : Measurable (Function.uncurry v)) (hd : Measurable (Function.uncurry (fun r => gradS (v r))))
    (hk : Cost μ k K) (he : Cost μ e H)
    (hc : ∀ᵐ t ∂μ, ∃ (ht : 0 < l t) (hw : ContDiff ℝ ∞ (q t)),
      ChargeAt hn h hw hs ht W M (k t) ∧ Window ρ (q t) (l t) (fun _ => s*B) ∧
      Marked ρ A s M (e t) W (v t) (g t)) :
    Cost μ (fun t => jointTransfer hn ρ A s (l t) (q t) (v t))
      (3*factor M*((1+2*M)*K+H)+2*B*H) := by
  have hf : 0 ≤ factor M := by unfold factor; positivity
  apply ((((hk.mul (c := 1+2*M) (by positivity)).add he).mul
    (c := 3*factor M) (by positivity)).add (he.mul (c := 2*B) (by positivity))).dominated
  · apply (joint_measurable (s := s) hn h hl hq hv hd).aestronglyMeasurable.congr
    filter_upwards [hc] with t hx
    obtain ⟨ht,hw,ha,_,hg⟩ := hx
    exact (joint_eq hn h ht hg.eqn.smooth.continuous (hg.eqn.abs_le hn h hs hg.sup)
      hw.continuous ha.bounded).symm
  filter_upwards [hc] with t hx
  obtain ⟨ht,hw,ha,hw',hg⟩ := hx
  refine ⟨?_,joint_at ha hM hW hB hw' hg.eqn hg.sup hg.support hg.dom hg.budget⟩
  rw [joint_eq hn h ht hg.eqn.smooth.continuous (hg.eqn.abs_le hn h hs hg.sup)
    hw.continuous ha.bounded]
  exact jointDensity_nonneg ha

theorem log_transfer {T h₀ : ℝ} {k e : ℝ → ℝ} {q v g : ℝ → Amb n → ℝ}
    (hn : 0 < n) (h : SmoothPair ρ A) (hs : 0 < s) (hh : 0 < h₀)
    (hM : 0 ≤ M) (hW : ∀ᵐ x ∂weighted ρ, 0 ≤ W x) (hB : 0 ≤ B)
    (hq : Measurable (Function.uncurry q)) (hv : Measurable (Function.uncurry v))
    (hd : Measurable (Function.uncurry (fun r => gradS (v r))))
    (hk : Cost (logTime T) k K) (he : Cost (logTime T) e H)
    (hc : ∀ t ∈ Ioc 0 T, ∃ hw : ContDiff ℝ ∞ (q t),
      (∀ ht : 0 < h₀*t, ChargeAt hn h hw hs ht W M (k t)) ∧
      Window ρ (q t) (h₀*t) (fun _ => s*B) ∧ Marked ρ A s M (e t) W (v t) (g t)) :
    Cost (logTime T) (fun t => jointTransfer hn ρ A s (h₀*t) (q t) (v t))
      (3*factor M*((1+2*M)*K+H)+2*B*H) := by
  refine variable_transfer (g := g) hn h hs hM hW hB (measurable_const.mul measurable_id)
    hq hv hd hk he ?_
  have hm : ∀ᵐ t ∂logTime T, t ∈ Ioc 0 T :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hm] with t ht
  obtain ⟨hw,ha,hb,hg⟩ := hc t ht
  exact ⟨mul_pos hh ht.1,hw,ha _,hb,hg⟩

end YauGap.Transfer
