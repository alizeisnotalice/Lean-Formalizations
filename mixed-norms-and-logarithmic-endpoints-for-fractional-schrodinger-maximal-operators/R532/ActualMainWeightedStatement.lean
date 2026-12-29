module
public import R532.ActualMainWeakDistribution
public import R532.ActualMainMixedLiteral
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform
open scoped Classical ENNReal NNReal Topology ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

/-- The original literal, unweighted evolution of the initial function,
over the full compact real-time interval. -/
def actualPaperMaximal (α:ℝ)(f:GlideSchwartz)(x:ℝ):ℝ≥0∞:=
  ⨆t:↥{t:ℝ | |t|≤1},ENNReal.ofReal ‖glideObserve α t.val f x‖

/-- Exact original weighted Schwartz statement in physical variables. -/
def actualPaperWeightedStrong (α s γ κ τ:ℝ)(p q:ℝ≥0∞)(U:Set ℝ):Prop:=
  ∃C:ℝ,0<C∧∀f:GlideSchwartz,
    eLpNorm (actualPaperMaximal α f) q (volume.restrict U)≤
      ENNReal.ofReal C*eLpNorm (mainPaperWeight s γ κ τ f) p volume

def actualPaperWeightedDistribution (α s γ κ τ:ℝ)(p q:ℝ≥0∞)(U:Set ℝ):Prop:=
  ∃C:ℝ,0<C∧∀f:GlideSchwartz,∀a>0,
    volume {x∈U | ENNReal.ofReal a<actualPaperMaximal α f x}≤
      (ENNReal.ofReal C*eLpNorm (mainPaperWeight s γ κ τ f) p volume/ENNReal.ofReal a)^q.toReal

theorem actualPaperWeight_inverse_left (s γ κ τ:ℝ)(f:GlideSchwartz):
    mainPaperWeight (-s) (-γ) (-κ) (-τ) (mainPaperWeight s γ κ τ f)=f:=by
  rw [mainPaperWeight_add,neg_add_cancel,neg_add_cancel,neg_add_cancel,neg_add_cancel,mainPaperWeight_zero]

theorem actualPaperWeight_inverse_right (s γ κ τ:ℝ)(f:GlideSchwartz):
    mainPaperWeight s γ κ τ (mainPaperWeight (-s) (-γ) (-κ) (-τ) f)=f:=by
  rw [mainPaperWeight_add,add_neg_cancel,add_neg_cancel,add_neg_cancel,add_neg_cancel,mainPaperWeight_zero]

theorem actualPaperMaximal_weighted_eq {α:ℝ}(hα:0<α)(s γ κ τ:ℝ)(g:GlideSchwartz):
    actualPaperMaximal α (mainPaperWeight (-s) (-γ) (-κ) (-τ) g)=
      actualEndpointMaximal α s γ κ τ g:=by
  funext x
  rw [actualMain_real_time_sup hα s γ κ τ x g]
  unfold actualPaperMaximal
  simp_rw [mainPaperWeight_observe]

theorem actualPaperWeightedStrong_iff {α:ℝ}(hα:0<α)(s γ κ τ:ℝ)(p q:ℝ≥0∞)(U:Set ℝ):
    actualPaperWeightedStrong α s γ κ τ p q U↔mainPaperStrongBound α s γ κ τ p q U:=by
  constructor
  · rintro ⟨C,hC,H⟩
    refine ⟨C,hC,fun g=>?_⟩
    have B:=H (mainPaperWeight (-s) (-γ) (-κ) (-τ) g)
    rwa [actualPaperMaximal_weighted_eq hα,actualPaperWeight_inverse_right] at B
  · rintro ⟨C,hC,H⟩
    refine ⟨C,hC,fun f=>?_⟩
    have B:=H (mainPaperWeight s γ κ τ f)
    rw [←actualPaperMaximal_weighted_eq hα,actualPaperWeight_inverse_left] at B
    exact B

theorem actualPaperWeightedDistribution_iff {α:ℝ}(hα:0<α)(s γ κ τ:ℝ)(p q:ℝ≥0∞)(U:Set ℝ)
    (hq:1≤ q)(hqt:q≠⊤)(hU:MeasurableSet U):
    actualPaperWeightedDistribution α s γ κ τ p q U↔actualMixedWeakBound α s γ κ τ p q U:=by
  rw [actualMain_weak_distribution_iff hα hq hqt hU]
  constructor
  · rintro ⟨C,hC,H⟩
    refine ⟨C,hC,fun g a ha=>?_⟩
    have B:=H (mainPaperWeight (-s) (-γ) (-κ) (-τ) g) a ha
    rwa [actualPaperMaximal_weighted_eq hα,actualPaperWeight_inverse_right] at B
  · rintro ⟨C,hC,H⟩
    refine ⟨C,hC,fun f a ha=>?_⟩
    have B:=H (mainPaperWeight s γ κ τ f) a ha
    rw [←actualPaperMaximal_weighted_eq hα,actualPaperWeight_inverse_left] at B
    exact B

/-- Every strict local lower-power obstruction survives arbitrary fixed
iterated-log weights. We use genuine positive-order smoothing to move
strictly between the failed order and the original pure-power boundary. -/
theorem actualMain_local_below_necessity_all_logs {α s γ κ τ:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hq:1≤ q)(hqp:q<p){U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty)
    (H:actualMixedWeakBound α s γ κ τ p q U):
    (3<q→α*(1/2-(1/q).toReal)≤ s)∧
    (q≤3→p<3→α/2*(1/p).toReal≤ s)∧(q≤3→3≤ p→α/6≤ s):=by
  have hp:1≤ p:=hq.trans hqp.le
  have hPure(r:ℝ)(hr:s<r):actualMixedWeakBound α r 0 0 0 p q U:=
    mainPaperWeakBound_transfer hr hp H
  refine ⟨fun hq3=>?_,fun hq3 hp3=>?_,fun hq3 hp3=>?_⟩
  · by_contra! hs
    let r:=(s+α*(1/2-(1/q).toReal))/2
    have hr:s<r:=by unfold r;linarith
    have B:=actualMixed_q_lt_p_local_all_necessary hα hα1 hq hqp hU hne (hPure r hr)
    have h:=B.1 hq3
    unfold r at h
    linarith
  · by_contra! hs
    let r:=(s+α/2*(1/p).toReal)/2
    have hr:s<r:=by unfold r;linarith
    have B:=actualMixed_q_lt_p_local_all_necessary hα hα1 hq hqp hU hne (hPure r hr)
    have h:=B.2.1 hq3 hp3
    unfold r at h
    linarith
  · by_contra! hs
    let r:=(s+α/6)/2
    have hr:s<r:=by unfold r;linarith
    have B:=actualMixed_q_lt_p_local_all_necessary hα hα1 hq hqp hU hne (hPure r hr)
    have h:=B.2.2 hq3 hp3
    unfold r at h
    linarith

end
end R532
