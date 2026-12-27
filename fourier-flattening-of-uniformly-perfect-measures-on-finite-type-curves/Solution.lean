module

public import Mathlib
public import R543.ActualConverseAllDims
public import R543.ActualAnalyticCorollary

@[expose] public section

namespace PalomarR543

open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace MeasureTheory
noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def FT {d : ℕ} (σ : Measure (Space d)) (ξ : Space d) : ℂ :=
  charFun σ (-(2 * Real.pi) • ξ)

def moment {d : ℕ} (σ : Measure (Space d)) (p : ℕ) (R : ℝ) : ℝ :=
  ∫ ξ in closedBall 0 R, ‖FT σ ξ‖ ^ p

def realMoment {d : ℕ} (σ : Measure (Space d)) (p R : ℝ) : ℝ :=
  ∫ ξ in closedBall 0 R, ‖FT σ ξ‖ ^ p

def UP {X : Type*} [MetricSpace X] [MeasurableSpace X] (σ : Measure X) (D β : ℝ) : Prop :=
  ∀ x : X, ∀ r > 0, ¬ σ.support ⊆ ball x (D*r) →
    σ (ball x r) ≤ ENNReal.ofReal β * σ (ball x (D*r))

def jet {d : ℕ} (γ : ℝ → Space d) (a b : ℝ) (j : ℕ) : ℝ → Space d :=
  iteratedDerivWithin j γ (Icc a b)

def finiteType {d : ℕ} (γ : ℝ → Space d) (a b : ℝ) (k : ℕ) : Prop :=
  a < b ∧ ContDiffOn ℝ k γ (Icc a b) ∧
  ∀ t ∈ Icc a b, Submodule.span ℝ (Set.range (fun i : Fin k => jet γ a b (i.val+1) t)) = ⊤

def convPower {G : Type*} [AddCommGroup G] [MeasurableSpace G] (μ : Measure G) : ℕ → Measure G
  | 0 => Measure.dirac 0
  | n+1 => convPower μ n ∗ μ

def groupWeight {d : ℕ} {ι : Type*} (S : Finset ι) (c : ι → ℝ)
    (ν : ι → Measure (Space d)) : Measure (Space d) :=
  ∑ i ∈ S, ENNReal.ofReal (c i) • ν i

def affinePush {d : ℕ} (ν : Measure (Space d)) (v : Space d)
    (A : Space d →L[ℝ] Space d) : Measure (Space d) :=
  ν.map (fun x => v + A x)

structure GroupData {d : ℕ} (μ : Measure (Space d)) (b : ℕ) (u a B D C c : ℝ) where
  good : Measure (Space d)
  error : Measure (Space d)
  goodFinite : IsFiniteMeasure good
  errorFinite : IsFiniteMeasure error
  decomposition : convPower μ b = good + error
  errorBound : error.real univ ≤ C * u^a
  n : ℕ
  weight : Fin n → ℝ
  weightNonneg : ∀ i, 0 ≤ weight i
  weightBound : ∑ i, weight i ≤ C * u^(-B)
  law : Fin n → Measure (Space d)
  lawProb : ∀ i, IsProbabilityMeasure (law i)
  linear : Fin n → (Space d →L[ℝ] Space d)
  shift : Fin n → Space d
  opBound : ∀ i, ‖linear i‖ ≤ C
  jacBound : ∀ i, c*u^D ≤ |LinearMap.det (linear i).toLinearMap|
  domination : good ≤ groupWeight Finset.univ weight
    (fun i => affinePush (law i) (shift i) (linear i))

def κ (ε B D : ℝ) (h : ℕ) : ℝ := ε / (2 * (1 + 2 * B * (h:ℝ) + D))

def copies (d h : ℕ) (a κ : ℝ) : ℕ := h + ⌈(d:ℝ)/(2*a*κ)⌉₊

def ahlforsOne {d : ℕ} (σ : Measure (Space d)) : Prop :=
  ∃ c > 0, ∃ C > 0, ∀ x ∈ σ.support, ∀ r > 0, r ≤ Metric.diam σ.support →
    c*r ≤ σ.real (ball x r) ∧ σ.real (ball x r) ≤ C*r

def flattening {d : ℕ} (σ : Measure (Space d)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p : ℝ, 1 ≤ p ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R → realMoment σ p R ≤ K*R^ε

def universalImageFlattening {d : ℕ} (γ : ℝ → Space d) (a b : ℝ) : Prop :=
  ∀ σ : Measure (Space d), IsProbabilityMeasure σ → σ.support ⊆ γ '' Icc a b →
    0 < Metric.diam σ.support → ∀ D β : ℝ, 1 < D → 0 < β → β < 1 →
      UP σ D β → flattening σ

set_option maxHeartbeats 10000000

private theorem convPower_eq {G:Type*} [AddCommGroup G] [MeasurableSpace G]
    (μ:Measure G)(n:ℕ) : convPower μ n=R543.Actual.measurePower μ n := by
  induction n with
  | zero=>rfl
  | succ n ih => rw [convPower,R543.Actual.measurePower,ih]

theorem theorem_1_1_image (n k:ℕ)(hd:2≤ n+1)(hk:n+1≤ k)
    {D β ε:ℝ}(hD:1< D)(hβ:0< β)(hβ1:β< 1)(hε:0< ε):
    ∃p:ℕ,0< p ∧ Even p ∧ ∀N:ℕ,∀γ:Fin N→ℝ→ Space (n+1),∀a b:Fin N→ℝ,
      (∀i,finiteType (γ i) (a i) (b i) k)→
      ∀σ:Measure (Space (n+1)),IsProbabilityMeasure σ→ σ.support⊆⋃i,γ i '' Icc (a i) (b i)→
      ∀dstar>0,dstar≤ Metric.diam σ.support→ UP σ D β→
      ∃C≥ 0,∀R≥ 1,moment σ p R≤ C*R^ε := by
  exact R543.Actual.actual_finite_type_image_flattening n k hd (hd.trans hk) hD hβ hβ1 hε

theorem theorem_1_1_parameter (n k:ℕ)(hd:2≤ n+1)(hk:n+1≤ k)
    {D β ε:ℝ}(hD:1< D)(hβ:0< β)(hβ1:β< 1)(hε:0< ε):
    ∃p:ℕ,0< p ∧ Even p ∧ ∀γ:ℝ→ Space (n+1),∀a b:ℝ,finiteType γ a b k→
      ∀μ:Measure ℝ,IsProbabilityMeasure μ→ μ.support⊆Icc a b→
      ∀dstar>0,dstar ≤ Metric.diam μ.support→ UP μ D β→
      ∃K:ℝ,0 ≤ K ∧ ∀R≥ 1,moment (μ.map γ) p R ≤ K*R^ε := by
  exact R543.Actual.actual_finite_type_parameter_flattening n k (hd.trans hk) hD hβ hβ1 hε

theorem corollary_1_2 (n:ℕ)(hd:2≤ n+1)(γ:ℝ→ Space (n+1)){a b:ℝ}{U:Set ℝ}
    (hab:a< b)(hU:IsOpen U)(hConn:IsPreconnected U)(hSub:Icc a b⊆U)
    (hγ:AnalyticOnNhd ℝ γ U)(hNotFlat:∀θ:Space (n+1),‖θ‖=1→∀c:ℝ,∃t∈U,⟪θ,γ t⟫≠c):
    ∃k:ℕ,2≤ k ∧ finiteType γ a b k ∧
    ∀D β ε:ℝ,1< D→0< β→ β< 1→0< ε→
      ∃p:ℕ,0< p ∧ Even p ∧
        (∀σ:Measure (Space (n+1)),IsProbabilityMeasure σ→ σ.support⊆γ '' Icc a b→
          ∀dstar>0,dstar≤ Metric.diam σ.support→ UP σ D β→
          ∃C≥ 0,∀R≥ 1,moment σ p R≤ C*R^ε) ∧
        (∀μ:Measure ℝ,IsProbabilityMeasure μ→ μ.support⊆Icc a b→
          ∀dstar>0,dstar≤ Metric.diam μ.support→ UP μ D β→
          ∃C≥ 0,∀R≥ 1,moment (μ.map γ) p R≤ C*R^ε) := by
  exact R543.Actual.actual_analytic_curve_flattening n hd γ hab hU hConn hSub hγ hNotFlat

theorem proposition_grouped {d:ℕ}(μ:Measure (Space d))[IsFiniteMeasure μ]
    (hm:μ univ≤ 1){b:ℕ}(hb:0< b){a B D C c u₀:ℝ}
    (ha:0< a)(hB:0≤ B)(hD:0≤ D)(hC:1≤ C)(hc:0< c)(hu₀:0< u₀)
    (F:∀u:ℝ,u∈Ioo 0 u₀→ GroupData μ b u a B D C c)
    (hUniform:∀η:ℝ,0< η→∃h:ℕ,0< h ∧ ∃Q:ℝ,0≤ Q ∧
      ∀u (hu:u∈Ioo 0 u₀) (i:Fin (F u hu).n) r,1≤ r→
        moment ((F u hu).law i) (2*h) r≤ Q*r^η)
    {ε:ℝ}(hε:0< ε)(hε1:ε< 1):
    ∃h:ℕ,0< h ∧ (∃Q:ℝ,0≤ Q ∧ ∀u (hu:u∈Ioo 0 u₀) (i:Fin (F u hu).n) r,1≤ r→
      moment ((F u hu).law i) (2*h) r≤ Q*r^(ε/2)) ∧
    ∃K:ℝ,0≤ K ∧ ∀R≥1,moment μ (2*b*copies d h a (κ ε B D h)) R≤ K*R^ε := by
  let F' (u:ℝ) (hu:u∈Ioo 0 u₀) : R543.Actual.ActualGroupAt μ b u a B D C c :=
    { G := (F u hu).good
      E := (F u hu).error
      Gfinite := (F u hu).goodFinite
      Efinite := (F u hu).errorFinite
      split := by simpa [convPower_eq] using (F u hu).decomposition
      errorMass := (F u hu).errorBound
      n := (F u hu).n
      coeff := (F u hu).weight
      nonneg := (F u hu).weightNonneg
      coeffBound := (F u hu).weightBound
      ν := (F u hu).law
      prob := (F u hu).lawProb
      A := (F u hu).linear
      v := (F u hu).shift
      normBound := (F u hu).opBound
      detBound := (F u hu).jacBound
      domination := (F u hu).domination }
  exact R543.Actual.actual_grouped_convolution_principle μ hm hb ha hB hD hC hc hu₀ F' hUniform hε hε1

theorem theorem_converse (n:ℕ)(γ:ℝ→ Space (n+1)){a b:ℝ}
    (hab:a< b)(hγ:∀j:ℕ,ContDiffOn ℝ j γ (Icc a b))
    (hMotion:∀t∈Icc a b,∃j:ℕ,jet γ a b (j+1) t≠0):
    universalImageFlattening γ a b ↔
      ∀t∈Icc a b,Submodule.span ℝ (Set.range (fun j:ℕ=>jet γ a b (j+1) t))=⊤ := by
  exact R543.Actual.actual_smooth_curve_flattening_iff_all_dims n γ hab hγ hMotion

theorem theorem_converse_counterexample {n:ℕ}(γ:ℝ→ Space (n+1)){a b t₀:ℝ}(hab:a< b)
    (hγ:∀j:ℕ,ContDiffOn ℝ j γ (Icc a b))(ht₀:t₀∈Icc a b)
    (hMotion:∃j:ℕ,jet γ a b (j+1) t₀≠0)
    (hFail:Submodule.span ℝ (Set.range (fun j:ℕ=>jet γ a b (j+1) t₀))≠⊤):
    ∃σ:Measure (Space (n+1)),IsProbabilityMeasure σ ∧ σ.support⊆γ '' Icc a b ∧
      0< Metric.diam σ.support ∧ ahlforsOne σ ∧ UP σ 16 (1/2) ∧
      ∀ε:ℝ,0< ε→ ε< 1→∀p≥ 1,¬∃K≥ 0,∀R≥ 1,realMoment σ p R≤ K*R^ε := by
  exact R543.Actual.actual_nonflattening_smooth_arc γ hab hγ ht₀ hMotion hFail

theorem theorem_common_order (n:ℕ)(γ:ℝ→ Space (n+1)){a b:ℝ}
    (hab:a< b)(hγ:∀j:ℕ,ContDiffOn ℝ j γ (Icc a b))
    (hMotion:∀t∈Icc a b,∃j:ℕ,jet γ a b (j+1) t≠0):
    universalImageFlattening γ a b ↔ ∃k:ℕ,2≤ k ∧ finiteType γ a b k := by
  exact R543.Actual.actual_smooth_curve_common_order_iff n γ hab hγ hMotion

end
end PalomarR543
