module
public import Gap.Geometry.Proposition83
public import Gap.Paper.CommonMovingScope
public import Gap.Geometry.CommonPositiveM5
public import Gap.Geometry.CommonM5Mass

@[expose] public noncomputable section

namespace YauGap.Paper
section
open Filter MeasureTheory Set InnerProductSpace YauGap.Geometry YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint YauGap.Comparison YauGap.Transport
open scoped ContDiff Topology InnerProductSpace ENNReal
variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/- Original numbered environment 8.3: common_moving_trace; actual original source declaration YauGap.Paper.proposition_8_3. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_3_common_moving_trace.{u} {c C M₀ : ℝ} (hc : 0 < c) (hcc : c ≤ C) (hM₀ : 0 ≤ M₀) :
    ∃ (D : ℝ → ℝ → ℝ → ℝ) (A₀ : ℝ), 0 < A₀ ∧ (∀ ε b M, 0 ≤ D ε b M) ∧
      (∀ {ι : Type u} {n : ℕ} (hn : 0 < n) (_hn₂ : 2 ≤ n)
      {ρ : Amb n → ℝ} {A : Amb n → End n}
      {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ}
      (X : CommonPhysicalSources hn p pair s ι), 0 < s →
      (∀ i ∈ X.indices, X.c i ≤ 1) →
      (∀ i ∈ X.indices, (X.component i).ε ≤ 1) →
      (∀ i ∈ X.indices, 0 < (X.component i).b) →
      (∀ i ∈ X.indices, weightedH2Value p (X.component i).q ≠ 0) →
      (∀ i ∈ X.indices, ∀ᵐ x ∂weighted ρ, |weightedH2X p pair.1.continuous s (X.component i).q x| ≤ (X.component i).M) →
      ∀ (y : ι → RoundDomain n),
      (∀ i ∈ X.indices, weightedH2Value p (X.component i).q = weightedH2X p pair.1.continuous s (y i)) →
      ∀ K : ι → ℝ,
      (∀ i ∈ X.indices, ‖weightedH2Value p (X.component i).q‖^2 ≤ K i) →
      (∀ i ∈ X.indices, (∫ x,⟪A x (roundH2Gradient (X.component i).u x),
        roundH2Gradient (X.component i).u x⟫_ℝ ∂weighted ρ) ≤ 9*K i) →
      (∀ i ∈ X.indices, ⟪weightedH2Value p (y i),weightedH2L p A pair.2.1.continuous (y i)⟫_ℝ+
        ⟪weightedH2Value p (X.component i).q,weightedH2L p A pair.2.1.continuous (X.component i).q⟫_ℝ ≤ K i) →
      (∀ i ∈ X.indices, s*‖roundH2Gradient (y i)‖^2 ≤ K i) →
      (∀ᵐ x ∂round n, X.weight x ≤ M₀) →
      ∀ K₀ : ℝ,
      let H i := D (X.component i).ε (X.component i).b (X.component i).M
      (∑ i ∈ X.indices,X.c i*(H i*K i)) ≤ K₀ →
      (∑ i ∈ X.indices,Real.sqrt (X.c i)*H i*Real.sqrt (K i)) ≤ Real.sqrt K₀ →
      ∃ T₀ > 0, ∀ T, 0 < T → T ≤ T₀ → CommonMovingTraceBounds X c C T K₀ A₀) := by
  first
  | exact YauGap.Paper.proposition_8_3
  | apply YauGap.Paper.proposition_8_3 <;> assumption
end
end YauGap.Paper

namespace YauGap.Paper
section
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat Transport Comparison Recovery
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {ι:Type*}(X:CommonPhysicalSources hn p pair s ι){c C T K A₀:ℝ}

/- Original numbered environment 8.3: common_zero_component_pruning; actual original source declaration YauGap.Paper.common_moving_trace_bounds_pruneZero. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_3_common_zero_component_pruning (hs:0≤s):
    CommonMovingTraceBounds X.pruneZero c C T K A₀ ↔ CommonMovingTraceBounds X c C T K A₀ := by
  first
  | exact YauGap.Paper.common_moving_trace_bounds_pruneZero
  | apply YauGap.Paper.common_moving_trace_bounds_pruneZero <;> assumption
end
end YauGap.Paper

namespace YauGap.Paper
section
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat Transport Comparison Recovery
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {ι:Type*}(X:CommonPhysicalSources hn p pair s ι){c C T K A₀:ℝ}

/- Original numbered environment 8.3: common_outer_list; actual original source declaration YauGap.Paper.common_moving_trace_bounds_outer_list. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_3_common_outer_list {κ:Type*}(I:Finset κ)
    (Y:κ→CommonPhysicalSources hn p pair s ι)(m B:κ→ℝ)
    (hm:∀i∈I,0≤m i)(hB:∀i∈I,0≤B i)(hA:0≤A₀)
    (H:∀i∈I,CommonMovingTraceBounds (Y i) c C T (B i) A₀):
    let grad i:=∫⁻t,∫⁻x in centralBand c C s (Y i).scale t,
      ENNReal.ofReal (commonNormalizedScaleStressEnergy (Y i) t x)∂(Y i).law∂logTime T
    let vol i:=∫⁻t,ENNReal.ofReal (s/t)*(round n) (centralBand c C s (Y i).scale t)∂logTime T
    (∑i∈I,ENNReal.ofReal (m i)*grad i)≤ENNReal.ofReal (A₀*(∑i∈I,m i*B i)) ∧
      (∑i∈I,ENNReal.ofReal (m i)*vol i)≤ENNReal.ofReal (A₀*(∑i∈I,m i*B i)) := by
  first
  | exact YauGap.Paper.common_moving_trace_bounds_outer_list
  | apply YauGap.Paper.common_moving_trace_bounds_outer_list <;> assumption
end
end YauGap.Paper

namespace YauGap.Geometry
section
open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Endpoint
  YauGap.Moving YauGap.Transport
open scoped ContDiff Topology InnerProductSpace
variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/- Original numbered environment 8.3: common_fixed_fourth_m5; actual original source declaration YauGap.Geometry.actual_common_fixed_fourth_M5. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_3_common_fixed_fourth_m5 (X : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {t : ℝ} (ht : t ∈ Ioc 0 X.U) :
    (∀ᵐ x ∂weighted ρ, commonStressSource X x ≤ X.weight x/(400*t)+
      t^3*commonFixedFourth X x-(3/4)*commonRelativeStrain X x) ∧
    (∀ᵐ x ∂weighted ρ, t^4*commonFixedFourth X x ≤ X.correction t x) := by
  first
  | exact YauGap.Geometry.actual_common_fixed_fourth_M5
  | apply YauGap.Geometry.actual_common_fixed_fourth_M5 <;> assumption
end
end YauGap.Geometry

namespace YauGap.Geometry
section
open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Endpoint
  YauGap.Moving YauGap.Transport
open scoped ContDiff Topology InnerProductSpace
variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/- Original numbered environment 8.3: common_positive_mass_m5; actual original source declaration YauGap.Geometry.actual_common_positive_M5_mass. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_3_common_positive_mass_m5 (X : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) (K : ι → ℝ)
    (hK : ∀ i ∈ X.indices, ‖weightedH2Value p (X.component i).q‖^2 ≤ K i)
    (hE : ∀ i ∈ X.indices, (∫ x,⟪A x (roundH2Gradient (X.component i).u x),
      roundH2Gradient (X.component i).u x⟫_ℝ ∂weighted ρ) ≤ 9*K i)
    {K₀ : ℝ} (hSum : (∑ i ∈ X.indices,X.c i*(commonM5MassCoeff (X.component i).ε (X.component i).M*K i)) ≤ K₀) :
    ((∫ x,commonFisherBase X x ∂weighted ρ)+(∫ x,|commonStressSource X x| ∂weighted ρ)) ≤ K₀ ∧
    (∀ t ∈ Ioc 0 X.U, (∫ x,X.correction t x ∂weighted ρ) ≤ K₀*t^4) := by
  first
  | exact YauGap.Geometry.actual_common_positive_M5_mass
  | apply YauGap.Geometry.actual_common_positive_M5_mass <;> assumption
end
end YauGap.Geometry

