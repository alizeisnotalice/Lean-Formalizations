module

public import Gap.Moving.IntrinsicHeatDerivative
public import Gap.Moving.IntrinsicMarkov
public import Gap.Moving.IntrinsicHeatAverage

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace Set
open scoped ContDiff InnerProductSpace NNReal Topology

namespace YauGap.Moving

open YauGap.Selection.Compact YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

scoped instance instOrderedRealLp2 {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    IsOrderedModule ℝ (Lp ℝ 2 μ) := by
  apply IsOrderedModule.of_smul_nonneg
  intro c hc f hf
  rw [← Lp.coeFn_nonneg] at hf ⊢
  filter_upwards [Lp.coeFn_smul c f, hf] with x hx hfx
  rw [hx]
  exact mul_nonneg hc hfx

/-- The auxiliary heat is the actual intrinsic resolvent followed by the
heat at the paper's time shift. It is applied to the absolute value of q. -/
def intrinsicAuxiliaryGraph (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {θ : ℝ} (hθ : 0 < θ) (f : Lp ℝ 2 (weighted ρ)) (l : ℝ) : RoundDomain n :=
  intrinsicGraphEvolution hn p h (θ - 2*l).toNNReal ((intrinsicEulerShift hn p h hθ).symm f)

theorem intrinsicAuxiliaryGraph_value (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {θ : ℝ} (hθ : 0 < θ) (f : Lp ℝ 2 (weighted ρ)) (l : ℝ) :
    weightedH2Value p (intrinsicAuxiliaryGraph hn p h hθ f l) =
      intrinsicHeatFlow hn p h (θ - 2*l).toNNReal (intrinsicEulerStep hn p h hθ f) := by
  rw [intrinsicAuxiliaryGraph, value_intrinsicGraphEvolution]
  rfl

theorem intrinsicAuxiliaryGraph_response (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {θ : ℝ} (hθ : 0 < θ) (f : Lp ℝ 2 (weighted ρ)) (l : ℝ) :
    let u := intrinsicAuxiliaryGraph hn p h hθ f l
    weightedH2Value p u + θ • weightedH2L p A h.2.1.continuous u =
      intrinsicHeatFlow hn p h (θ - 2*l).toNNReal f := by
  let q := (intrinsicEulerShift hn p h hθ).symm f
  have he := (intrinsicEulerShift hn p h hθ).apply_symm_apply f
  rw [intrinsicEulerShift_apply] at he
  dsimp only
  rw [intrinsicAuxiliaryGraph, value_intrinsicGraphEvolution, intrinsicGraphEvolution_L_comm,
    ← map_smul, ← map_add]
  exact congrArg (intrinsicHeatFlow hn p h (θ - 2*l).toNNReal) he

theorem intrinsicAuxiliaryGraph_hasDerivAt (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {θ : ℝ} (hθ : 0 < θ) (f : Lp ℝ 2 (weighted ρ)) {l : ℝ}
    (hl : 0 < θ - 2*l) :
    HasDerivAt (fun x => weightedH2Value p (intrinsicAuxiliaryGraph hn p h hθ f x))
      ((2 : ℝ) • weightedH2L p A h.2.1.continuous (intrinsicAuxiliaryGraph hn p h hθ f l)) l := by
  let q := (intrinsicEulerShift hn p h hθ).symm f
  have hlin : HasDerivAt (fun x : ℝ => θ - 2*x) (-2) l := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id l).const_mul (2 : ℝ)).const_sub θ)
  have hd := (intrinsicHeatFlow_hasDerivAt_graph hn p h q hl).scomp l hlin
  have he : (-2 : ℝ) • (-intrinsicHeatFlow hn p h (θ-2*l).toNNReal
      (weightedH2L p A h.2.1.continuous q)) =
      (2 : ℝ) • intrinsicHeatFlow hn p h (θ-2*l).toNNReal
        (weightedH2L p A h.2.1.continuous q) := by rw [neg_smul, smul_neg, neg_neg]
  rw [he] at hd
  have hcomp : (fun x => weightedH2Value p (intrinsicAuxiliaryGraph hn p h hθ f x)) =
      (fun r : ℝ => intrinsicHeatFlow hn p h r.toNNReal (weightedH2Value p q)) ∘
        (fun x : ℝ => θ - 2*x) := by
    funext x
    rw [intrinsicAuxiliaryGraph, value_intrinsicGraphEvolution]
    rfl
  rw [hcomp]
  change HasDerivAt _ ((2 : ℝ) • weightedH2L p A h.2.1.continuous
    (intrinsicGraphEvolution hn p h (θ - 2*l).toNNReal q)) l
  rw [intrinsicGraphEvolution_L_comm]
  exact hd

theorem intrinsicAuxiliaryGraph_nonneg (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {θ : ℝ} (hθ : 0 < θ) {f : Lp ℝ 2 (weighted ρ)} (hf : 0 ≤ f) (l : ℝ) :
    0 ≤ weightedH2Value p (intrinsicAuxiliaryGraph hn p h hθ f l) := by
  rw [intrinsicAuxiliaryGraph_value]
  apply intrinsicHeatFlow_nonneg hn p h
  simpa only [map_zero] using intrinsicEulerStep_monotone hn p h hθ hf

theorem intrinsicAuxiliaryGraph_L_lower (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {θ : ℝ} (hθ : 0 < θ) {f : Lp ℝ 2 (weighted ρ)} (hf : 0 ≤ f) (l : ℝ) :
    let u := intrinsicAuxiliaryGraph hn p h hθ f l
    (-(θ⁻¹ • weightedH2Value p u) ≤ weightedH2L p A h.2.1.continuous u) := by
  dsimp only
  let u := intrinsicAuxiliaryGraph hn p h hθ f l
  have he := intrinsicAuxiliaryGraph_response hn p h hθ f l
  have hc := congrArg (θ⁻¹ • ·) he
  rw [smul_add, inv_smul_smul₀ hθ.ne'] at hc
  change -(θ⁻¹ • weightedH2Value p u) ≤ weightedH2L p A h.2.1.continuous u
  rw [neg_le_iff_add_nonneg', hc]
  apply smul_nonneg (inv_nonneg.mpr hθ.le)
  exact intrinsicHeatFlow_nonneg hn p h _ hf

/-- Auxiliary heat retains any real upper bound of its source. -/
theorem intrinsicAuxiliaryGraph_le_const (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {θ : ℝ} (hθ : 0 < θ) {f : Lp ℝ 2 (weighted ρ)}
    (l M : ℝ) (hf : ∀ᵐ x ∂weighted ρ, f x ≤ M) :
    ∀ᵐ x ∂weighted ρ, weightedH2Value p (intrinsicAuxiliaryGraph hn p h hθ f l) x ≤ M := by
  let u := smoothRoundH2 (round n) (round_support n) (fun _ : Amb n => M) contDiff_const
  let m := weightedH2Value p u
  have hm : m =ᵐ[weighted ρ] fun _ => M := weightedH2Value_smooth_ae p
    (contDiff_const (c := M) : ContDiff ℝ ∞ (fun _ : Amb n => M))
  have hfm : f ≤ m := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [hf,hm] with x hfx hmx
    exact hfx.trans_eq hmx.symm
  have hEuler : intrinsicEulerStep hn p h hθ f ≤ m := by
    have he := intrinsicEulerStep_monotone hn p h hθ hfm
    rwa [intrinsicEulerStep_fixes_constants hn p h hθ M] at he
  have hHeat := intrinsicHeatFlow_monotone hn p h (θ-2*l).toNNReal hEuler
  rw [intrinsicHeatFlow_fixes_constants hn p h (θ-2*l).toNNReal M,
    ← intrinsicAuxiliaryGraph_value hn p h hθ f l] at hHeat
  filter_upwards [(Lp.coeFn_le _ _).mpr hHeat, hm] with x hx hmx
  exact hx.trans_eq hmx

end YauGap.Moving
