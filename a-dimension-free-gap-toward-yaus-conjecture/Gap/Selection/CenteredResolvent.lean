module

public import Gap.Selection.WeightedResolvent
public import Gap.Selection.RoundGraphPoincare
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

@[expose] public noncomputable section

open Filter MeasureTheory InnerProductSpace Set
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def centeredWeighted (ρ : Amb n → ℝ) [IsFiniteMeasure (weighted ρ)] :
    Submodule ℝ (Lp ℝ 2 (weighted ρ)) :=
  (ℝ ∙ lpOne (weighted ρ))ᗮ

instance [IsFiniteMeasure (weighted ρ)] : CompleteSpace (centeredWeighted ρ) := by
  unfold centeredWeighted
  infer_instance

theorem centeredWeighted_iff [IsFiniteMeasure (weighted ρ)] (f : Lp ℝ 2 (weighted ρ)) :
    f ∈ centeredWeighted ρ ↔ lpMean (weighted ρ) f = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

/-- The smooth constant-one representative in the physical round graph. -/
def oneGraph (n : ℕ) : RoundDomain n :=
  smoothRoundH2 (round n) (round_support n) (fun _ => (1 : ℝ)) contDiff_const

theorem weightedValue_oneGraph (p : RoundDensityBounds ρ) [IsFiniteMeasure (weighted ρ)] :
    weightedH2Value p (oneGraph n) = lpOne (weighted ρ) := by
  apply Lp.ext
  exact (weightedH2Value_smooth_ae p contDiff_const).trans (lpOne_ae (weighted ρ)).symm

theorem weightedX_oneGraph (p : RoundDensityBounds ρ) (hρ : Continuous ρ) (s : ℝ) :
    weightedH2X p hρ s (oneGraph n) = 0 := by
  apply Lp.ext
  have hX := weightedH2X_smooth_ae p hρ s (f := fun _ => (1 : ℝ)) contDiff_const
  filter_upwards [hX, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := weighted ρ)] with x hx h₀
  change weightedH2X p hρ s (oneGraph n) x = _
  rw [show weightedH2X p hρ s (oneGraph n) x = Xop s ρ (fun _ => 1) x from hx, h₀]
  have hz : gradS (fun _ : Amb n => (1 : ℝ)) = fun _ => 0 := by
    funext y
    simp [gradS, gradient]
  rw [Xop,lapS,divS,covD,hz]
  simp

theorem weighted_resolvent_one (hn : 0 < n) (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) {s : ℝ} (hs : 0 < s) [IsFiniteMeasure (weighted ρ)] :
    weightedPhysicalResolvent hn p hPair.1.continuous hs (lpOne (weighted ρ)) =
      lpOne (weighted ρ) := by
  let T := weightedGraphShift hn p hPair.1.continuous hs
  have hGraph : T (oneGraph n) = lpOne (weighted ρ) := by
    rw [weightedGraphShift_apply, weightedValue_oneGraph, weightedX_oneGraph, add_zero]
  have hInv : T.symm (lpOne (weighted ρ)) = oneGraph n := by
    rw [← hGraph, T.symm_apply_apply]
  change weightedH2Value p (T.symm (lpOne (weighted ρ))) = _
  rw [hInv, weightedValue_oneGraph]

theorem weighted_resolvent_preserves_center (hn : 0 < n) (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) {s : ℝ} (hs : 0 < s) [IsFiniteMeasure (weighted ρ)]
    {f : Lp ℝ 2 (weighted ρ)} (hf : f ∈ centeredWeighted ρ) :
    weightedPhysicalResolvent hn p hPair.1.continuous hs f ∈ centeredWeighted ρ := by
  rw [centeredWeighted_iff] at hf ⊢
  change ⟪lpOne (weighted ρ), weightedPhysicalResolvent hn p hPair.1.continuous hs f⟫_ℝ = 0
  have hSym := weighted_resolvent_symmetric hn hPair p hs (lpOne (weighted ρ)) f
  calc
    _ = ⟪weightedPhysicalResolvent hn p hPair.1.continuous hs (lpOne (weighted ρ)),f⟫_ℝ := hSym.symm
    _ = _ := by rw [weighted_resolvent_one hn hPair p hs]; exact hf

/-- The true resolvent restricted to the globally centered Hilbert space. -/
def centeredWeightedResolvent (hn : 0 < n) (hPair : SmoothPair ρ A) (p : RoundDensityBounds ρ)
    {s : ℝ} (hs : 0 < s) [IsFiniteMeasure (weighted ρ)] :
    centeredWeighted ρ →L[ℝ] centeredWeighted ρ :=
  (weightedPhysicalResolvent hn p hPair.1.continuous hs).restrict
    (fun _ hf => weighted_resolvent_preserves_center hn hPair p hs hf)

theorem centered_resolvent_compact (hn : 0 < n) (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) {s : ℝ} (hs : 0 < s) [IsFiniteMeasure (weighted ρ)] :
    IsCompactOperator (centeredWeightedResolvent hn hPair p hs) :=
  (compact_weightedPhysicalResolvent hn p hPair.1.continuous hs).restrict'
    (fun _ hf => weighted_resolvent_preserves_center hn hPair p hs hf)

private theorem volumeToWeighted_one (p : RoundDensityBounds ρ) [IsFiniteMeasure (weighted ρ)] :
    p.volumeToWeighted (lpOne (round n)) = lpOne (weighted ρ) := by
  apply Lp.ext
  have h : lpOne (round n) =ᵐ[weighted ρ] fun _ => (1 : ℝ) :=
    (Measure.absolutelyContinuous_of_le_smul p.weighted_le) (lpOne_ae (round n))
  exact (p.volumeToWeighted_ae (lpOne (round n))).trans (h.trans (lpOne_ae (weighted ρ)).symm)

theorem weighted_graph_gradient_zero (hn : 0 < n) (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) (u : RoundDomain n) (hG : roundH2Gradient u = 0)
    [IsFiniteMeasure (weighted ρ)] (hCenter : weightedH2Value p u ∈ centeredWeighted ρ) :
    weightedH2Value p u = 0 := by
  have : IsProbabilityMeasure (weighted ρ) := hPair.2.2.1.1
  let c := lpMean (round n) (roundH2Value u)
  obtain ⟨C,_,hP⟩ := round_graph_poincare hn
  have hZero : roundH2Value u - c • lpOne (round n) = 0 := by
    have h := hP u
    rw [hG,norm_zero,zero_pow (by decide),mul_zero] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
  have hValue : weightedH2Value p u = c • lpOne (weighted ρ) := by
    change p.volumeToWeighted (roundH2Value u) = _
    rw [sub_eq_zero.mp hZero,map_smul,volumeToWeighted_one]
  rw [centeredWeighted_iff,hValue,map_smul,lpMean_one,smul_eq_mul,mul_one] at hCenter
  rw [hValue,hCenter,zero_smul]

/-- A graph Laplacian has zero mean for the same probability that weights
the resolvent, including after taking the graph closure. -/
theorem weighted_graph_X_centered (hn : 0 < n) (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) (s : ℝ) (u : RoundDomain n) [IsFiniteMeasure (weighted ρ)] :
    weightedH2X p hPair.1.continuous s u ∈ centeredWeighted ρ := by
  have hGrad : roundH2Gradient (oneGraph n) = 0 := by
    apply Lp.ext
    have h := (memLp_roundSupport (round_support n)
      (contDiff_roundGrad (n := n) (f := fun _ => (1 : ℝ)) contDiff_const).continuous).coeFn_toLp
    have h' : roundH2Gradient (oneGraph n) =ᵐ[round n] gradS (fun _ => 1) := h
    filter_upwards [h', Lp.coeFn_zero (E := Amb n) (p := 2) (μ := round n)] with x hx h₀
    change roundH2Gradient (oneGraph n) x = _
    rw [hx,h₀]
    simp [gradS,gradient]
  rw [centeredWeighted_iff]
  change ⟪lpOne (weighted ρ), weightedH2X p hPair.1.continuous s u⟫_ℝ = 0
  rw [← weightedValue_oneGraph p, weighted_graph_green hn hPair p s (oneGraph n) u,
    hGrad, inner_zero_left, mul_zero]

/-- A positive shift has no fixed vector on the centered space; the
constant mode was removed by the actual weighted mean. -/
theorem centered_resolvent_fixed_zero (hn : 0 < n) (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) {s : ℝ} (hs : 0 < s) [IsFiniteMeasure (weighted ρ)]
    (f : centeredWeighted ρ) (hf : centeredWeightedResolvent hn hPair p hs f = f) : f = 0 := by
  let T := weightedGraphShift hn p hPair.1.continuous hs
  let u := T.symm f.val
  have hV : weightedH2Value p u = f.val := congrArg Subtype.val hf
  have hS : weightedH2Value p u + weightedH2X p hPair.1.continuous s u = f.val :=
    (weightedGraphShift_apply hn p hPair.1.continuous hs u).symm.trans (T.apply_symm_apply f.val)
  have hX : weightedH2X p hPair.1.continuous s u = 0 := by
    rw [hV] at hS
    exact add_eq_left.mp hS
  have hG : roundH2Gradient u = 0 := by
    have h := weighted_graph_green hn hPair p s u u
    rw [hX, inner_zero_right, real_inner_self_eq_norm_sq] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h.symm).resolve_left hs.ne'))
  have hz := weighted_graph_gradient_zero hn hPair p u hG (hV ▸ f.property)
  apply Subtype.ext
  exact hV.symm.trans hz

end YauGap.Selection
