module
public import Gap.Core.Mixed.Exterior
public import Gap.Moving.SobolevOperators
public import Gap.Moving.DensityTransport

/-! # Continuity of the actual rough pairings under graph approximation -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Mixed
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint
variable {n : ℕ} {A : Amb n → End n} {ρ a b f g u w z : Amb n → ℝ}
  {α η : Amb n → Amb n} {s : ℝ}

open YauGap.Moving

theorem pair_continuous {μ : Measure (Amb n)} [IsFiniteMeasure μ]
    (hs : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n) (hA : Continuous A) :
    Continuous (fun p : Lp (Amb n) 2 μ × Lp (Amb n) 2 μ =>
      ∫ x, ⟪A x (p.1 x),p.2 x⟫_ℝ ∂μ) := by
  obtain ⟨C,hC⟩ := norm_ae_bounded_round hs hA.continuousOn
  let T := lpFiber A hA.aestronglyMeasurable C hC
  have he (q r : Lp (Amb n) 2 μ) :
      ⟪T q,r⟫_ℝ = ∫ x, ⟪A x (q x),r x⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [lpFiber_ae A hA.aestronglyMeasurable C hC q] with x hx
    exact congrArg (fun t => ⟪t,r x⟫_ℝ) hx
  simp_rw [← he]
  exact (T.continuous.comp continuous_fst).inner continuous_snd

theorem weighted_pair_continuous (h : SmoothPair ρ A) :
    Continuous (fun p : Form n × Form n =>
      ∫ x, ⟪A x (p.1 x),p.2 x⟫_ℝ ∂weighted ρ) := by
  let _ := h.2.2.1.1
  obtain ⟨p⟩ := exists_roundDensityBounds h.1.continuous (fun x hx => (h.2.2.2 x hx).1)
  let W : Form n ≃L[ℝ] Lp (Amb n) 2 (weighted ρ) :=
    lpMeasureEquiv (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr p.lower_pos).ne')
      ENNReal.ofReal_ne_top p.le_weighted p.weighted_le
  have hw (q : Form n) : W q =ᵐ[weighted ρ] q :=
    lpMeasureEquiv_ae (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr p.lower_pos).ne')
      ENNReal.ofReal_ne_top p.le_weighted p.weighted_le q
  have he (q r : Form n) :
      (∫ x, ⟪A x (q x),r x⟫_ℝ ∂weighted ρ) =
        ∫ x, ⟪A x (W q x),W r x⟫_ℝ ∂weighted ρ := by
    apply integral_congr_ae
    filter_upwards [hw q,hw r] with x he hf
    rw [he,hf]
  simp_rw [he]
  exact (pair_continuous h.2.2.1.2.1 h.2.1.continuous).comp
    ((W.continuous.comp continuous_fst).prodMk (W.continuous.comp continuous_snd))

theorem three_continuous (h : SmoothPair ρ A) (ha : ContDiff ℝ ∞ a) :
    Continuous (fun q : Form n => intrinsic ρ A q) ∧
    Continuous (fun q : Form n => mixedStressPair (weighted ρ) A a q) ∧
    Continuous (fun q : Form n => mixedRoundPair a q) := by
  let v := classOf (contDiff_gradS ha)
  have hW := weighted_pair_continuous h
  have hg : v =ᵐ[round n] gradS a := classOf_ae _
  have hg' : v =ᵐ[weighted ρ] gradS a :=
    (withDensity_absolutelyContinuous _ _) hg
  have h1 (q : Form n) : mixedStressPair (weighted ρ) A a q =
      ∫ x, ⟪A x (v x),q x⟫_ℝ ∂weighted ρ := by
    apply integral_congr_ae
    filter_upwards [hg'] with x hx
    rw [hx]
  have h2 (q : Form n) : mixedRoundPair a q = ⟪v,q⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx]
  simp_rw [h1,h2]
  exact ⟨hW.comp (continuous_id.prodMk continuous_id),
    hW.comp (continuous_const.prodMk continuous_id),continuous_const.inner continuous_id⟩

end YauGap.Mixed
