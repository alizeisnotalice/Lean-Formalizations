module

public import Gap.Endpoint.BoundedGraphExteriorProduct
public import Gap.Endpoint.WeakLaplacianGraphRecognition

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection InnerProductSpace
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace

variable {n : ℕ}

/-- Bounded physical H² graph functions have an exact product graph,
with the genuine weak Leibniz derivatives. -/
theorem bounded_round_graph_product (hn : 0 < n) (u v : RoundDomain n)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : ∀ᵐ x ∂round n, |roundH2Value u x| ≤ B)
    (hv : ∀ᵐ x ∂round n, |roundH2Value v x| ≤ C) :
    ∃ z : RoundDomain n,
      (roundH2Value z =ᵐ[round n] (fun x => roundH2Value u x * roundH2Value v x)) ∧
      (roundH2Gradient z =ᵐ[round n] (fun x => roundH2Value v x • roundH2Gradient u x +
        roundH2Value u x • roundH2Gradient v x)) ∧
      roundH2D n z =ᵐ[round n] fun x => roundH2Value v x*roundH2D n u x+
        roundH2Value u x*roundH2D n v x-2*⟪roundH2Gradient u x,roundH2Gradient v x⟫_ℝ := by
  let μ := round n
  obtain ⟨f,hf,hfb,hfL⟩ := bounded_round_heat_graph_approximation hn u hu
  obtain ⟨g,hg,hgb,hgL⟩ := bounded_round_heat_graph_approximation hn v hv
  obtain ⟨hDU,-⟩ := bounded_round_graph_gradient_L4 hn u hB f hf hfb hfL
  obtain ⟨hDV,-⟩ := bounded_round_graph_gradient_L4 hn v hC g hg hgb hgL
  have h₁ := memLp_round_bdd_smul (Lp.aestronglyMeasurable (roundH2Value v))
    ((Lp.memLp (roundH2D n u)).neg) hv
  have h₂ := memLp_round_bdd_smul (Lp.aestronglyMeasurable (roundH2Value u))
    ((Lp.memLp (roundH2D n v)).neg) hu
  have h₃ : MemLp (fun x => ⟪roundH2Gradient u x,roundH2Gradient v x⟫_ℝ) 2 μ :=
    MemLp.of_bilin (fun a b : Amb n => ⟪a,b⟫_ℝ) 1 hDU hDV
      (continuous_fst.inner continuous_snd) (Eventually.of_forall fun x => by
        simp only [one_mul]
        exact_mod_cast abs_real_inner_le_norm (roundH2Gradient u x) (roundH2Gradient v x))
  have hLap : MemLp (fun x => (-roundH2D n u x)*roundH2Value v x+
      (-roundH2D n v x)*roundH2Value u x+2*⟪roundH2Gradient u x,roundH2Gradient v x⟫_ℝ) 2 μ := by
    refine (memLp_congr_ae (μ := μ) (p := 2) ?_).mp ((h₁.add h₂).add (h₃.const_mul 2))
    exact Eventually.of_forall fun x => by
      simp only [Pi.add_apply,Pi.neg_apply,smul_eq_mul]
      ring
  obtain ⟨z,hz,hdz,hΔ⟩ := round_graph_of_weak_laplacian hn
    ((BoundedWeakRound.graph (hn := hn) u hu).mul (hn := hn) (BoundedWeakRound.graph (hn := hn) v hv) hB hC) hLap
  refine ⟨z,hz,hdz,?_⟩
  filter_upwards [hΔ] with x hx
  rw [hx,Pi.neg_apply]
  ring

/-- Smooth compactly supported profiles of bounded physical H² graph
functions remain in the same graph. -/
theorem bounded_round_graph_profile (hn : 0 < n) (u : RoundDomain n) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ᵐ x ∂round n, |roundH2Value u x| ≤ B)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφC : HasCompactSupport φ) :
    ∃ z : RoundDomain n,
      (roundH2Value z =ᵐ[round n] weakProfile u φ) ∧
      (roundH2Gradient z =ᵐ[round n] weakProfileGradient u φ) ∧
      roundH2D n z =ᵐ[round n] roundComposedWeakLaplacian u φ := by
  let μ := round n
  let U := roundH2Value u
  let G := fun x => ‖roundH2Gradient u x‖^2
  have hφ' : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
  have hφ'' : Continuous (deriv (deriv φ)) := hφ'.continuous_deriv (by simp)
  have hAbs {q : ℝ → ℝ} (hq : Continuous q) : ∃ M : ℝ, ∀ᵐ x ∂μ, |q (U x)| ≤ M := by
    obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (K := Icc (-B) B) hq.abs.continuousOn
    refine ⟨M,hu.mono fun x hx => hM ?_⟩
    exact ⟨U x,abs_le.mp hx,rfl⟩
  obtain ⟨M,hM⟩ := hAbs hφ.continuous
  obtain ⟨M₁,hM₁⟩ := hAbs hφ'.continuous
  obtain ⟨M₂,hM₂⟩ := hAbs hφ''
  obtain ⟨f,hf,hfb,hfL⟩ := bounded_round_heat_graph_approximation hn u hu
  obtain ⟨hDU,-⟩ := bounded_round_graph_gradient_L4 hn u hB f hf hfb hfL
  have hG : MemLp G 2 μ := by
    have hh : MemLp (fun x => ⟪roundH2Gradient u x,roundH2Gradient u x⟫_ℝ) 2 μ :=
      MemLp.of_bilin (fun a b : Amb n => ⟪a,b⟫_ℝ) 1 hDU hDU
        (continuous_fst.inner continuous_snd) (Eventually.of_forall fun x => by
          simp only [one_mul]
          exact_mod_cast abs_real_inner_le_norm (roundH2Gradient u x) (roundH2Gradient u x))
    simpa only [G,real_inner_self_eq_norm_sq] using hh
  have huM := (Lp.aestronglyMeasurable U)
  have h₁ := memLp_round_bdd_smul (hφ'.continuous.comp_aestronglyMeasurable huM)
    (Lp.memLp (roundH2D n u)) hM₁
  have h₂ := memLp_round_bdd_smul (hφ''.comp_aestronglyMeasurable huM) hG hM₂
  have hLap : MemLp (weakProfileLaplacian u φ) 2 μ := (h₁.sub h₂).neg
  obtain ⟨z,hZ,hGZ,hD⟩ := round_graph_of_weak_laplacian hn
    (BoundedWeakRound.profile (hn := hn) u hφ hφC hM) hLap
  refine ⟨z,hZ,hGZ,hD.trans (Eventually.of_forall fun x => ?_)⟩
  change -(-roundComposedWeakLaplacian u φ x)=roundComposedWeakLaplacian u φ x
  rw [neg_neg]

end YauGap.Endpoint
