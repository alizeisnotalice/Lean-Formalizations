module

public import PaperV2.GlobalPlateau
public import EuclideanBallJN.Denominators

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal
namespace EuclideanBallJN.PaperV2

/-- Lower direction of paper Remark 5.2. No assumption on A except its stated tail inequality. -/
theorem rate_lower (lam : ℝ) (hlam : 0 < lam) :
    ∀ᶠ d : ℕ in atTop, ∀ A : ℝ,
    (∀ (Q : Ball d) (f : Point d → ℝ), space .whole .two Q f →
      seminorm .whole .two Q f ≤ 1 → ∀ t : ℝ, 0 < t →
      tail Q f t ≤ A * exp (-lam*t)) →
    (d:ℝ)^(lam/4096)/(20*(log d)^2) ≤ A := by
  filter_upwards [plateau_global,eventual_whole_params] with d hf hh
  intro A hA
  obtain ⟨n,δ,η,hp⟩ := hh
  obtain ⟨f,hc,_,hN,hm,hE⟩ := hf
  let U := unitBall d
  let L := log (d:ℝ)
  have hL : 4096 ≤ L := hp.big
  have hL0 : 0 < L := by linarith
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by have := hp.dim; omega)
  let H := L/2 - 2*log L
  have hs : 64 ≤ √L := (le_sqrt (by norm_num) hL0.le).mpr (by linarith)
  have hl : log L ≤ 2*√L := by
    have hh := log_le_self (sqrt_nonneg L)
    rw [log_sqrt hL0.le] at hh
    linarith
  have hH : L/4 ≤ H := by
    dsimp [H]
    nlinarith only [hl, mul_nonneg (sqrt_nonneg L) (show 0 ≤ √L-16 by linarith),sq_sqrt hL0.le]
  have hh : L/8 < H-mean U f := by
    have hm' : |mean U f| ≤ 24 := hm
    linarith [le_abs_self (mean U f)]
  have hspace : space .whole .two U f := fun B => B.memLp_of_continuous hc
  let g := fun x => (256:ℝ)⁻¹*f x
  have hn : seminorm .whole .two U g ≤ 1 := seminorm_unit_iff.mpr (by
    intro B _
    rw [show g = fun x => (256:ℝ)⁻¹*f x from rfl,osc_two_scale B f (by norm_num)]
    linarith only [hN B])
  have htail := hA U g (hspace.const_mul _) hn (L/4096) (by positivity)
  have hsub : {x | f x=H} ⊆ {x | L/4096 < |g x-mean U g|} := by
    intro x hx
    change f x=H at hx
    change L/4096 < |(256:ℝ)⁻¹*f x-mean U (fun y => (256:ℝ)⁻¹*f y)|
    rw [hx,mean_smul,← mul_sub,abs_mul]
    norm_num
    linarith only [hh,le_abs_self (H-mean U f),hL0]
  have he : 1/(20*L^2) ≤ A*exp (-lam*(L/4096)) :=
    hE.trans ((U.prob_mono hsub).trans htail)
  rw [show -lam*(L/4096)= -(L*(lam/4096)) by ring,exp_neg,←div_eq_mul_inv] at he
  rw [Real.rpow_def_of_pos hd0]
  have hh' := (le_div_iff₀ (exp_pos _)).mp he
  convert hh' using 1 <;> ring

-- Auxiliary axiom audit in scripts/auxiliary.json
end EuclideanBallJN.PaperV2
