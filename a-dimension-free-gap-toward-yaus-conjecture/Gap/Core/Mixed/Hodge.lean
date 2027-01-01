module
public import Gap.Core.Poisson.Solution
public import Gap.Recovery.AnnulusNormalSource
public import Gap.Angular.MixedDerivativeAssembly

/-! # The co-closed remainder costs only the exterior derivative -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Mixed
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint
variable {n : ℕ} {A : Amb n → End n} {ρ a b f g u w z : Amb n → ℝ}
  {α η : Amb n → Amb n} {s : ℝ}

def Tangent (α : Amb n → Amb n) : Prop :=
  ∀ x, ‖x‖ = Real.sqrt n → ⟪α x,x⟫_ℝ = 0

def curlSq (α : Amb n → Amb n) : ℝ :=
  ∫ x, Hodge.alternatingNormSquared (covD α x) ∂round n

def formMass (α : Amb n → Amb n) : ℝ := ∫ x, ‖α x‖^2 ∂round n

def covMass (α : Amb n → Amb n) : ℝ := ∫ x, hsSq (covD α x) ∂round n

structure CoClosed (η : Amb n → Amb n) : Prop where
  smooth : ContDiff ℝ ∞ η
  tangent : Tangent η
  div : ∀ x, ‖x‖ = Real.sqrt n → divS η x = 0

theorem CoClosed.ortho (hn : 0 < n) (hη : CoClosed η) (hf : ContDiff ℝ ∞ f) :
    mixedRoundPair f η = 0 := by
  unfold mixedRoundPair
  rw [round_grad_div_green hn hf hη.smooth hη.tangent]
  have he : ∀ᵐ y ∂round n, f y * divS η y = 0 :=
    (round_support n).mono fun x hx => by rw [hη.div x hx,mul_zero]
  rw [integral_eq_zero_of_ae he,neg_zero]

theorem CoClosed.ricci (hn : 0 < n) (hη : CoClosed η) :
    covMass η + formMass η = curlSq η := by
  have he := round_oneForm_bochner hn hη.smooth hη.tangent
  have h0 : ∀ᵐ y ∂round n, divS η y ^ 2 = 0 :=
    (round_support n).mono fun x hx => by simp [hη.div x hx]
  rw [integral_eq_zero_of_ae h0,add_zero] at he
  exact he

theorem hodge (hn : 0 < n) (hα : ContDiff ℝ ∞ α) (ht : Tangent α) :
    ∃ u : Amb n → ℝ, ∃ η : Amb n → Amb n,
      ContDiff ℝ ∞ u ∧ CoClosed η ∧ α = gradS u + η ∧
      covMass η + formMass η = curlSq α := by
  obtain ⟨u,hu,hL⟩ := smooth_poisson hn (contDiff_divS hα).neg (by
    rw [integral_neg,integral_divS_eq_zero hn hα ht,neg_zero])
  let η := α - gradS u
  have he : α = gradS u + η := (add_sub_cancel _ _).symm
  have hs : ContDiff ℝ ∞ η := hα.sub (contDiff_gradS hu)
  have hη : CoClosed η := by
    refine ⟨hs,?_,?_⟩
    · intro x hx
      change ⟪α x - proj x (gradient u x),x⟫_ℝ = 0
      rw [inner_sub_left,ht x hx,proj_tangent hn hx,sub_zero]
    · intro x hx
      have h1 := divS_add (contDiff_gradS hu) hs x
      rw [← he] at h1
      have h2 : divS (gradS u) x = divS α x := neg_inj.mp (hL x hx)
      linarith
  refine ⟨u,η,hu,hη,he,?_⟩
  rw [hη.ricci hn]
  unfold curlSq
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  rw [he,covD_add (contDiff_gradS hu) hs]
  exact (alternating_add_symmetric _ _ (hessS_symmetric hn hx hu)).symm

end YauGap.Mixed
