module

public import Gap.Endpoint.BoundedWeakProduct
public import Gap.Endpoint.WeakCutoffHeatBudget
public import Gap.Angular.WeakGraphCaccioppoli

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Geometry Moving Selection
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ}

/-- The value, weak first derivative and integrable physical Laplacian
on the closed round graph. -/
structure BoundedWeakRound (u : Amb n → ℝ) (du : Amb n → Amb n)
    (Lu : Amb n → ℝ) (M : ℝ) : Prop where
  jet : VolumeHOne u du
  integrable : Integrable Lu (round n)
  abs_bound : ∀ᵐ y ∂round n, |u y| ≤ M
  weak : ∀ g : Amb n → ℝ, ContDiff ℝ ∞ g →
    (∫ y, u y*lapS g y ∂round n) = ∫ y, Lu y*g y ∂round n

/-- A bounded profile of an actual weak round H² graph element. -/
theorem BoundedWeakRound.profile {hn : 0 < n} (u : RoundDomain n)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφC : HasCompactSupport φ) {M : ℝ}
    (hM : ∀ᵐ y ∂round n, |weakProfile u φ y| ≤ M) :
    BoundedWeakRound (weakProfile u φ) (weakProfileGradient u φ) (weakProfileLaplacian u φ) M :=
  ⟨roundVolumeHOne_capped_comp u hφ hφC,
    (composedWeakLaplacian_integrable u hφ hφC).neg,hM,weak_round_profile_laplacian hn u hφ hφC⟩

/-- A bounded element of the actual weak round H² graph. -/
theorem BoundedWeakRound.graph {hn : 0 < n} (u : RoundDomain n) {M : ℝ}
    (hM : ∀ᵐ y ∂round n, |roundH2Value u y| ≤ M) :
    BoundedWeakRound (roundH2Value u) (roundH2Gradient u) (fun x => -roundH2D n u x) M := by
  have hU := roundDomain_volumeHOne_bounded u hM
  refine ⟨hU,((Lp.memLp (roundH2D n u)).integrable (by norm_num)).neg,hM,fun g hg => ?_⟩
  have hG : VolumeHOne g (gradS g) := by
    have hz := memLp_roundSupport (round_support n) hg.continuous
    have hd := memLp_roundSupport (round_support n) (contDiff_gradS hg).continuous
    refine ⟨hz,hd,fun _ => g,fun _ => hg,?_,?_⟩ <;> simp
  rw [volumeHOne_round_green hn hU hg,← round_graph_green_HOne hn u hG,← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

/-- A smooth bounded round multiplier in the same physical sense. -/
theorem BoundedWeakRound.smooth {hn : 0 < n} {u : Amb n → ℝ} (hu : ContDiff ℝ ∞ u) {M : ℝ}
    (hM : ∀ᵐ y ∂round n, |u y| ≤ M) :
    BoundedWeakRound u (gradS u) (lapS u) M := by
  have hU : VolumeHOne u (gradS u) := by
    have hz := memLp_roundSupport (round_support n) hu.continuous
    have hd := memLp_roundSupport (round_support n) (contDiff_gradS hu).continuous
    refine ⟨hz,hd,fun _ => u,fun _ => hu,?_,?_⟩ <;> simp
  refine ⟨hU,(memLp_roundSupport (round_support n) (Geometry.contDiff_lapS hu).continuous).integrable (by norm_num),
    hM,fun g hg => ?_⟩
  rw [volumeHOne_round_green hn hU hg]
  have he := round_green hn hu hg
  exact (by simpa only [mul_comm,real_inner_comm (gradS u _),mul_neg,integral_neg,neg_neg]
    using congrArg Neg.neg he)

theorem BoundedWeakRound.mul {hn : 0 < n}
    {u v : Amb n → ℝ} {du dv : Amb n → Amb n} {Lu Lv : Amb n → ℝ} {M N : ℝ}
    (hu : BoundedWeakRound u du Lu M) (hv : BoundedWeakRound v dv Lv N)
    (hM : 0 ≤ M) (hN : 0 ≤ N) :
    BoundedWeakRound (u*v) (fun y => v y • du y+u y • dv y)
      (fun y => Lu y*v y+Lv y*u y+2*⟪du y,dv y⟫_ℝ) (M*N) := by
  obtain ⟨h₁,h₂⟩ := round_weak_laplacian_mul_bounded hn hu.jet hv.jet hu.integrable hv.integrable
    hu.weak hv.weak hM hN hu.abs_bound hv.abs_bound
  exact ⟨volumeHOne_mul_bounded hu.jet hv.jet hM hN hu.abs_bound hv.abs_bound,h₁,
    (hu.abs_bound.and hv.abs_bound).mono fun y hy => (abs_mul _ _).trans_le
      (mul_le_mul hy.1 hy.2 (abs_nonneg _) hM),h₂⟩

/-- The exact square Laplacian after a bounded weak spatial cutoff
and a bounded weak profile, before applying positive heat. -/
theorem BoundedWeakRound.mul_square {hn : 0 < n}
    {ζ z : Amb n → ℝ} {dζ dz : Amb n → Amb n} {Lζ Lz : Amb n → ℝ} {M N : ℝ}
    (hζ : BoundedWeakRound ζ dζ Lζ M) (hz : BoundedWeakRound z dz Lz N)
    (hM : 0 ≤ M) (hN : 0 ≤ N) :
    let ψ := fun y => (ζ y)^2*(z y)^2
    let D := fun y => 2*(ζ y)^2*z y*Lz y+2*(ζ y)^2*‖dz y‖^2+
        2*ζ y*(z y)^2*Lζ y+2*(z y)^2*‖dζ y‖^2+8*ζ y*z y*⟪dζ y,dz y⟫_ℝ
    Integrable D (round n) ∧
      ∀ g : Amb n → ℝ, ContDiff ℝ ∞ g →
        (∫ y, ψ y*lapS g y ∂round n) = ∫ y, D y*g y ∂round n := by
  let u := ζ*z
  let du x := z x • dζ x+ζ x • dz x
  let Lu x := Lζ x*z x+Lz x*ζ x+2*⟪dζ x,dz x⟫_ℝ
  let H x := Lu x*u x+Lu x*u x+2*⟪du x,du x⟫_ℝ
  let D x := 2*(ζ x)^2*z x*Lz x+2*(ζ x)^2*‖dz x‖^2+
    2*ζ x*(z x)^2*Lζ x+2*(z x)^2*‖dζ x‖^2+8*ζ x*z x*⟪dζ x,dz x⟫_ℝ
  have hu : BoundedWeakRound u du Lu (M*N) := hζ.mul (hn := hn) hz hM hN
  have hp := hu.mul (hn := hn) hu (mul_nonneg hM hN) (mul_nonneg hM hN)
  have hD (x : Amb n) : H x = D x := by
    simp only [H,Lu,u,du,D,Pi.mul_apply,real_inner_self_eq_norm_sq,norm_add_sq_real,
      real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  refine ⟨hp.integrable.congr (Eventually.of_forall hD),fun g hg => ?_⟩
  have h₁ : (∫ x, (ζ x)^2*(z x)^2*lapS g x ∂round n) =
      ∫ x,(u*u) x*lapS g x ∂round n :=
    integral_congr_ae (Eventually.of_forall fun x => by simp only [u,Pi.mul_apply]; ring)
  exact h₁.trans ((hp.weak g hg).trans
    (integral_congr_ae (Eventually.of_forall fun x => by change H x*g x = D x*g x; rw [hD])))

end YauGap.Endpoint
