module
public import R551.ActualLaplaceUniqueness
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Real.Pi.Bounds
@[expose] public section
noncomputable section
namespace R551
open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace

theorem exponentialMoment_mono {d : ℕ} {f : Space d→ℂ} {σ τ : ℝ}
    (h : exponentialMoment σ f) (hf : AEStronglyMeasurable f volume) (hle : τ≤σ) :
    exponentialMoment τ f := by
  apply Integrable.mono' h (hf.norm.mul (show Continuous (fun t : Space d => Real.exp (τ*‖t‖)) by fun_prop).aestronglyMeasurable)
  filter_upwards with t
  change ‖‖f t‖*Real.exp (τ*‖t‖)‖ ≤ _
  rw [norm_mul,norm_norm,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _))) (norm_nonneg _)

theorem exists_unit_space {d : ℕ} (hd : 0<d) : ∃ v : Space d, ‖v‖=1 :=
  ⟨EuclideanSpace.single ⟨0,hd⟩ 1,
    (EuclideanSpace.orthonormal_single (𝕜:=ℝ) (ι:=Fin d)).norm_eq_one _⟩

theorem actual_lattice_fourierLaplace_mod_eq {d : ℕ} {f g : Space d→ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    {σ : ℝ} (hfM : exponentialMoment σ f) (hgM : exponentialMoment σ g)
    (A : (Fin (2*d)→ℝ) ≃L[ℝ] (Space d × Space d)) (b : Space d × Space d)
    (S : Set (Space d × Space d)) (hS : S.Finite)
    (he : ∀ z, FullRankAffinePoint A b z → z∉S →
        ‖actualSTFT (fun t => (explicitWindow t:ℂ)) f z‖ =
        ‖actualSTFT (fun t => (explicitWindow t:ℂ)) g z‖)
    (v lam : Space d) (hv : ‖v‖=1) {θ : ℝ} (hθ : 0<θ) (hθ' : θ<1/100) (hb : 6*θ≤σ) :
    ‖fourierLaplace f lam (slopeAngle θ • v)‖ =
      ‖fourierLaplace g lam (slopeAngle θ • v)‖ := by
  obtain ⟨k,w,D,hk,hD,hw,⟨hR,hnear,hfreq⟩,havoid⟩ :=
    fullRankAffine_frequency_sequence A b v lam hv θ
  let R (j:ℕ) := Real.exp (2*Real.pi*k j+θ)
  obtain ⟨hratio,hN,hr⟩ := ray_radius_limits (fun j => (w j).1) R v D hv hR
    (fun _ => Real.exp_pos _) hnear
  have hl := logarithmic_ray_angle (fun j => (w j).1) k θ hratio
  have hfl := actual_normalized_stft_limit f hf σ hfM (fun j => (w j).1)
    (fun j => (w j).2) k v lam θ hθ hθ' hb hv hN hr hl hfreq
  have hgl := actual_normalized_stft_limit g hg σ hgM (fun j => (w j).1)
    (fun j => (w j).2) k v lam θ hθ hθ' hb hv hN hr hl hfreq
  have heq : (fun j => 2*Real.exp (decay (w j).1) *
      ‖actualSTFT (fun t => (explicitWindow t:ℂ)) f (w j)‖) =ᶠ[atTop]
      (fun j => 2*Real.exp (decay (w j).1) *
      ‖actualSTFT (fun t => (explicitWindow t:ℂ)) g (w j)‖) := by
    filter_upwards [havoid S hS] with j hj
    rw [he _ (hw j) hj]
  exact tendsto_nhds_unique (hfl.congr' heq) hgl

theorem actual_explicit_window_retrieves {d : ℕ} (hd : 0<d) :
    actualRetrieval (fun t : Space d => (explicitWindow t:ℂ)) exponentialSignal := by
  intro A b S hS f g hf hg he
  obtain ⟨hfp,σf,hσf,hMf⟩ := hf
  obtain ⟨hgp,σg,hσg,hMg⟩ := hg
  let σ := min σf σg
  have hσ : 0<σ := lt_min hσf hσg
  have hfM := exponentialMoment_mono hMf hfp.aestronglyMeasurable (min_le_left σf σg)
  have hgM := exponentialMoment_mono hMg hgp.aestronglyMeasurable (min_le_right σf σg)
  let θ₀ := min (1/200:ℝ) (σ/12)
  have hθ₀ : 0<θ₀ := lt_min (by norm_num) (by positivity)
  have hθsmall : θ₀<1/100 := (min_le_left (1/200:ℝ) (σ/12)).trans_lt (by norm_num)
  have hbudget : 6*θ₀≤σ := by
    have h := min_le_right (1/200:ℝ) (σ/12)
    change θ₀≤σ/12 at h
    linarith
  let c := slopeAngle θ₀
  have hc : 0<c := by
    dsimp [c,slopeAngle]
    have hsin := Real.sin_pos_of_pos_of_lt_pi hθ₀
      (hθsmall.trans (by linarith [Real.pi_gt_three]))
    linarith [Real.cos_le_one θ₀]
  have hcσ : c≤σ := by
    have h := slopeAngle_small hθ₀ hθsmall (by rw [abs_of_pos hθ₀]; linarith)
    have h' := le_abs_self c
    dsimp [c] at h' ⊢
    linarith
  obtain ⟨v₀,hv₀⟩ := exists_unit_space hd
  have hne : ∃ a : Space d, 0<‖a‖ ∧ ‖a‖<c := by
    refine ⟨(c/2) • v₀,?_⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<c/2),hv₀,mul_one]
    exact ⟨by positivity,by linarith⟩
  apply phase_from_open_laplace hfp.aestronglyMeasurable hgp.aestronglyMeasurable hσ hc hcσ hfM hgM hne
  intro lam a ha ha'
  let v := ‖a‖⁻¹ • a
  have hv : ‖v‖=1 := by
    dsimp [v]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),inv_mul_cancel₀ ha.ne']
  have hcont : Continuous slopeAngle := by unfold slopeAngle; fun_prop
  have h0 : slopeAngle 0=0 := by simp [slopeAngle]
  obtain ⟨θ,hθ,heθ⟩ := intermediate_value_Icc hθ₀.le hcont.continuousOn
    (show ‖a‖∈Icc (slopeAngle 0) (slopeAngle θ₀) from ⟨h0.le.trans ha.le,ha'.le⟩)
  have hθpos : 0<θ := by
    rcases lt_or_eq_of_le hθ.1 with h|h
    · exact h
    · rw [←h,h0] at heθ
      linarith
  have hθsmall' : θ<1/100 := hθ.2.trans_lt hθsmall
  have hb' : 6*θ≤σ := by linarith [hθ.2]
  have heq : slopeAngle θ • v = a := by
    dsimp [v]
    rw [heθ,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  rw [←heq]
  exact actual_lattice_fourierLaplace_mod_eq hfp.aestronglyMeasurable hgp.aestronglyMeasurable
    hfM hgM A b S hS he v lam hv hθpos hθsmall' hb'

/-- Literal explicit-window result, including all derivative seminorms and the
actual finite-deletion, unrestricted full-rank affine-lattice STFT statement. -/
theorem literal_explicit_window {d : ℕ} (hd : 0<d) :
    (∀ x : Space d, 0<explicitWindow x) ∧
    (∀ x y : Space d, ‖x‖=‖y‖ → explicitWindow x=explicitWindow y) ∧
    AnalyticOnNhd ℝ (explicitWindow (d:=d)) Set.univ ∧
    (∃ w : SchwartzMap (Space d) ℝ, ∀ x, w x=explicitWindow x) ∧
    actualRetrieval (fun t : Space d => (explicitWindow t:ℂ)) exponentialSignal :=
  ⟨explicitWindow_pos,fun _ _ h => explicitWindow_radial h,
    explicitWindow_analytic,explicitWindow_schwartz,actual_explicit_window_retrieves hd⟩

end R551
