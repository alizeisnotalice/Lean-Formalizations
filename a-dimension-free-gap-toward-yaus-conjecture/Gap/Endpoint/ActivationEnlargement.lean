module

public import Gap.Endpoint.ActivationProfiles

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Set
open scoped ContDiff

/-- A prescribed first enlargement `ψ` inside (P:14), equal to one on
the full support of the literal activation. -/
def activationEnlargement (K : ℝ) (x : Fin 5 → ℝ) : ℝ :=
  activationPlateau (1/2) (3/4) (9/4) 3 (x 0)*
    (risingCutoff (3/8) (7/16) (x 1))^2*
    (risingCutoff (3/8) (7/16) (x 2))^2*
    (1-risingCutoff (2*K) (3*K) (x 3))^2*
    activationPlateau (3/8) (1/2) 4 6 (x 4)

theorem activationEnlargement_smooth (K : ℝ) : ContDiff ℝ ∞ (activationEnlargement K) := by
  have hEval (i : Fin 5) : ContDiff ℝ ∞ (fun x : Fin 5 → ℝ => x i) :=
    contDiff_apply ℝ (fun _ : Fin 5 => ℝ) i
  have hRamp (a b : ℝ) (i : Fin 5) : ContDiff ℝ ∞ (fun x : Fin 5 → ℝ => risingCutoff a b (x i)) :=
    (risingCutoff_smooth a b).comp (hEval i)
  have hPlateau (a b c d : ℝ) (i : Fin 5) :
      ContDiff ℝ ∞ (fun x : Fin 5 → ℝ => activationPlateau a b c d (x i)) :=
    (activationPlateau_smooth a b c d).comp (hEval i)
  unfold activationEnlargement
  fun_prop (disch := first | exact hRamp _ _ _ | exact hPlateau _ _ _ _ _)

theorem activationEnlargement_between (K : ℝ) (x : Fin 5 → ℝ) :
    activationEnlargement K x ∈ Icc 0 1 := by
  have hs {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) : a*b ∈ Icc 0 1 :=
    ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩
  have hR (a b y : ℝ) : risingCutoff a b y ∈ Icc 0 1 :=
    ⟨risingCutoff_nonneg _ _ _,risingCutoff_le_one _ _ _⟩
  have hL (a b y : ℝ) : 1-risingCutoff a b y ∈ Icc 0 1 :=
    ⟨sub_nonneg.mpr (hR _ _ _).2,sub_le_self _ (hR _ _ _).1⟩
  have hPow {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : a^2 ∈ Icc 0 1 :=
    ⟨sq_nonneg _,pow_le_one₀ ha.1 ha.2⟩
  exact hs (hs (hs (hs (activationPlateau_between ..) (hPow (hR ..))) (hPow (hR ..)))
    (hPow (hL ..))) (activationPlateau_between ..)

theorem activationEnlargement_one_of_activation_ne_zero {K : ℝ} (hK : 0 < K) {x : Fin 5 → ℝ}
    (hw : activationWeight K x ≠ 0) :
    activationEnlargement K x = 1 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := activationWeight_support hK hw
  unfold activationEnlargement
  rw [activationPlateau_one (by norm_num) (by norm_num) ⟨h0.1.le,h0.2.le⟩,
    risingCutoff_one (by norm_num) h1.le,risingCutoff_one (by norm_num) h2.le,
    risingCutoff_zero (show 2*K < 3*K by linarith only [hK]) h3.le,
    activationPlateau_one (by norm_num) (by norm_num) ⟨h4.1.le,h4.2.le⟩]
  norm_num

theorem activationEnlargement_support {K : ℝ} (hK : 0 < K) {x : Fin 5 → ℝ}
    (hψ : activationEnlargement K x ≠ 0) :
    x 0 ∈ Ioo (1/2) 3 ∧ 3/8 < x 1 ∧ 3/8 < x 2 ∧ x 3 < 3*K ∧ x 4 ∈ Ioo (3/8) 6 := by
  unfold activationEnlargement at hψ
  obtain ⟨hψ,h4⟩ := mul_ne_zero_iff.mp hψ
  obtain ⟨hψ,h3⟩ := mul_ne_zero_iff.mp hψ
  obtain ⟨hψ,h2⟩ := mul_ne_zero_iff.mp hψ
  obtain ⟨h0,h1⟩ := mul_ne_zero_iff.mp hψ
  refine ⟨activationPlateau_support (by norm_num) (by norm_num) h0,?_,?_,?_,

    activationPlateau_support (by norm_num) (by norm_num) h4⟩
  · by_contra! hy
    exact h1 (by rw [risingCutoff_zero (by norm_num) hy]; norm_num)
  · by_contra! hy
    exact h2 (by rw [risingCutoff_zero (by norm_num) hy]; norm_num)
  · by_contra! hy
    exact h3 (by rw [risingCutoff_one (show 2*K < 3*K by linarith only [hK]) hy]; norm_num)

end YauGap.Endpoint
