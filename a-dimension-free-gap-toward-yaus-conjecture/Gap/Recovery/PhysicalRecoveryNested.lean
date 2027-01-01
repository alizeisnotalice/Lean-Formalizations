module

public import Gap.Endpoint.ActivationProfiles

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Endpoint
open scoped ContDiff

/-- Numeric support and plateau parameters for the exact five-variable
activation. The three enlarged cutoffs use these same coordinates. -/
structure RecoveryWindow where
  a₀ : ℝ
  a₁ : ℝ
  a₂ : ℝ
  a₃ : ℝ
  b₀ : ℝ
  b₁ : ℝ
  m₀ : ℝ
  m₁ : ℝ
  t₀ : ℝ
  t₁ : ℝ
  t₂ : ℝ
  t₃ : ℝ

def RecoveryWindow.Valid (w : RecoveryWindow) : Prop :=
  w.a₀<w.a₁ ∧ w.a₂<w.a₃ ∧ w.b₀<w.b₁ ∧ w.m₀<w.m₁ ∧ w.t₀<w.t₁ ∧ w.t₂<w.t₃

def RecoveryWindow.value (w : RecoveryWindow) (z : Fin 5 → ℝ) : ℝ :=
  activationPlateau w.a₀ w.a₁ w.a₂ w.a₃ (z 0) *
    (risingCutoff w.b₀ w.b₁ (z 1))^2 *
    (risingCutoff w.b₀ w.b₁ (z 2))^2 *
    (1-risingCutoff w.m₀ w.m₁ (z 3))^2 *
    activationPlateau w.t₀ w.t₁ w.t₂ w.t₃ (z 4)

def RecoveryWindow.Outer (w : RecoveryWindow) (z : Fin 5 → ℝ) : Prop :=
  z 0 ∈ Ioo w.a₀ w.a₃ ∧ w.b₀<z 1 ∧ w.b₀<z 2 ∧ z 3<w.m₁ ∧ z 4 ∈ Ioo w.t₀ w.t₃

def RecoveryWindow.Inner (w : RecoveryWindow) (z : Fin 5 → ℝ) : Prop :=
  z 0 ∈ Icc w.a₁ w.a₂ ∧ w.b₁≤z 1 ∧ w.b₁≤z 2 ∧ z 3≤w.m₀ ∧ z 4 ∈ Icc w.t₁ w.t₂

theorem RecoveryWindow.value_between (w : RecoveryWindow) (z : Fin 5 → ℝ) :
    w.value z ∈ Icc (0:ℝ) 1 := by
  have hMul {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) : a*b ∈ Icc 0 1 :=
    ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩
  have hR (a b y : ℝ) : risingCutoff a b y ∈ Icc 0 1 :=
    ⟨risingCutoff_nonneg _ _ _,risingCutoff_le_one _ _ _⟩
  have hL (a b y : ℝ) : 1-risingCutoff a b y ∈ Icc 0 1 :=
    ⟨sub_nonneg.mpr (hR _ _ _).2,sub_le_self _ (hR _ _ _).1⟩
  have hPow {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : a^2 ∈ Icc 0 1 :=
    ⟨sq_nonneg _,pow_le_one₀ ha.1 ha.2⟩
  exact hMul (hMul (hMul (hMul (activationPlateau_between ..) (hPow (hR ..))) (hPow (hR ..)))
    (hPow (hL ..))) (activationPlateau_between ..)

theorem RecoveryWindow.value_smooth (w : RecoveryWindow) :
    ContDiff ℝ ∞ w.value := by
  have hEval (i : Fin 5) : ContDiff ℝ ∞ (fun x : Fin 5 → ℝ => x i) :=
    contDiff_apply ℝ (fun _ : Fin 5 => ℝ) i
  have hRamp (a b : ℝ) (i : Fin 5) : ContDiff ℝ ∞ (fun x : Fin 5 → ℝ => risingCutoff a b (x i)) :=
    (risingCutoff_smooth a b).comp (hEval i)
  have hPlateau (a b c d : ℝ) (i : Fin 5) : ContDiff ℝ ∞
      (fun x : Fin 5 → ℝ => activationPlateau a b c d (x i)) :=
    (activationPlateau_smooth a b c d).comp (hEval i)
  unfold RecoveryWindow.value
  fun_prop (disch := first | exact hRamp _ _ _ | exact hPlateau _ _ _ _ _)

theorem RecoveryWindow.value_support {w : RecoveryWindow} (hw : w.Valid)
    {z : Fin 5 → ℝ} (hz : w.value z ≠ 0) : w.Outer z := by
  obtain ⟨ha,ha',hb,hm,ht,ht'⟩ := hw
  unfold RecoveryWindow.value at hz
  obtain ⟨hψ,h4⟩ := mul_ne_zero_iff.mp hz
  obtain ⟨hψ,h3⟩ := mul_ne_zero_iff.mp hψ
  obtain ⟨hψ,h2⟩ := mul_ne_zero_iff.mp hψ
  obtain ⟨h0,h1⟩ := mul_ne_zero_iff.mp hψ
  refine ⟨activationPlateau_support ha ha' h0,?_,?_,?_,activationPlateau_support ht ht' h4⟩
  · by_contra! hy
    exact h1 (by rw [risingCutoff_zero hb hy]; norm_num)
  · by_contra! hy
    exact h2 (by rw [risingCutoff_zero hb hy]; norm_num)
  · by_contra! hy
    exact h3 (by rw [risingCutoff_one hm hy]; norm_num)

theorem RecoveryWindow.value_one {w : RecoveryWindow} (hw : w.Valid)
    {z : Fin 5 → ℝ} (hz : w.Inner z) : w.value z = 1 := by
  obtain ⟨ha,ha',hb,hm,ht,ht'⟩ := hw
  obtain ⟨h0,h1,h2,h3,h4⟩ := hz
  unfold RecoveryWindow.value
  rw [activationPlateau_one ha ha' h0,risingCutoff_one hb h1,risingCutoff_one hb h2,
    risingCutoff_zero hm h3,activationPlateau_one ht ht' h4]
  norm_num

def recoveryPsiWindow (K : ℝ) : RecoveryWindow :=
  ⟨5/8,3/4,9/4,5/2,3/8,7/16,2*K,5*K/2,3/8,1/2,4,6⟩
def recoveryBetaWindow (K : ℝ) : RecoveryWindow :=
  ⟨9/16,5/8,5/2,11/4,5/16,3/8,5*K/2,3*K,1/4,3/8,6,10⟩
def recoveryEtaWindow (K : ℝ) : RecoveryWindow :=
  ⟨1/2,9/16,11/4,3,1/4,5/16,3*K,4*K,1/8,1/4,10,16⟩

theorem recovery_windows_valid {K : ℝ} (hK : 0 < K) :
    (recoveryPsiWindow K).Valid ∧ (recoveryBetaWindow K).Valid ∧ (recoveryEtaWindow K).Valid := by
  simp only [RecoveryWindow.Valid,recoveryPsiWindow,recoveryBetaWindow,recoveryEtaWindow]
  constructor <;> repeat' constructor <;> norm_num <;> linarith

/-- Literal three nested cutoff plateaus on the original five-coordinate
activation. No independent patch, geometric or smoothness hypothesis. -/
theorem recovery_windows_nested {K : ℝ} (hK : 0 < K) (z : Fin 5 → ℝ) :
    (activationWeight K z ≠ 0 → (recoveryPsiWindow K).value z = 1) ∧
    ((recoveryPsiWindow K).value z ≠ 0 → (recoveryBetaWindow K).value z = 1) ∧
    ((recoveryBetaWindow K).value z ≠ 0 → (recoveryEtaWindow K).value z = 1) ∧
    ((recoveryEtaWindow K).value z ≠ 0 →
      z 0 ∈ Ioo (1/2) 3 ∧ 1/4<z 1 ∧ 1/4<z 2 ∧ z 3<4*K ∧ z 4∈Ioo (1/8) 16) := by
  obtain ⟨hψ,hβ,hη⟩ := recovery_windows_valid hK
  refine ⟨?_,?_,?_,?_⟩
  · intro hz
    obtain ⟨h0,h1,h2,h3,h4⟩ := activationWeight_support hK hz
    exact (RecoveryWindow.value_one hψ) ⟨⟨h0.1.le,h0.2.le⟩,h1.le,h2.le,h3.le,⟨h4.1.le,h4.2.le⟩⟩
  · intro hz
    obtain ⟨h0,h1,h2,h3,h4⟩ := RecoveryWindow.value_support hψ hz
    exact (RecoveryWindow.value_one hβ) ⟨⟨h0.1.le,h0.2.le⟩,h1.le,h2.le,h3.le,⟨h4.1.le,h4.2.le⟩⟩
  · intro hz
    obtain ⟨h0,h1,h2,h3,h4⟩ := RecoveryWindow.value_support hβ hz
    exact (RecoveryWindow.value_one hη) ⟨⟨h0.1.le,h0.2.le⟩,h1.le,h2.le,h3.le,⟨h4.1.le,h4.2.le⟩⟩
  · exact RecoveryWindow.value_support hη

end YauGap.Recovery
