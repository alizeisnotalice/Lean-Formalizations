module

public import Gap.Recovery.PhysicalRecoveryBoundedChain
public import Gap.Angular.WeakSobolevProduct

@[expose] public noncomputable section

namespace YauGap.Recovery

open Geometry Endpoint Moving Selection MeasureTheory Set Filter
open scoped ContDiff Topology

variable {n : ℕ}

structure RecoveryFactorJet (n : ℕ) where
  value : Amb n → ℝ
  gradient : Amb n → Amb n
  isJet : VolumeHOne value gradient
  bounds : ∀ x, value x ∈ Icc (0:ℝ) 1

def RecoveryFactorJet.mul (u v : RecoveryFactorJet n) : RecoveryFactorJet n where
  value := u.value*v.value
  gradient x := v.value x • u.gradient x+u.value x • v.gradient x
  isJet := volumeHOne_mul_bounded u.isJet v.isJet (by norm_num) (by norm_num)
    (ae_of_all _ fun x => (abs_of_nonneg (u.bounds x).1).symm ▸ (u.bounds x).2)
    (ae_of_all _ fun x => (abs_of_nonneg (v.bounds x).1).symm ▸ (v.bounds x).2)
  bounds x := ⟨mul_nonneg (u.bounds x).1 (v.bounds x).1,
    (mul_le_of_le_one_right (u.bounds x).1 (v.bounds x).2).trans (u.bounds x).2⟩

def RecoveryFactorJet.profile {v : Amb n → ℝ} {dv : Amb n → Amb n}
    (hv : VolumeHOne v dv) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hB : ∀ x, f x ∈ Icc (0:ℝ) 1)
    {D : ℝ} (hD : 0 ≤ D) (hDer : ∀ x, |deriv f x| ≤ D) : RecoveryFactorJet n where
  value x := f (v x)
  gradient x := deriv f (v x) • dv x
  isJet := volumeHOne_comp_scalar_bounded hv hf
    (fun x => (abs_of_nonneg (hB x).1).symm ▸ (hB x).2) hD hDer
  bounds x := hB (v x)

def RecoveryFactorJet.plateau {v : Amb n → ℝ} {dv : Amb n → Amb n}
    (hv : VolumeHOne v dv) {a b c d : ℝ} (hab : a < b) (hcd : c < d) : RecoveryFactorJet n where
  value x := activationPlateau a b c d (v x)
  gradient x := deriv (activationPlateau a b c d) (v x) • dv x
  isJet := volumeHOne_comp_smooth_compact hv (activationPlateau_smooth ..) (activationPlateau_compact hab hcd)
  bounds x := activationPlateau_between .. 

def RecoveryFactorJet.rising {v : Amb n → ℝ} {dv : Amb n → Amb n}
    (hv : VolumeHOne v dv) {a b : ℝ} (hab : a < b) : RecoveryFactorJet n where
  value x := risingCutoff a b (v x)
  gradient x := deriv (risingCutoff a b) (v x) • dv x
  isJet := recovery_rising_jet hab hv
  bounds x := ⟨risingCutoff_nonneg _ _ _,risingCutoff_le_one _ _ _⟩

def RecoveryFactorJet.descending {v : Amb n → ℝ} {dv : Amb n → Amb n}
    (hv : VolumeHOne v dv) {a b : ℝ} (hab : a < b) : RecoveryFactorJet n where
  value x := 1-risingCutoff a b (v x)
  gradient x := deriv (fun y => 1-risingCutoff a b y) (v x) • dv x
  isJet := recovery_descending_jet hab hv
  bounds x := ⟨sub_nonneg.mpr (risingCutoff_le_one _ _ _),sub_le_self _ (risingCutoff_nonneg _ _ _)⟩

/-- Exact product of the physical five coordinate first jets. -/
def RecoveryWindow.jet (w : RecoveryWindow) (hw : w.Valid)
    (c : Amb n → Fin 5 → ℝ) (dc : Amb n → Fin 5 → Amb n)
    (hC : ∀ i,VolumeHOne (fun x => c x i) (fun x => dc x i)) : RecoveryFactorJet n :=
  let u := RecoveryFactorJet.plateau (hC 0) hw.1 hw.2.1
  let v := RecoveryFactorJet.rising (hC 1) hw.2.2.1
  let z := RecoveryFactorJet.rising (hC 2) hw.2.2.1
  let m := RecoveryFactorJet.descending (hC 3) hw.2.2.2.1
  let t := RecoveryFactorJet.plateau (hC 4) hw.2.2.2.2.1 hw.2.2.2.2.2
  ((((u.mul (v.mul v)).mul (z.mul z)).mul (m.mul m)).mul t)

theorem RecoveryWindow.jet_value (w : RecoveryWindow) (hw : w.Valid)
    (c : Amb n → Fin 5 → ℝ) (dc : Amb n → Fin 5 → Amb n)
    (hC : ∀ i,VolumeHOne (fun x => c x i) (fun x => dc x i)) (x : Amb n) :
    (w.jet hw c dc hC).value x = w.value (c x) := by
  simp only [RecoveryWindow.jet,RecoveryFactorJet.mul,RecoveryFactorJet.plateau,RecoveryFactorJet.rising,
    RecoveryFactorJet.descending,RecoveryWindow.value,Pi.mul_apply,pow_two]

/-- The actual product derivative is Borel jointly in time, provided
the original coordinate jets are Borel. The proof term is not used to
choose any of the coordinate representatives. -/
theorem RecoveryWindow.jet_gradient_measurable (w : RecoveryWindow) (hw : w.Valid)
    (c : ℝ → Amb n → Fin 5 → ℝ) (dc : ℝ → Amb n → Fin 5 → Amb n)
    (hC : ∀ t i,VolumeHOne (fun x => c t x i) (fun x => dc t x i))
    (hc : ∀ i, Measurable (fun z : ℝ × Amb n => c z.1 z.2 i))
    (hd : ∀ i, Measurable (fun z : ℝ × Amb n => dc z.1 z.2 i)) :
    Measurable (fun z : ℝ × Amb n => (w.jet hw (c z.1) (dc z.1) (hC z.1)).gradient z.2) := by
  have hp (a b d e : ℝ) : Measurable (deriv (activationPlateau a b d e)) :=
    ((show ContDiff ℝ ((∞ : ℕ∞ω)+1) (activationPlateau a b d e) by
      simpa using activationPlateau_smooth a b d e).deriv').continuous.measurable
  have hr (a b : ℝ) : Measurable (deriv (risingCutoff a b)) :=
    ((show ContDiff ℝ ((∞ : ℕ∞ω)+1) (risingCutoff a b) by
      simpa using risingCutoff_smooth a b).deriv').continuous.measurable
  have hrd (a b : ℝ) : Measurable (deriv (fun y => 1-risingCutoff a b y)) := by
    have h : ContDiff ℝ ∞ (fun y => 1-risingCutoff a b y) := contDiff_const.sub (risingCutoff_smooth a b)
    exact ((show ContDiff ℝ ((∞ : ℕ∞ω)+1) (fun y => 1-risingCutoff a b y) by simpa using h).deriv').continuous.measurable
  let A₀ := fun z : ℝ × Amb n => activationPlateau w.a₀ w.a₁ w.a₂ w.a₃ (c z.1 z.2 0)
  let A₁ := fun z : ℝ × Amb n => risingCutoff w.b₀ w.b₁ (c z.1 z.2 1)
  let A₂ := fun z : ℝ × Amb n => risingCutoff w.b₀ w.b₁ (c z.1 z.2 2)
  let A₃ := fun z : ℝ × Amb n => 1-risingCutoff w.m₀ w.m₁ (c z.1 z.2 3)
  let A₄ := fun z : ℝ × Amb n => activationPlateau w.t₀ w.t₁ w.t₂ w.t₃ (c z.1 z.2 4)
  let D₀ := fun z : ℝ × Amb n => deriv (activationPlateau w.a₀ w.a₁ w.a₂ w.a₃) (c z.1 z.2 0) • dc z.1 z.2 0
  let D₁ := fun z : ℝ × Amb n => deriv (risingCutoff w.b₀ w.b₁) (c z.1 z.2 1) • dc z.1 z.2 1
  let D₂ := fun z : ℝ × Amb n => deriv (risingCutoff w.b₀ w.b₁) (c z.1 z.2 2) • dc z.1 z.2 2
  let D₃ := fun z : ℝ × Amb n => deriv (fun y => 1-risingCutoff w.m₀ w.m₁ y) (c z.1 z.2 3) • dc z.1 z.2 3
  let D₄ := fun z : ℝ × Amb n => deriv (activationPlateau w.t₀ w.t₁ w.t₂ w.t₃) (c z.1 z.2 4) • dc z.1 z.2 4
  have hA₀ : Measurable A₀ := (activationPlateau_smooth ..).continuous.measurable.comp (hc 0)
  have hA₁ : Measurable A₁ := (risingCutoff_smooth ..).continuous.measurable.comp (hc 1)
  have hA₂ : Measurable A₂ := (risingCutoff_smooth ..).continuous.measurable.comp (hc 2)
  have hA₃ : Measurable A₃ := measurable_const.sub ((risingCutoff_smooth ..).continuous.measurable.comp (hc 3))
  have hA₄ : Measurable A₄ := (activationPlateau_smooth ..).continuous.measurable.comp (hc 4)
  have hD₀ : Measurable D₀ := ((hp ..).comp (hc 0)).smul (hd 0)
  have hD₁ : Measurable D₁ := ((hr ..).comp (hc 1)).smul (hd 1)
  have hD₂ : Measurable D₂ := ((hr ..).comp (hc 2)).smul (hd 2)
  have hD₃ : Measurable D₃ := ((hrd ..).comp (hc 3)).smul (hd 3)
  have hD₄ : Measurable D₄ := ((hp ..).comp (hc 4)).smul (hd 4)
  let X₁ := fun z => (A₁ z*A₁ z) • D₀ z+A₀ z • (A₁ z • D₁ z+A₁ z • D₁ z)
  let X₂ := fun z => (A₂ z*A₂ z) • X₁ z+(A₀ z*(A₁ z*A₁ z)) • (A₂ z • D₂ z+A₂ z • D₂ z)
  let X₃ := fun z => (A₃ z*A₃ z) • X₂ z+(A₀ z*(A₁ z*A₁ z)*(A₂ z*A₂ z)) • (A₃ z • D₃ z+A₃ z • D₃ z)
  have hX₁ : Measurable X₁ := ((hA₁.mul hA₁).smul hD₀).add (hA₀.smul ((hA₁.smul hD₁).add (hA₁.smul hD₁)))
  have hX₂ : Measurable X₂ := ((hA₂.mul hA₂).smul hX₁).add
    ((hA₀.mul (hA₁.mul hA₁)).smul ((hA₂.smul hD₂).add (hA₂.smul hD₂)))
  have hX₃ : Measurable X₃ := ((hA₃.mul hA₃).smul hX₂).add
    (((hA₀.mul (hA₁.mul hA₁)).mul (hA₂.mul hA₂)).smul ((hA₃.smul hD₃).add (hA₃.smul hD₃)))
  exact (hA₄.smul hX₃).add ((((hA₀.mul (hA₁.mul hA₁)).mul (hA₂.mul hA₂)).mul (hA₃.mul hA₃)).smul hD₄)

end YauGap.Recovery
