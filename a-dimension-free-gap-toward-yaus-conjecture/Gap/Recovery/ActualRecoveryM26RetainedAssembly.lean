module

public import Gap.Recovery.ActualRecoveryM26RetainedSupport
public import Gap.Recovery.ActualRecoveryM26SelectedLimit

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit
open scoped ContDiff NNReal ENNReal Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A}
  {s : ℝ} {hs : 0 < s} {a : Amb n → ℝ} {ha : ContDiff ℝ ∞ a} {L₀ : NNReal}

set_option maxHeartbeats 2000000 in
/-- The original M:26 finite-list budgets, actual same activated law, larger
physical cutoff, positive and negative signed charge. The constants are
fixed by the chosen base order and global majorant cutoff before the list. -/
theorem actual_recovery_M26_retained_assembly
    (O : CommonOrderObstacleFamily hn p pair hs ha L₀) {j J : ℕ} (hj : j ∈ Finset.Icc 2 J)
    (b d : SmoothSphereTests n)
    (hab : weightedH2X p pair.1.continuous s (smoothGraphMap n ⟨a,ha⟩) =
      weightedH2Value p (smoothGraphMap n b))
    (hbd : weightedH2X p pair.1.continuous s (smoothGraphMap n b) =
      weightedH2Value p (smoothGraphMap n d))
    (hCharge : ∀ x, ‖x‖ = Real.sqrt n → ρ x*b.val x = -s*lapS a x)
    (c : ℕ → ℝ) (hc : ∀ j, 0 < c j)
    (I : Finset ℕ) (hN : ∀ i∈I, i < O.N j)
    (hq : ∀ i∈I, ∃ z ∈ commonOrderIndices J i O.N, weightedH2Value p (O.source z).q ≠ 0)
    {T K : ℝ} (hK : 0 < K)
    (Q : ℕ → CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))
    (hQ : ∀ i (hi : i∈I), Q i = (O.physicalSources J i c hc (hq i hi)).pruneZero)
    (hTU : ∀ i∈I, 2*T ≤ (Q i).U)
    (hPos : ∀ i∈I, 0 < weighted ρ (O.retainedMarker j i
      (weightedH2Value p (actualAmplitudeMajorant hn p pair hs (smoothGraphMap n ⟨a,ha⟩)
        (smoothGraphMap n b) (smoothGraphMap n d))) K)) :
    let M := weightedH2Value p (actualAmplitudeMajorant hn p pair hs (smoothGraphMap n ⟨a,ha⟩)
        (smoothGraphMap n b) (smoothGraphMap n d))
    let ctx := fun i => O.retainedContext j i M (Q i)
    let R := actualRecoveryList pair hs a b.val ha (SmoothSphereTests.smooth b) hCharge I T K ctx
      (fun i => O.retainedContext_measurable j i M (Q i))
    let W := fun i (_t : ℝ) => (Q i).weight
    let η := fun i t x => (recoveryEtaWindow K).value (ctx i t x)
    let g := R.localRecoveryCharge η
    let err := R.localRecoveryError η
    let H := ENNReal.ofReal (8*Real.log 128 + Real.log ((2^52:ℝ)*128)/48)
    (recoveryBracket I R.weight T (fun i t =>
      ∫⁻ x, ENNReal.ofReal (|g i t x| + (g i t x)^2/W i t x) ∂weighted ρ) ≤
      ENNReal.ofReal (4*K+(4*K)^2/(c j*(3/16:ℝ)^4)) *
        ((5:ℝ≥0∞)*H*∫⁻ x, ENNReal.ofReal (16*a x^2) ∂weighted ρ)) ∧
    (recoveryBracket I R.weight T (fun i t => err i t univ) ≤
      (5:ℝ≥0∞)*H*∫⁻ x, ENNReal.ofReal (4 * |a x| * |b.val x-a x|) ∂weighted ρ) ∧
    (∀ i t, ENNReal.ofReal (1/2:ℝ) • R.patch i t ≤
      (weighted ρ).withDensity (fun x => ENNReal.ofReal (max (g i t x) 0)) + err i t ∧
      (∫⁻ x, ENNReal.ofReal (max (-g i t x) 0) ∂weighted ρ) ≤ err i t univ) := by
  intro M ctx R W η g err H
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  have hEtaM (i : ℕ) : Measurable (Function.uncurry (η i)) :=
    ((recoveryEtaWindow K).value_smooth.continuous.measurable).comp
      (O.retainedContext_measurable j i M (Q i))
  have hAmp (i : ℕ) (hi : i∈I) (t : ℝ) (x : Amb n) (_hx : ‖x‖ = Real.sqrt n) (hη : 0 < η i t x) :
      a x / amplitudeLevel i ∈ Icc (1/4:ℝ) 6 ∧
      x ∈ centralBand (1/8) 16 s (Q i).scale t := by
    have ho := (recovery_windows_nested hK (ctx i t x)).2.2.2 hη.ne'
    have h0 : a x/amplitudeLevel i ∈ Ioo (1/2:ℝ) 3 := ho.1
    have h4 : (Q i).scale t x/s ∈ Ioo (1/8:ℝ) 16 := ho.2.2.2.2
    exact ⟨⟨by linarith only [h0.1],by linarith only [h0.2]⟩,
      ⟨(le_div_iff₀ hs).mp h4.1.le,(div_le_iff₀ hs).mp h4.2.le⟩⟩
  have hCut (i : ℕ) (hi : i∈I) (t : ℝ) : ∀ᵐ x ∂weighted ρ,
      η i t x ∈ Icc (0:ℝ) 1 ∧
      (0 < η i t x → c j*(3/16:ℝ)^4 ≤ W i t x ∧ |R.b i x| ≤ 4*K) := by
    have h := actual_recovery_eta_retained_support O hj (hN i hi) b d hab hbd c hc
      (hq i hi) hK (hPos i hi)
    have h' := h.2.2.2 t
    filter_upwards [h'] with x hx
    refine ⟨(recoveryEtaWindow K).value_between (ctx i t x),?_⟩
    intro hη
    change c j*(3/16:ℝ)^4 ≤ (Q i).weight x ∧ |(amplitudeLevel i)⁻¹*b.val x| ≤ 4*K
    change 0 < (recoveryEtaWindow K).value (O.retainedContext j i M (Q i) t x) at hη
    rw [hQ i hi] at hη ⊢
    exact hx hη
  have hWpos : 0 < c j*(3/16:ℝ)^4 := mul_pos (hc j) (by norm_num)
  have hBound :=
    actual_recovery_M26_charge_total R rfl rfl Q a ha (fun _ => rfl) η W hEtaM hTU hAmp
      hWpos (by positivity : 0 ≤ 4*K) hCut
  have hErr := actual_recovery_M26_overlap R rfl rfl Q a b.val ha
    (SmoothSphereTests.smooth b) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      η hEtaM (fun i t x _ => (recoveryEtaWindow K).value_between (ctx i t x)) hTU hAmp
  refine ⟨hBound,hErr,?_⟩
  intro i t
  have hEq (x : Amb n) : R.f i x = ctx i t x 0 := by
    change (amplitudeLevel i)⁻¹*a x = a x/amplitudeLevel i
    rw [div_eq_mul_inv,mul_comm]
  have hB (x : Amb n) (_hx : ‖x‖ = Real.sqrt n) :
      η i t x ∈ Icc (0:ℝ) 1 ∧ R.a i (t,x) ∈ Icc (0:ℝ) 1 := by
    refine ⟨(recoveryEtaWindow K).value_between (ctx i t x),?_⟩
    change (activatedFactor K (ctx i t x))^2 ∈ Icc (0:ℝ) 1
    exact ⟨sq_nonneg _,pow_le_one₀ (risingCutoff_nonneg ..) (risingCutoff_le_one ..)⟩
  have hP (x : Amb n) (_hx : ‖x‖ = Real.sqrt n) (hη : 0 < η i t x) : 0 ≤ R.f i x := by
    rw [hEq]
    exact (by norm_num : (0:ℝ)≤1/2).trans
      ((recovery_windows_nested hK (ctx i t x)).2.2.2 hη.ne').1.1.le
  have hA (x : Amb n) (_hx : ‖x‖ = Real.sqrt n) (hp : 0 < R.a i (t,x)) :
      η i t x = 1 ∧ (1/2:ℝ) ≤ R.f i x := by
    have hw : activationWeight K (ctx i t x) ≠ 0 := by
      intro hz
      change 0 < (activatedFactor K (ctx i t x))^2 at hp
      rw [activatedFactor,hz,risingCutoff_zero (by norm_num : (1:ℝ)/3<2/3)
        (by norm_num : (0:ℝ)≤1/3)] at hp
      norm_num at hp
    have hn := recovery_windows_nested hK (ctx i t x)
    have hPsi := hn.1 hw
    have hBeta := hn.2.1 (by rw [hPsi]; norm_num)
    refine ⟨hn.2.2.1 (by rw [hBeta]; norm_num),?_⟩
    rw [hEq]
    exact (by norm_num : (1/2:ℝ)≤3/4).trans (activationWeight_support hK hw).1.1.le
  exact R.localRecoveryCharge_domination hEtaM i t (by norm_num) hB hP hA

end YauGap.Recovery
