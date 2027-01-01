module

public import Gap.Moving.CrossingJets
public import Gap.Moving.ActualCrossingDerivative

@[expose] public noncomputable section

open Filter Set InnerProductSpace
open scoped Topology InnerProductSpace

namespace YauGap.Moving

/-- A genuine spatial germ of the logarithm of the square-root crossing
time. Its restriction agrees with the crossing whenever it is inside the
allowed time range, including at the cutoff. -/
theorem actual_central_crossing_log_germ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {t α T : ℝ} (ht : t ∈ Ioc 0 T) (hTU : 2*T ≤ ε^2/32)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (c : ℝ × Amb n → ℝ) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    (∀ y, ‖y‖ = Real.sqrt n → ∀ l ∈ Ioc 0 T, v l y = α*s → c (α,y) = l) →
    v t x ≤ scaleCeiling s t/(2^52:ℝ) → v t x = α*s →
    ∃ f : Amb n → ℝ, f x = t ∧
      (∀ᶠ y in 𝓝 x, v (f y) y = α*s) ∧
      (∀ᶠ y in 𝓝 x, ‖y‖ = Real.sqrt n → f y ∈ Ioc 0 T → c (α,y) = f y) ∧
      HasFDerivAt f (-(deriv (fun l => v l x) t)⁻¹ • fderiv ℝ (v t) x) x ∧
      ‖gradS (Real.sqrt ∘ f) x‖ ≤ 136 ∧
      gradS (Real.log ∘ Real.sqrt ∘ f) x =
        -(1/(2*t*movingScaleTimeJet v (t,x))) • movingScaleSpaceJet v (t,x) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  change (∀ y, ‖y‖ = Real.sqrt n → ∀ l ∈ Ioc 0 T, v l y = α*s → c (α,y) = l) → _ → _ → _
  intro hc hAct hEq
  have htU : 2*t ≤ ε^2/32 := (mul_le_mul_of_nonneg_left ht.2 (by norm_num)).trans hTU
  have htU' : t < ε^2/32 := by have := ht.1; linarith only [this,htU]
  obtain ⟨f,hf,hLevel,hDer,hSq⟩ := actual_central_crossing_derivative hn p pair hs hε hb hM
    u q hq hq₀ hu ht.1 htU hx hAct hEq
  have hLoc : ∀ᶠ y in 𝓝 x, ‖y‖ = Real.sqrt n → f y ∈ Ioc 0 T → c (α,y) = f y :=
    hLevel.mono fun y he hy hfT => hc y hy (f y) hfT he
  let d := deriv (fun l => v l x) t
  have hJets := actual_movingScale_joint_jets hn p pair (b := b) hs hε hM u q hq hu ht.1 htU' x
  change HasFDerivAt f (-(d⁻¹) • fderiv ℝ (v t) x) x at hDer
  refine ⟨f,hf,hLevel,hLoc,hDer,hSq,?_⟩
  have hS := (Real.hasDerivAt_sqrt (show f x ≠ 0 by rw [hf]; exact ht.1.ne')).comp_hasFDerivAt x hDer
  have hL := (Real.hasDerivAt_log (show Real.sqrt (f x) ≠ 0 by rw [hf]; exact (Real.sqrt_pos.2 ht.1).ne')).comp_hasFDerivAt x hS
  change gradS (Real.log ∘ Real.sqrt ∘ f) x =
    -(1/(2*t*movingScaleTimeJet v (t,x))) • movingScaleSpaceJet v (t,x)
  rw [hJets.1,hJets.2]
  unfold gradS gradient
  rw [hL.fderiv,hf,smul_smul,smul_smul,map_smul,map_smul]
  congr 1
  have hR := Real.sqrt_pos.2 ht.1
  change ((Real.sqrt t)⁻¹*(1/(2*Real.sqrt t)))* -(d⁻¹) = -(1/(2*t*d))
  rw [mul_assoc]
  simp only [one_div,mul_neg,← mul_inv]
  congr 2
  ring_nf
  rw [Real.sq_sqrt ht.1.le,mul_comm t d]

/-- For an interior crossing, the germ agrees with the actual crossing
throughout a neighborhood in the sphere. -/
theorem actual_central_crossing_log_derivative {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {t α T : ℝ} (ht : t ∈ Ioo 0 T) (hTU : 2*T ≤ ε^2/32)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (c : ℝ × Amb n → ℝ) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    (∀ y, ‖y‖ = Real.sqrt n → ∀ l ∈ Ioc 0 T, v l y = α*s → c (α,y) = l) →
    v t x ≤ scaleCeiling s t/(2^52:ℝ) → v t x = α*s →
    ∃ f : Amb n → ℝ, f x = t ∧
      (∀ᶠ y in 𝓝 x, ‖y‖ = Real.sqrt n → c (α,y) = f y) ∧
      ‖gradS (Real.sqrt ∘ f) x‖ ≤ 136 ∧
      gradS (Real.log ∘ Real.sqrt ∘ f) x =
        -(1/(2*t*movingScaleTimeJet v (t,x))) • movingScaleSpaceJet v (t,x) := by
  intro v hc hAct hEq
  obtain ⟨f,hf,_,hLoc,hDer,hSq,hLog⟩ := actual_central_crossing_log_germ hn p pair hs hε hb hM u q
    hq hq₀ hu ⟨ht.1,ht.2.le⟩ hTU hx c hc hAct hEq
  have hF : f ⁻¹' Ioo 0 T ∈ 𝓝 x :=
    hDer.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (show 0 < f x by rw [hf]; exact ht.1)
      (show f x < T by rw [hf]; exact ht.2))
  have hLoc' : ∀ᶠ y in 𝓝 x, ‖y‖ = Real.sqrt n → c (α,y) = f y := by
    filter_upwards [hLoc,hF] with y h₁ h₂ hy
    change f y ∈ Ioo 0 T at h₂
    exact h₁ hy ⟨h₂.1,h₂.2.le⟩
  exact ⟨f,hf,hLoc',hSq,hLog⟩

end YauGap.Moving
