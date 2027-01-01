module

public import Gap.Angular.ActualClippingMajorant

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection
open scoped ENNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

private theorem physical_resolvent_preserves_interval
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s)
    {l u : ℝ} (f : Lp ℝ 2 (weighted ρ))
    (hf : ∀ᵐ x ∂weighted ρ, f x ∈ Icc l u) :
    ∀ᵐ x ∂weighted ρ, weightedPhysicalResolvent hn p h.1.continuous hs f x ∈ Icc l u := by
  let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let P := weightedPhysicalResolvent hn p h.1.continuous hs
  let one := Lp.const 2 (weighted ρ) (1 : ℝ)
  let L := Lp.const 2 (weighted ρ) l
  let U := Lp.const 2 (weighted ρ) u
  have hOne : P one = one := weighted_resolvent_one hn h p hs
  have hC (c : ℝ) : P (Lp.const 2 (weighted ρ) c) = Lp.const 2 (weighted ρ) c := by
    have hscl : Lp.const 2 (weighted ρ) c = c • one := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_const 2 (weighted ρ) c, Lp.coeFn_smul c one,
        Lp.coeFn_const 2 (weighted ρ) (1 : ℝ)] with x hx hc h1
      rw [hx,hc,Pi.smul_apply,show one x=1 from h1,smul_eq_mul,mul_one]
      rfl
    rw [hscl,map_smul,hOne]
  have hl : ∀ᵐ x ∂weighted ρ, L x ≤ f x := by
    filter_upwards [hf,Lp.coeFn_const 2 (weighted ρ) l] with x hx hL
    rw [show L x = l from hL]
    exact hx.1
  have hu : ∀ᵐ x ∂weighted ρ, f x ≤ U x := by
    filter_upwards [hf,Lp.coeFn_const 2 (weighted ρ) u] with x hx hU
    exact hx.2.trans_eq hU.symm
  have hLow := weightedPhysicalResolvent_mono_ae hn p h hs hl
  have hUp := weightedPhysicalResolvent_mono_ae hn p h hs hu
  change ∀ᵐ x ∂weighted ρ, P L x ≤ P f x at hLow
  change ∀ᵐ x ∂weighted ρ, P f x ≤ P U x at hUp
  rw [show P L=L from hC l] at hLow
  rw [show P U=U from hC u] at hUp
  filter_upwards [hLow,hUp,Lp.coeFn_const 2 (weighted ρ) l,Lp.coeFn_const 2 (weighted ρ) u]
    with x hLow hUp hL hU
  change l ≤ P f x ∧ P f x ≤ u
  rw [show l = L x from hL.symm,show u = U x from hU.symm]
  exact ⟨hLow,hUp⟩

/-- The physical amplitude majorant has a positive lower bound.
Bounded original response inputs give a finite upper bound, so the
reciprocal is admissible in the closed volume first-jet graph. -/
theorem actual_majorant_bounded_away_from_zero
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s)
    (a b c : RoundDomain n) {B : ℝ}
    (ha : ∀ᵐ x ∂weighted ρ, |weightedH2Value p a x| ≤ B)
    (hb : ∀ᵐ x ∂weighted ρ, |weightedH2Value p b x| ≤ B)
    (hc : ∀ᵐ x ∂weighted ρ, |weightedH2Value p c x| ≤ B) :
    ∀ᵐ x ∂round n, roundH2Value (actualAmplitudeMajorant hn p h hs a b c) x ∈ Icc 1 (1+6*B) := by
  let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let P := weightedPhysicalResolvent hn p h.1.continuous hs
  let V := weightedH2Value p
  let a₀ := absoluteWeighted (V a)
  let b₀ := absoluteWeighted (V b)
  let c₀ := absoluteWeighted (V c)
  let M := actualAmplitudeMajorant hn p h hs a b c
  let one := Lp.const 2 (weighted ρ) (1:ℝ)
  let input := one+(a₀+(2:ℝ) • b₀+c₀)+P a₀+P (P a₀)
  have hAbs {q : RoundDomain n} (hq : ∀ᵐ x ∂weighted ρ, |V q x| ≤ B) :
      ∀ᵐ x ∂weighted ρ, absoluteWeighted (V q) x ∈ Icc 0 B := by
    filter_upwards [hq,absoluteWeighted_ae (V q)] with x hx hz
    exact ⟨hz ▸ abs_nonneg _,hz ▸ hx⟩
  have ha₀ : ∀ᵐ x ∂weighted ρ, a₀ x ∈ Icc 0 B := hAbs ha
  have ha₁ : ∀ᵐ x ∂weighted ρ, P a₀ x ∈ Icc 0 B :=
    physical_resolvent_preserves_interval hn p h hs _ ha₀
  have ha₂ : ∀ᵐ x ∂weighted ρ, P (P a₀) x ∈ Icc 0 B :=
    physical_resolvent_preserves_interval hn p h hs _ ha₁
  have hIn : ∀ᵐ x ∂weighted ρ, input x ∈ Icc 1 (1+6*B) := by
    filter_upwards [ha₀,hAbs hb,hAbs hc,ha₁,ha₂,Lp.coeFn_const 2 (weighted ρ) (1:ℝ),
      Lp.coeFn_add (one+(a₀+(2:ℝ) • b₀+c₀)+P a₀) (P (P a₀)),
      Lp.coeFn_add (one+(a₀+(2:ℝ) • b₀+c₀)) (P a₀),
      Lp.coeFn_add one (a₀+(2:ℝ) • b₀+c₀),
      Lp.coeFn_add (a₀+(2:ℝ) • b₀) c₀,Lp.coeFn_add a₀ ((2:ℝ) • b₀),
      Lp.coeFn_smul (2:ℝ) b₀] with x xa xb xc x1 x2 xo h1 h2 h3 h4 h5 h6
    change b₀ x ∈ Icc 0 B at xb
    change c₀ x ∈ Icc 0 B at xc
    change one x = 1 at xo
    simp only [input,h1,h2,h3,h4,h5,h6,Pi.add_apply,Pi.smul_apply,smul_eq_mul,xo,mem_Icc]
    exact ⟨by linarith only [xa.1,xb.1,xc.1,x1.1,x2.1],
      by linarith only [xa.2,xb.2,xc.2,x1.2,x2.2]⟩
  have hB : ∀ᵐ x ∂weighted ρ, V M x ∈ Icc 1 (1+6*B) :=
    physical_resolvent_preserves_interval hn p h hs input hIn
  have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  filter_upwards [hAC.ae_le hB,hAC.ae_le (p.volumeToWeighted_ae (roundH2Value M))]
    with x hx hy
  exact hy ▸ hx

end YauGap.Endpoint
