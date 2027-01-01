module

public import Gap.Endpoint.ActualObstacleComparison

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 500000 in
/-- The actual positive parts of the two obstacle responses satisfy (P:8).
The hypotheses use the two pointwise Bellman signs and the bounded (Xq)
from the mask construction. The comparison is across all moving zero sets. -/
theorem actual_signed_obstacle_resolvent_error (hn : 0 < n)
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) [IsFiniteMeasure (weighted ρ)]
    {s ε θ B : ℝ} (hs : 0 < s) (hε : 0 < ε) (hθ : 0 ≤ θ) (q uPos uNeg : RoundDomain n)
    (hZPos : ∀ᵐ x ∂weighted ρ, 0 ≤ obstacleZ p h s ε (q-uPos) x)
    (hZNeg : ∀ᵐ x ∂weighted ρ, 0 ≤ obstacleZ p h s ε (-q-uNeg) x)
    (hX : ∀ᵐ x ∂weighted ρ, |weightedH2X p h.1.continuous s q x| ≤ B) :
    let V := weightedH2Value p
    let c := Lp.const 2 (weighted ρ) (2 * θ)
    let GPos := Lp.posPart (V uPos - c)
    let GNeg := Lp.posPart (V uNeg - c)
    let P := obstacleValueResolvent hn p h hs (half_pos hε)
    (∀ᵐ x ∂weighted ρ, GPos x * GNeg x = 0 ∧ GPos x + GNeg x ≤ |V q x|) ∧
    (∀ᵐ x ∂weighted ρ, |P (GPos - GNeg) x - V q x| ≤
      2 * (V (q-uPos) x + V (-q-uNeg) x) + 2 * θ + (ε / 2) * B) := by
  let V := weightedH2Value p
  let Z := obstacleZ p h s ε
  let q₀ := V q
  let ep := q-uPos
  let em := -q-uNeg
  let c := Lp.const 2 (weighted ρ) (2 * θ)
  let GPos := Lp.posPart (V uPos - c)
  let GNeg := Lp.posPart (V uNeg - c)
  let G := GPos - GNeg
  let P := obstacleValueResolvent hn p h hs (half_pos hε)
  have hc : c =ᵐ[weighted ρ] fun _ => 2 * θ := Lp.coeFn_const 2 (weighted ρ) _
  have hresNonneg (e : RoundDomain n) (he : ∀ᵐ x ∂weighted ρ, 0 ≤ Z e x) :
      ∀ᵐ x ∂weighted ρ, 0 ≤ V e x := by
    have hz : ∀ᵐ x ∂weighted ρ, Z (-e) x ≤ 0 := by
      rw [map_neg]
      filter_upwards [he, Lp.coeFn_neg (Z e)] with x hx hnx
      rw [hnx]
      exact neg_nonpos.mpr hx
    have hv := obstacleZ_nonpos_implies_value_nonpos hn p h hs.le hε.le hz
    change ∀ᵐ x ∂weighted ρ, V (-e) x ≤ 0 at hv
    rw [map_neg] at hv
    filter_upwards [hv, Lp.coeFn_neg (V e)] with x hx hnx
    rw [hnx] at hx
    exact neg_nonpos.mp hx
  have hp : V ep =ᵐ[weighted ρ] fun x => q₀ x - V uPos x := by
    change V (q-uPos) =ᵐ[weighted ρ] _
    rw [map_sub]
    exact Lp.coeFn_sub q₀ (V uPos)
  have hm : V em =ᵐ[weighted ρ] fun x => -q₀ x - V uNeg x := by
    change V (-q-uNeg) =ᵐ[weighted ρ] _
    rw [map_sub, map_neg]
    filter_upwards [Lp.coeFn_sub (-q₀) (V uNeg), Lp.coeFn_neg q₀] with x hx hy
    rw [hx, Pi.sub_apply, hy]
    rfl
  have hClipped : ∀ᵐ x ∂weighted ρ, GPos x * GNeg x = 0 ∧ GPos x + GNeg x ≤ |q₀ x| ∧
      |(G - q₀) x| ≤ V ep x + V em x + 2 * θ := by
    filter_upwards [hresNonneg ep hZPos, hresNonneg em hZNeg, hp, hm, hc,
      Lp.coeFn_posPart (V uPos - c), Lp.coeFn_posPart (V uNeg - c),
      Lp.coeFn_sub (V uPos) c, Lp.coeFn_sub (V uNeg) c, Lp.coeFn_sub GPos GNeg,
      Lp.coeFn_sub G q₀] with x hp0 hm0 hpe hme hce hgcPos hgcNeg hup hum hG hD
    have hp' : V uPos x = q₀ x - V ep x := by linarith only [hpe]
    have hm' : V uNeg x = -q₀ x - V em x := by linarith only [hme]
    have h₁ : GPos x = max (q₀ x - V ep x - 2 * θ) 0 := by
      rw [hgcPos, hup, Pi.sub_apply, hce, hp']
    have h₂ : GNeg x = max (-q₀ x - V em x - 2 * θ) 0 := by
      rw [hgcNeg, hum, Pi.sub_apply, hce, hm']
    rw [hD, Pi.sub_apply, hG, Pi.sub_apply, h₁, h₂]
    exact two_sign_obstacle_clipping hp0 hm0 hθ
  have hmajor : ∀ᵐ x ∂weighted ρ, |(G-q₀) x| ≤ (V ep + V em + c) x := by
    filter_upwards [hClipped, Lp.coeFn_add (V ep + V em) c, Lp.coeFn_add (V ep) (V em), hc]
      with x hx he hh hce
    rw [he, Pi.add_apply, hh, Pi.add_apply,hce]
    exact hx.2.2
  have hu : ∀ᵐ x ∂weighted ρ, (G-q₀) x ≤ (V ep + V em + c) x :=
    hmajor.mono fun _ hx => (le_abs_self _).trans hx
  have hl : ∀ᵐ x ∂weighted ρ, (-(G-q₀)) x ≤ (V ep + V em + c) x := by
    filter_upwards [hmajor,Lp.coeFn_neg (G-q₀)] with x hx hn
    rw [hn]
    exact (neg_le_abs _).trans hx
  have hupper := obstacleValueResolvent_mono hn p h hs (half_pos hε) hu
  have hlower := obstacleValueResolvent_mono hn p h hs (half_pos hε) hl
  change ∀ᵐ x ∂weighted ρ, P (G-q₀) x ≤ P (V ep + V em + c) x at hupper
  change ∀ᵐ x ∂weighted ρ, P (-(G-q₀)) x ≤ P (V ep + V em + c) x at hlower
  have hconst : P c = c := obstacleValueResolvent_const hn p h hs (half_pos hε) _
  rw [map_sub, map_add, map_add, hconst] at hupper
  rw [map_neg, map_sub, map_add, map_add, hconst] at hlower
  have hResP := obstacleValueResolvent_residual_le_twice hn p h hs hε ep hZPos
  have hResM := obstacleValueResolvent_residual_le_twice hn p h hs hε em hZNeg
  have hPert := obstacleValueResolvent_perturbation hn p h hs (half_pos hε) q hX
  constructor
  · exact hClipped.mono fun _ hx => ⟨hx.1,hx.2.1⟩
  · filter_upwards [hupper, hlower, Lp.coeFn_sub (P G) (P q₀),
      Lp.coeFn_neg (P G-P q₀), Lp.coeFn_add (P (V ep)+P (V em)) c,
      Lp.coeFn_add (P (V ep)) (P (V em)), hc, hResP, hResM, hPert]
      with x hu hl hs₂ hn₂ ha₂ ha₁ hc₂ hp hm ht
    rw [hs₂, Pi.sub_apply, ha₂, Pi.add_apply, ha₁, Pi.add_apply, hc₂] at hu
    rw [hn₂, Pi.neg_apply, hs₂, Pi.sub_apply, ha₂, Pi.add_apply,
      ha₁, Pi.add_apply, hc₂] at hl
    have hAb : |P G x - P q₀ x| ≤ 2 * (V ep x + V em x) + 2 * θ :=
      abs_le.mpr ⟨by linarith only [hl,hp,hm], by linarith only [hu,hp,hm]⟩
    change |P G x - q₀ x| ≤ _
    calc
      _ ≤ |P G x - P q₀ x| + |P q₀ x - q₀ x| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (P G x - P q₀ x) (P q₀ x - q₀ x)
      _ ≤ _ := add_le_add hAb ht

end YauGap.Endpoint
