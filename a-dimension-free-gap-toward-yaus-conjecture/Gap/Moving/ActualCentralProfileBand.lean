module

public import Gap.Moving.MovingCentralProfile
public import Gap.Moving.ActualPrimitiveValue

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff NNReal Topology

namespace YauGap.Moving

/-- Unit-height primitive profile and a fixed central enlargement. -/
def actualCentralProfile (c₀ C₀ : ℝ) : ℝ → ℝ :=
  movingCentralProfile (c₀/192) (c₀/96) (4*C₀) (8*C₀)

/-- The original v-band lies on the plateau of the V-profile, and the
positive primitive profile lies in a fixed enlargement of the v-band. -/
theorem actual_central_profile_band {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {t c₀ C₀ : ℝ} (ht : 0 < t) (hTU : 2*t ≤ ε^2/32) (hc : 0 < c₀) (hcc : c₀ ≤ C₀)
    (hsmall : (768*C₀)*(2^52:ℝ)*t^48 ≤ 1) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let h := actualCentralProfile c₀ C₀
    let R := scalePrimitive v t x/s
    (x ∈ centralBand c₀ C₀ s v t → h R = 1) ∧
      (0 < h R → x ∈ centralBand (c₀/768) (768*C₀) s v t) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let h := actualCentralProfile c₀ C₀
  let R := scalePrimitive v t x/s
  let B := 768*C₀
  have hC₀ := hc.trans_le hcc
  have ha : c₀/192 < c₀/96 := by linarith only [hc]
  have hb₀ : 4*C₀ < 8*C₀ := by linarith only [hC₀]
  have hLower : v t x/96 ≤ scalePrimitive v t x :=
    (actual_primitive_value_budget hn p pair hs hε hb hM u q hq hq₀ hu ht hTU hx).2.2
  have hActive (hv : v t x ≤ B*s) : v t x ≤ scaleCeiling s t/(2^52:ℝ) := by
    rw [scaleCeiling]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2^52)).mpr
    apply (le_div_iff₀ (pow_pos ht 48)).mpr
    calc
      v t x*2^52*t^48 ≤ B*s*2^52*t^48 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (by norm_num)) (pow_nonneg ht.le _)
      _ = s*(B*2^52*t^48) := by ring
      _ ≤ s := mul_le_of_le_one_right hs.le hsmall
  have hUpper (hv : v t x ≤ B*s) : scalePrimitive v t x ≤ 4*v t x :=
    (actual_scale_primitive_active hn p pair hs hε hb hM u q hq hq₀ hu ht hTU hx (hActive hv)).2.2.2
  change (x ∈ centralBand c₀ C₀ s v t → h R = 1) ∧ (0 < h R → x ∈ centralBand (c₀/768) B s v t)
  constructor
  · intro hB
    have hv : v t x ≤ B*s := hB.2.trans (mul_le_mul_of_nonneg_right (by unfold B; linarith only [hC₀]) hs.le)
    have hL : c₀/96 ≤ R := by
      apply (le_div_iff₀ hs).mpr
      linarith only [hB.1,hLower]
    have hU : R ≤ 4*C₀ := by
      apply (div_le_iff₀ hs).mpr
      linarith only [hB.2,hUpper hv]
    exact movingCentralProfile_unit ha hb₀ ⟨hL,hU⟩
  · intro hh
    have hR : c₀/192 < R ∧ R < 8*C₀ := by
      constructor
      · by_contra! hg
        exact (lt_irrefl (0:ℝ)) ((movingCentralProfile_zero ha hb₀ (Or.inl hg)) ▸ hh)
      · by_contra! hg
        exact (lt_irrefl (0:ℝ)) ((movingCentralProfile_zero ha hb₀ (Or.inr hg)) ▸ hh)
    have hv : v t x ≤ B*s := by
      have hR' := (div_lt_iff₀ hs).mp hR.2
      unfold B
      linarith only [hLower,hR']
    have hL := (lt_div_iff₀ hs).mp hR.1
    exact ⟨by linarith only [hUpper hv,hL],hv⟩

end YauGap.Moving
