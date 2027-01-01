module

public import Gap.Moving.HighErrorMoments
public import Gap.Moving.ActualHighBandPair

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace YauGap.Moving

/-- The high-level tail has both Mellin moments needed by the normal
and tangential components of the omitted primitive. -/
theorem actual_high_band_heat_source_moment {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {c₀ C₀ t : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t)
    (htU : 2*t ≤ ε^2/32) (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hCut : 2*cutoffTime t ≤ ε^2/32) (N : ℕ)
    (hN : (10^9 : ℝ)*((N:ℝ)+1) ≤ -Real.log t) (hLog : Real.log C₀ ≤ 3*(-Real.log t))
    {ν : Measure (Amb n)} [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n)
    {a : ℝ} (ha₁ : -(5/4:ℝ) < a) (ha₂ : a < 96) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := (obstacleMeasure (weighted ρ) b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    (∀ᵐ x ∂ν, (t^18)⁻¹ ≤ v t x/s) →
    let K := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
    (∫⁻ l in Ioo 0 (cutoffTime t), ENNReal.ofReal
      ((timeKernel t l*l^a/l)*(∫ x, measureHeat ν l x ∂σ))) ≤
      ENNReal.ofReal (K*(s/t)*t^N*(ν univ).toReal*(t^a/(a+5/4)+t^a/(96-a))) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ := (obstacleMeasure (weighted ρ) b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
  let H := highErrorEnvelope t a
  let K := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
  let C := K*(s/t)*t^N*(ν univ).toReal
  let J := Ioo 0 (cutoffTime t)
  change (∀ᵐ x ∂ν, (t^18)⁻¹ ≤ v t x/s) →
    (∫⁻ l in J, ENNReal.ofReal ((timeKernel t l*l^a/l)*(∫ x, measureHeat ν l x ∂σ))) ≤
      ENNReal.ofReal (C*(t^a/(a+5/4)+t^a/(96-a)))
  intro hHigh
  have hC : 0 ≤ C := by
    have hC₀ := hc.trans_le hcc
    dsimp only [C,K,bandHeatConstant]
    positivity
  have hbase (l : ℝ) (hl : 0 < l) : 0 ≤ timeKernel t l*l^a/l := by
    have hk : 0 ≤ timeKernel t l := le_min zero_le_one (pow_nonneg (div_nonneg ht.le hl.le) _)
    exact div_nonneg (mul_nonneg hk (Real.rpow_nonneg hl.le _)) hl.le
  have hH (l : ℝ) (hl : 0 < l) : 0 ≤ H l := by
    have hh : 0 ≤ (if l ≤ t then (t/l)^(3/4:ℝ)*(l/t)^2 else 1) := by
      split_ifs <;> positivity
    exact mul_nonneg (hbase l hl) hh
  have hPt (l : ℝ) (hl : l ∈ J) :
      (timeKernel t l*l^a/l)*(∫ x, measureHeat ν l x ∂σ) ≤ C*H l := by
    have h := actual_high_band_heat_source_mass hn p pair hs hε hb hM u q hq hq₀ hu
      hc hcc ht hl.1 htU hsmall hl.2.le hCut N hN hLog hν hHigh
    change (∫ x, measureHeat ν l x ∂σ) ≤
      K*(s/t)*t^N*(if l ≤ t then (t/l)^(3/4:ℝ)*(l/t)^2 else 1)*(ν univ).toReal at h
    apply (mul_le_mul_of_nonneg_left h (hbase l hl.1)).trans_eq
    dsimp only [C,H,highErrorEnvelope]
    ring
  have hleft : (∫⁻ l in J, ENNReal.ofReal ((timeKernel t l*l^a/l)*(∫ x, measureHeat ν l x ∂σ))) ≤
      ∫⁻ l in Ioi 0, ENNReal.ofReal (C*H l) := by
    refine (lintegral_mono_ae ?_).trans (lintegral_mono_set (Ioo_subset_Ioi_self : J ⊆ Ioi 0))
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo] with l hl
    exact ENNReal.ofReal_le_ofReal (hPt l hl)
  have hD : Disjoint (Ioc 0 t) (Ioi t) := Set.disjoint_left.mpr (fun _ h₁ h₂ => h₂.not_ge h₁.2)
  have hset : Ioc 0 t ∪ Ioi t = Ioi 0 := by
    ext l
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact ht.trans h
    · intro hl
      rcases le_or_gt l t with h | h
      · exact Or.inl ⟨hl,h⟩
      · exact Or.inr h
  have hm := highErrorEnvelope_moments ht ha₁ ha₂
  have hPos₁ : ∀ᵐ l ∂volume.restrict (Ioo 0 t), 0 ≤ C*H l :=
    (ae_restrict_mem measurableSet_Ioo).mono fun l hl => mul_nonneg hC (hH l hl.1)
  have hPos₂ : ∀ᵐ l ∂volume.restrict (Ioi t), 0 ≤ C*H l :=
    (ae_restrict_mem measurableSet_Ioi).mono fun l hl => mul_nonneg hC (hH l (ht.trans hl))
  have hE : (∫⁻ l in Ioi (0:ℝ), ENNReal.ofReal (C*H l)) =
      ENNReal.ofReal (C*(t^a/(a+5/4)+t^a/(96-a))) := by
    rw [← hset,lintegral_union measurableSet_Ioi hD,← restrict_Ioo_eq_restrict_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal (hm.1.const_mul C) hPos₁,
      ← ofReal_integral_eq_lintegral_ofReal (hm.2.2.1.const_mul C) hPos₂,
      ← ENNReal.ofReal_add (integral_nonneg_of_ae hPos₁) (integral_nonneg_of_ae hPos₂),
      integral_const_mul,integral_const_mul,hm.2.1,hm.2.2.2,mul_add]
  exact hleft.trans_eq hE

end YauGap.Moving
