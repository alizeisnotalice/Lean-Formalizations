module

public import Gap.Endpoint.ResolventPhysicalLaplacian
public import Gap.Endpoint.BandHeatPrimitive

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Transport
open scoped ContDiff ENNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The one-sided weak heat absorption with the actual common source.
A profile need only satisfy its physical Laplacian inequality on the
support of the preceding cutoff. -/
theorem common_weak_profile_heat_budget
    (Q : CommonPhysicalSources hn p h s ι)
    {c C T t M K cutoffBudget level : ℝ}
    (B : Transport.Range Q c C T) (ht : t ∈ Ioc 0 T)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hCutoff : 0 ≤ cutoffBudget) (hLevel : 0 < level)
    {ζ z : Amb n → ℝ} {dζ dz : Amb n → Amb n} {Lζ L : Amb n → ℝ}
    (hζ : BoundedWeakRound ζ dζ Lζ 1) (hz : BoundedWeakRound z dz L M)
    (hζ₀ : ∀ᵐ y ∂round n, 0 ≤ ζ y) (hz₀ : ∀ᵐ y ∂round n, 0 ≤ z y)
    (hSupport : ∀ᵐ y ∂round n, ζ y ≠ 0 → y ∈ centralBand c C s Q.scale t ∧ level ≤ Q.weight y)
    (hLap : ∀ᵐ y ∂round n, ζ y ≠ 0 → s*(-L y) ≤ K*ρ y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hCut : positiveHeatPrimitive n t (fun y => 2*|Lζ y|+14*‖dζ y‖^2) x ≤ ENNReal.ofReal cutoffBudget) :
    positiveHeatPrimitive n t (fun y => (ζ y)^2*‖dz y‖^2+
      2*(ζ y)^2*z y*|L y|) x ≤
      ENNReal.ofReal (M^2+(4*M*K/level)*massConstant C+M^2*cutoffBudget) := by
  let S := centralBand c C s Q.scale t
  let H := 4*M*K/level
  let P y := 4*(ζ y)^2*z y*max (-L y) 0
  have hH : 0 ≤ H := by unfold H; positivity
  have hB : ∀ᵐ y ∂round n, z y ∈ Icc 0 M := (hz₀.and hz.abs_bound).mono fun _ hy =>
    ⟨hy.1,(le_abs_self _).trans hy.2⟩
  have hMax : Integrable (fun y => max (-L y) 0) (round n) := by
    apply hz.integrable.abs.mono'
      ((continuous_id.neg.max continuous_const).comp_aestronglyMeasurable hz.integrable.aestronglyMeasurable)
    exact Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _)
  have hZMax : Integrable (fun y => z y*max (-L y) 0) (round n) :=
    hMax.bdd_mul hz.jet.1.aestronglyMeasurable (hz.abs_bound.mono fun _ hy => Real.norm_eq_abs _ ▸ hy)
  have hζ₂ : ∀ᵐ y ∂round n, ‖(ζ y)^2‖ ≤ 1 := hζ.abs_bound.mono fun y hy => by
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hy
  have hP : Integrable P (round n) := by
    apply ((hZMax.bdd_mul (hζ.jet.1.aestronglyMeasurable.pow 2) hζ₂).const_mul 4).congr
    exact Eventually.of_forall fun y => by simp only [P,Pi.pow_apply]; ring
  have hDom : P ≤ᵐ[round n] (H/s) • commonBandVolumeDensity Q S := by
    filter_upwards [hB,hζ₂,hSupport,hLap,round_support n] with y hy hζy hSupp hyLap hyR
    have hρ := (h.2.2.2 y hyR).1
    have hz₀ : 0 ≤ z y := hy.1
    have hzB : z y ≤ M := hy.2
    change P y ≤ (H/s)*commonBandVolumeDensity Q S y
    by_cases hζz : ζ y = 0
    · have hw : 0 ≤ commonBandVolumeDensity Q S y := by
        by_cases hy : y ∈ S
        · rw [commonBandVolumeDensity,indicator_of_mem hy]
          exact mul_nonneg hρ.le ((Q.weight_bounded B.hs.le).1 y)
        · rw [commonBandVolumeDensity,indicator_of_notMem hy]
      have hb := mul_nonneg (div_nonneg hH B.hs.le) hw
      simpa only [P,hζz,zero_pow (by norm_num : 2 ≠ 0),zero_mul,mul_zero] using hb
    · obtain ⟨hyS,hyW⟩ := hSupp hζz
      have hζM : (ζ y)^2 ≤ 1 := Real.norm_of_nonneg (sq_nonneg _) ▸ hζy
      have hL₀ : 0 ≤ K*ρ y/s := by positivity [B.hs]
      have hLP : max (-L y) 0 ≤ K*ρ y/s :=
        max_le ((le_div_iff₀ B.hs).mpr (by simpa only [mul_comm] using hyLap hζz)) hL₀
      rw [commonBandVolumeDensity,indicator_of_mem hyS]
      calc
        P y = (4*((ζ y)^2*z y))*max (-L y) 0 := by unfold P; ring
        _ ≤ (4*M)*(K*ρ y/s) := mul_le_mul
          (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hz₀ hζM).trans hzB)
            (by norm_num)) hLP (le_max_right _ _) (by positivity)
        _ = (H/s)*(ρ y*level) := by unfold H; field_simp [hLevel.ne',B.hs.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyW hρ.le)
          (div_nonneg hH B.hs.le)
  have hHeat := Q.band_volume_primitive_bound B ht hH hP hDom hx
  have hpos : 0 ≤ H*massConstant C := by have := B.hc.trans_le B.hcc; unfold massConstant; positivity
  exact bounded_weak_heat_square hn ht.1 hM hpos hCutoff hζ hz hζ₀ hz₀ hx hHeat hCut

/-- The next heat-budget step after the base obstacle. For a bounded
nonnegative actual resolvent, the weak cutoff needs only its own
heat budget and positive common source support. -/
theorem common_cutoff_resolvent_heat_budget
    (Q : CommonPhysicalSources hn p h s ι)
    [IsFiniteMeasure (weighted ρ)] {c C T t δ M cutoffBudget level : ℝ}
    (B : Transport.Range Q c C T) (ht : t ∈ Ioc 0 T)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hCutoff : 0 ≤ cutoffBudget) (hLevel : 0 < level)
    (G : Lp ℝ 2 (weighted ρ)) (hG : ∀ᵐ y ∂weighted ρ, G y ∈ Icc 0 M)
    {ζ : Amb n → ℝ} {dz : Amb n → Amb n} {Lz : Amb n → ℝ}
    (hζ : BoundedWeakRound ζ dz Lz 1) (hζ₀ : ∀ᵐ y ∂round n, 0 ≤ ζ y)
    (hSupport : ∀ᵐ y ∂round n, ζ y ≠ 0 → y ∈ centralBand c C s Q.scale t ∧ level ≤ Q.weight y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hCut : positiveHeatPrimitive n t (fun y => 2*|Lz y|+14*‖dz y‖^2) x ≤ ENNReal.ofReal cutoffBudget) :
    let F := (weightedGraphShift hn p h.1.continuous (mul_pos hδ B.hs)).symm G
    positiveHeatPrimitive n t (fun y => (ζ y)^2*‖roundH2Gradient F y‖^2+
      2*(ζ y)^2*roundH2Value F y*|roundH2D n F y|) x ≤
      ENNReal.ofReal (M^2+(4*M^2/(δ*level))*massConstant C+M^2*cutoffBudget) := by
  let F := (weightedGraphShift hn p h.1.continuous (mul_pos hδ B.hs)).symm G
  let z := roundH2Value F
  let L y := -roundH2D n F y
  obtain ⟨hF,hB⟩ := actual_resolvent_bounded_laplacian hn p h B.hs hδ G hG
  have hLap : ∀ᵐ y ∂round n, ζ y ≠ 0 → s*(-L y) ≤ (M/δ)*ρ y := hB.mono fun y hy _ =>
    (mul_comm s (-L y)) ▸ (le_div_iff₀ B.hs).mp ((neg_le_abs (L y)).trans hy.2)
  have hz₀ : ∀ᵐ y ∂round n, 0 ≤ z y := hB.mono fun _ hy => hy.1.1
  have hh := common_weak_profile_heat_budget Q B ht hM (div_nonneg hM hδ.le) hCutoff hLevel
    hζ hF hζ₀ hz₀ hSupport hLap hx hCut
  have he : 4*M*(M/δ)/level = 4*M^2/(δ*level) := by ring
  simpa only [L,abs_neg,he] using hh

end YauGap.Endpoint
