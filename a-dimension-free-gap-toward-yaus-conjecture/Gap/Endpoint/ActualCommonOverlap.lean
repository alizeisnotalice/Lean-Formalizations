module

public import Gap.Endpoint.ActualCommonScale
public import Gap.Endpoint.MarkerRepresentative

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Moving Selection Heat Recovery
open scoped Topology ENNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The relative ceiling smallness defining the active range holds at all
prior times, so the improved log growth applies across the whole interval. -/
theorem CommonPhysicalSources.scale_small_earlier (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {t : ℝ} (htU : 2*t ≤ S.U)
    (hSmall : S.scale t x ≤ scaleCeiling s t/(2^52 : ℝ)) :
    ∀ l ∈ Ioc 0 t, S.scale l x ≤ scaleCeiling s l/(2^52 : ℝ) := by
  intro l hl
  have hSlope := scale_power_upper (v := fun l => S.scale l x) (a := -48) hl.1 hl.2 (fun r hr => by
    have hrP := hl.1.trans_le hr.1
    have hrU := (mul_le_mul_of_nonneg_left hr.2 (by norm_num : (0 : ℝ) ≤ 2)).trans htU
    have H := S.temporal hs hx hrP hrU
    exact ⟨H.1,((S.scale_hasDerivAt hs hx hrP (by linarith only [hrP,hrU])).log H.1.ne').differentiableAt,H.2.1.1⟩)
  have hsm := mul_le_mul_of_nonneg_right hSmall
    (Real.rpow_nonneg (div_nonneg hl.1.le (hl.1.le.trans hl.2)) (-48 : ℝ))
  apply hSlope.trans (hsm.trans_eq ?_)
  rw [Real.rpow_neg (div_nonneg hl.1.le (hl.1.le.trans hl.2)),
    show (48 : ℝ) = (48 : ℕ) from rfl,Real.rpow_natCast]
  unfold scaleCeiling
  field_simp [hl.1.ne',(hl.1.trans_le hl.2).ne']

private theorem volume_le_of_log_diameter {S : Set ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → y-x ≤ M) :
    volume S ≤ ENNReal.ofReal (2*M) := by
  obtain h | ⟨z,hz⟩ := S.eq_empty_or_nonempty
  · simp [h]
  have hs : S ⊆ Icc (z-M) (z+M) := by
    intro x hx
    rcases le_total x z with hxz | hzx
    · have hb := hS x hx z hz hxz
      exact ⟨by linarith only [hb],by linarith only [hxz,hM]⟩
    · have hb := hS z hz x hx hzx
      exact ⟨by linarith only [hzx,hM],by linarith only [hb]⟩
  apply (measure_mono hs).trans
  rw [Real.volume_Icc,show z+M-(z-M) = 2*M by ring]

/-- Numerical time occupancy for the actual common strip at a fixed spatial
point. Contributions from the active and saturated parts are both counted. -/
theorem CommonPhysicalSources.log_band_length (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {T c₀ C₀ : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀)
    (hT : 2*T ≤ S.U) :
    volume {ℓ : ℝ | Real.exp ℓ ≤ T ∧ c₀*s ≤ S.scale (Real.exp ℓ) x ∧ S.scale (Real.exp ℓ) x ≤ C₀*s} ≤
      ENNReal.ofReal (8*Real.log (C₀/c₀)+Real.log ((2^52 : ℝ)*C₀/c₀)/48) := by
  let v := fun t => S.scale t x
  let L := {a : ℝ | Real.exp a ≤ T ∧ c₀*s ≤ v (Real.exp a) ∧ v (Real.exp a) ≤ C₀*s}
  let L₀ := {a : ℝ | Real.exp a ≤ T ∧ c₀*s ≤ v (Real.exp a) ∧ v (Real.exp a) ≤ C₀*s ∧
    v (Real.exp a) ≤ scaleCeiling s (Real.exp a)/(2^52 : ℝ)}
  let K := Icc (-(Real.log ((2^52 : ℝ)*C₀))/48) (-(Real.log c₀)/48)
  have hC := hc.trans_le hcc
  have hLog : 0 ≤ Real.log (C₀/c₀) := Real.log_nonneg ((one_le_div hc).mpr hcc)
  have hCC : c₀ ≤ (2^52 : ℝ)*C₀ := hcc.trans (le_mul_of_one_le_left hC.le (by norm_num))
  have hLog' : 0 ≤ Real.log ((2^52 : ℝ)*C₀/c₀) := Real.log_nonneg ((one_le_div hc).mpr hCC)
  have hAct : volume L₀ ≤ ENNReal.ofReal (8*Real.log (C₀/c₀)) := by
    rw [show (8 : ℝ)*Real.log (C₀/c₀) = 2*(4*Real.log (C₀/c₀)) by ring]
    apply volume_le_of_log_diameter (by positivity)
    intro a ha b hb hab
    let l := Real.exp a
    let t := Real.exp b
    have hl : 0 < l := Real.exp_pos _
    have ht : 0 < t := Real.exp_pos _
    have hlt : l ≤ t := Real.exp_le_exp.mpr hab
    have htU : 2*t ≤ S.U := (mul_le_mul_of_nonneg_left hb.1 (by norm_num)).trans hT
    have hEarlier := S.scale_small_earlier hs hx htU hb.2.2.2
    have hPow := scale_power_upper (v := v) (a := 1/4) hl hlt (fun r hr => by
      have hr' : r ∈ Ioc 0 t := ⟨hl.trans_le hr.1,hr.2⟩
      have hrU : 2*r ≤ S.U := (mul_le_mul_of_nonneg_left hr.2 (by norm_num)).trans htU
      have hd := S.temporal hs hx hr'.1 hrU
      exact ⟨hd.1, ((S.scale_hasDerivAt hs hx hr'.1 (by linarith only [hr'.1,hrU])).log hd.1.ne').differentiableAt,
        (show (1/4 : ℝ) ≤ 49/100 by norm_num).trans ((hd.2.2 (hEarlier r hr')).1)⟩)
    have hI : c₀*s ≤ C₀*s*(l/t)^(1/4 : ℝ) := ha.2.1.trans
      (hPow.trans (mul_le_mul_of_nonneg_right hb.2.2.1 (Real.rpow_nonneg (div_nonneg hl.le ht.le) _)))
    have hNu : c₀/C₀ ≤ (l/t)^(1/4 : ℝ) := by
      rw [div_le_iff₀ hC]
      apply le_of_mul_le_mul_right _ hs
      nlinarith only [hI]
    have hELL := (Real.log_le_log_iff (div_pos hc hC) (Real.rpow_pos_of_pos (div_pos hl ht) _)).mpr hNu
    rw [Real.log_rpow (div_pos hl ht),Real.log_div hc.ne' hC.ne',Real.log_div hl.ne' ht.ne',
      show Real.log l = a from Real.log_exp _,show Real.log t = b from Real.log_exp _] at hELL
    rw [Real.log_div hC.ne' hc.ne']
    linarith only [hELL]
  have H := S.density_measurable_bounded hs hx
  have hSub : L ⊆ L₀ ∪ K := by
    intro a ha
    let t := Real.exp a
    have ht : 0 < t := Real.exp_pos _
    by_cases hSmall : v t ≤ scaleCeiling s t/(2^52 : ℝ)
    · exact Or.inl ⟨ha.1,ha.2.1,ha.2.2,hSmall⟩
    · apply Or.inr
      let m := fun l => saturatedScale s S.U heatCutoff S.density l x
      have hm (l : ℝ) (hlt : t < l) : m l ≤ scaleCeiling s l := by
        dsimp only [m,saturatedScale]
        split
        · exact mul_le_of_le_one_right (scaleCeiling_pos hs (ht.trans hlt)).le (heatCutoff_le_one _)
        · exact le_rfl
      have hv := scaleAverage_le_ceiling ht (saturatedScale_integrable (U := S.U) hs H.2.1 H.1 ht) hm
      have hCeil : v t ≤ scaleCeiling s t := hv.trans
        (mul_le_of_le_one_left (scaleCeiling_pos hs ht).le (by norm_num))
      have hCeil' : scaleCeiling s t/(2^52 : ℝ) ≤ C₀*s := (le_of_not_ge hSmall).trans ha.2.2
      have hc₁ : c₀ ≤ (t^48)⁻¹ := by
        have hh := ha.2.1.trans hCeil
        change c₀*s ≤ s/t^48 at hh
        rw [div_eq_mul_inv,mul_comm s] at hh
        exact le_of_mul_le_mul_right hh hs
      have hc₂ : (t^48)⁻¹ ≤ (2^52 : ℝ)*C₀ := by
        have heq : scaleCeiling s t/(2^52 : ℝ) = ((t^48)⁻¹/(2^52 : ℝ))*s := by dsimp [scaleCeiling]; ring
        rw [heq] at hCeil'
        exact ((div_le_iff₀ (by norm_num : (0:ℝ) < 2^52)).mp
          (le_of_mul_le_mul_right hCeil' hs)).trans_eq (mul_comm _ _)
      have ha₁ := (Real.log_le_log_iff hc (inv_pos.mpr (pow_pos ht _))).mpr hc₁
      have ha₂ := (Real.log_le_log_iff (inv_pos.mpr (pow_pos ht _)) (mul_pos (by norm_num) hC)).mpr hc₂
      rw [Real.log_inv,Real.log_pow,show Real.log t = a from Real.log_exp _] at ha₁ ha₂
      norm_num only [Nat.cast_ofNat] at ha₁ ha₂
      exact ⟨by linarith only [ha₂],by linarith only [ha₁]⟩
  have hK : volume K = ENNReal.ofReal (Real.log ((2^52 : ℝ)*C₀/c₀)/48) := by
    have hpos : 0 < (2^52 : ℝ)*C₀ := mul_pos (by norm_num) hC
    dsimp only [K]
    rw [Real.volume_Icc,Real.log_div hpos.ne' hc.ne']
    congr 1
    ring
  change volume L ≤ _
  exact (measure_mono hSub).trans ((measure_union_le L₀ K).trans (by
    rw [hK,ENNReal.ofReal_add (mul_nonneg (by norm_num) hLog) (div_nonneg hLog' (by norm_num))]
    exact add_le_add hAct le_rfl))

/-- The actual common cutoff has bounded initial log-time overlap, with a
numerical count of the contributing amplitude labels. -/
theorem common_physical_activation_overlap (S : ℕ → CommonPhysicalSources hn p h s ι)
    (indices : Finset ℕ) (a : Amb n → ℝ) (ctx : ℕ → ℝ → Amb n → Fin 5 → ℝ)
    {K T : ℝ} (hK : 0 < K) (hs : 0 < s) (hT : ∀ i ∈ indices, 2*T ≤ (S i).U)
    (hCtxA : ∀ i t x, ctx i t x 0 = a x/amplitudeLevel i)
    (hCtxV : ∀ i t x, ctx i t x 4 = (S i).scale t x/s) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∑ i ∈ indices, ∫⁻ t, ENNReal.ofReal (activationWeight K (ctx i t x)) ∂logTime T) ≤
      (3 : ℝ≥0∞)*ENNReal.ofReal (8*Real.log 8+Real.log ((2^52 : ℝ)*8)/48) := by
  apply activation_overlap_of_log_band indices a ctx (fun i => (S i).scale) x hK hs
    (fun i t => hCtxA i t x) (fun i t => hCtxV i t x)
  · intro i hi
    let g := fun t : ℝ => (S i).scale t x
    have hg : ContinuousOn g (Ioc 0 T) := fun t ht =>
      ((S i).scale_hasDerivAt hs hx ht.1 (by linarith only [ht.1,ht.2,hT i hi])).continuousAt.continuousWithinAt
    have hG : Measurable ((Ioc 0 T).piecewise g (fun _ => 0)) :=
      hg.measurable_piecewise continuous_const.continuousOn measurableSet_Ioc
    have hSet : {t | t ∈ Ioc 0 T ∧ s/2 ≤ (S i).scale t x ∧ (S i).scale t x ≤ 4*s} =
        Ioc 0 T ∩ ((Ioc 0 T).piecewise g (fun _ => 0)) ⁻¹' Icc (s/2) (4*s) := by
      ext t
      change (t ∈ Ioc 0 T ∧ s/2 ≤ g t ∧ g t ≤ 4*s) ↔
        t ∈ Ioc 0 T ∧ ((Ioc 0 T).piecewise g (fun _ => 0)) t ∈ Icc (s/2) (4*s)
      by_cases ht : t ∈ Ioc 0 T
      · rw [piecewise_eq_of_mem _ _ _ ht]
        rfl
      · simp only [ht,false_and]
    rw [hSet]
    exact measurableSet_Ioc.inter (measurableSet_Icc.preimage hG)
  · intro i hi
    have hLen := (S i).log_band_length hs hx (c₀ := 1/2) (C₀ := 4) (by norm_num) (by norm_num) (hT i hi)
    have hLeft : s/2 = (1/2 : ℝ)*s := by ring
    have hRight : (2^52 : ℝ)*4/(1/2) = (2^52 : ℝ)*8 := by ring
    rw [hLeft]
    simpa only [hRight,show (4 : ℝ)/(1/2)=8 by norm_num] using hLen

/-- The actual common list loses only its summable terminal-density error
before producing the activated initial law of (P:15). -/
theorem common_physical_activation_mass (S : ℕ → CommonPhysicalSources hn p h s ι)
    (indices : Finset ℕ) (m : ℕ → ℝ≥0∞) (Y : ℕ → Set (Amb n))
    (hY : ∀ i ∈ indices, MeasurableSet (Y i)) (hSphere : ∀ i ∈ indices, ∀ x ∈ Y i, ‖x‖ = Real.sqrt n)
    (ctx : ℕ → ℝ → Amb n → Fin 5 → ℝ) (hCtx : ∀ i, Measurable (Function.uncurry (ctx i)))
    {K T w₀ : ℝ} (hs : 0 < s) (hK : 0 < K) (hT : 0 < T) (hTsmall : T ≤ 1/4) (hw₀ : 0 < w₀)
    (hTU : ∀ i ∈ indices, 2*T ≤ (S i).U)
    (hW : ∀ i ∈ indices, ∀ᵐ x ∂(weighted ρ).restrict (Y i), w₀ ≤ (S i).weight x)
    (hLast : ∀ i t x, ctx i t x 4 = (S i).scale t x/s)
    (hCentral : ∀ i ∈ indices, ∀ x ∈ Y i, ∀ t,
      (1 ≤ ctx i t x 0 ∧ ctx i t x 0 ≤ 2) ∧ 1/2 ≤ ctx i t x 1 ∧
        1/2 ≤ ctx i t x 2 ∧ ctx i t x 3 ≤ K) :
    let L := ENNReal.ofReal (Real.log 2/96)
    let u := fun i t x => ENNReal.ofReal (activatedFactor K (ctx i t x))
    L*(∑ i ∈ indices, m i*(weighted ρ) (Y i)) ≤
      (∑ i ∈ indices, m i * ∫⁻ t, ∫⁻ x, (u i t x)^2 ∂weighted ρ ∂logTime T) +
        L*(∑ i ∈ indices, m i)*ENNReal.ofReal ((3*s/T)/w₀) := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let u := fun i t x => ENNReal.ofReal (activatedFactor K (ctx i t x))
  have hu (i : ℕ) : Measurable (Function.uncurry (u i)) := by
    have hC : Measurable (activatedFactor K) :=
      ((risingCutoff_smooth (1/3) (2/3)).continuous.comp (activationWeight_smooth K).continuous).measurable
    exact hC.ennreal_ofReal.comp (hCtx i)
  apply actual_activation_mass_after_density_discard hn (weighted ρ) h.2.2.1.2.1 indices m Y hY
    (fun i => (S i).weight) (fun i => ∑ j ∈ (S i).indices, (S i).c j*((S i).component j).M^4)
    (fun i _ => ((S i).weight_bounded hs.le).2.2) hT (show 0 ≤ 3*s/T by positivity) hw₀ hW u hu
    (ENNReal.ofReal (Real.log 2/96))
  intro i hi x hx hHigh
  have hCross := (S i).activation_crossing hs hT (hTU i hi) hTsmall (hSphere i hi x hx) hHigh
  apply hCross.trans (measure_mono ?_)
  intro t ht
  obtain ⟨ha,hb,hc,hd⟩ := hCentral i hi x hx t
  have hBand : 1 ≤ ctx i t x 4 ∧ ctx i t x 4 ≤ 2 := by
    rw [hLast]
    exact ⟨(one_le_div hs).mpr ht.1,(div_le_iff₀ hs).mpr ht.2⟩
  change ENNReal.ofReal (activatedFactor K (ctx i t x)) = 1
  rw [activatedFactor_eq_one hK ha hb hc hd hBand,ENNReal.ofReal_one]

/-- The amplitude and occupancy bounds yield the upper bound in (P:15)
with the actual dyadic weights and the one global squared mass of `a`. -/
theorem common_physical_activation_mass_upper (S : ℕ → CommonPhysicalSources hn p h s ι)
    (indices : Finset ℕ) (a : Amb n → ℝ) (ha : Measurable a)
    (ctx : ℕ → ℝ → Amb n → Fin 5 → ℝ) (hCtx : ∀ i ∈ indices, Measurable (Function.uncurry (ctx i)))
    {K T : ℝ} (hK : 0 < K) (hs : 0 < s) (hT : ∀ i ∈ indices, 2*T ≤ (S i).U)
    (hCtxA : ∀ i t x, ctx i t x 0 = a x/amplitudeLevel i)
    (hCtxV : ∀ i t x, ctx i t x 4 = (S i).scale t x/s) :
    let C := (3 : ℝ≥0∞)*ENNReal.ofReal (8*Real.log 8+Real.log ((2^52 : ℝ)*8)/48)
    (∑ i ∈ indices, ENNReal.ofReal (amplitudeLevel i)^2 * ∫⁻ t, ∫⁻ x,
      ENNReal.ofReal (activatedFactor K (ctx i t x))^2 ∂weighted ρ ∂logTime T) ≤
      12*C * ∫⁻ x, ENNReal.ofReal ((a x)^2) ∂weighted ρ := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let C := (3 : ℝ≥0∞)*ENNReal.ofReal (8*Real.log 8+Real.log ((2^52 : ℝ)*8)/48)
  let w := fun i t x => ENNReal.ofReal (activationWeight K (ctx i t x))
  let u := fun i t x => ENNReal.ofReal (activatedFactor K (ctx i t x))
  let V := fun x => ENNReal.ofReal ((a x)^2)
  have hwm (i : ℕ) (hi : i ∈ indices) : Measurable (Function.uncurry (w i)) :=
    (activationWeight_smooth K).continuous.measurable.ennreal_ofReal.comp (hCtx i hi)
  have hV : Measurable V := (ha.pow_const _).ennreal_ofReal
  have hW (i : ℕ) (hi : i ∈ indices) (x : Amb n) : Measurable (fun t => w i t x) :=
    Measurable.of_uncurry_right (f := w i) (y := x) (hwm i hi)
  have hPoint (i : ℕ) (t : ℝ) (x : Amb n) :
      ENNReal.ofReal (amplitudeLevel i)^2 * u i t x^2 ≤ (12 : ℝ≥0∞)*V x*w i t x := by
    let y := ctx i t x
    let u₀ := activatedFactor K y
    let w₀ := activationWeight K y
    have hw₀ := (activationWeight_le_one K y).1
    have hu₀ : 0 ≤ u₀ := risingCutoff_nonneg _ _ _
    have hu₁ : u₀ ≤ 1 := risingCutoff_le_one _ _ _
    have hReal : (amplitudeLevel i)^2*u₀^2 ≤ 12*(a x)^2*w₀ := by
      by_cases hZero : u₀ = 0
      · rw [hZero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero]
        positivity
      · have hActive : 1/3 < w₀ := by
          by_contra! hBelow
          exact hZero (risingCutoff_zero (by norm_num) hBelow)
        have hA := (activationWeight_support hK (by linarith only [hActive] : w₀ ≠ 0)).1.1
        change 3/4 < ctx i t x 0 at hA
        rw [hCtxA] at hA
        have hDiv := (lt_div_iff₀ (amplitudeLevel_pos i)).mp hA
        have hM : amplitudeLevel i ≤ 2*a x := by linarith only [hDiv, amplitudeLevel_pos i]
        have hSq := pow_le_pow_left₀ (amplitudeLevel_pos i).le hM 2
        have huSq := pow_le_one₀ hu₀ hu₁ (n := 2)
        calc
          _ ≤ (amplitudeLevel i)^2 := mul_le_of_le_one_right (sq_nonneg _) huSq
          _ ≤ 4*(a x)^2 := hSq.trans_eq (by ring)
          _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hActive.le (sq_nonneg (a x))]
    change ENNReal.ofReal (amplitudeLevel i)^2 * (ENNReal.ofReal u₀)^2 ≤
      12*ENNReal.ofReal ((a x)^2)*ENNReal.ofReal w₀
    rw [← ENNReal.ofReal_pow (amplitudeLevel_pos i).le,← ENNReal.ofReal_pow hu₀,
      ← ENNReal.ofReal_mul (sq_nonneg _),← (show ENNReal.ofReal (12 : ℝ) = (12 : ℝ≥0∞) by norm_num),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 12),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hReal
  change (∑ i ∈ indices, ENNReal.ofReal (amplitudeLevel i)^2*∫⁻ t, ∫⁻ x, u i t x^2 ∂weighted ρ ∂logTime T) ≤ _
  calc
    _ ≤ ∑ i ∈ indices, ∫⁻ t, ∫⁻ x, 12*V x*w i t x ∂weighted ρ ∂logTime T := by
      apply Finset.sum_le_sum
      intro i hi
      have hFin : ENNReal.ofReal (amplitudeLevel i)^2 ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      rw [← lintegral_const_mul' _ _ hFin]
      apply lintegral_mono fun t => ?_
      rw [← lintegral_const_mul' _ _ hFin]
      exact lintegral_mono (hPoint i t)
    _ = ∫⁻ x, 12*V x*(∑ i ∈ indices, ∫⁻ t, w i t x ∂logTime T) ∂weighted ρ := by
      have hSwap (i : ℕ) (hi : i ∈ indices) :
          (∫⁻ t, ∫⁻ x, 12*V x*w i t x ∂weighted ρ ∂logTime T) =
            ∫⁻ x, 12*V x*(∫⁻ t, w i t x ∂logTime T) ∂weighted ρ := by
        rw [lintegral_lintegral_swap ((measurable_const.mul (hV.comp measurable_snd)).mul (hwm i hi)).aemeasurable]
        apply lintegral_congr
        intro x
        rw [lintegral_const_mul _ (hW i hi x)]
      have hMeas (i : ℕ) (hi : i ∈ indices) : Measurable (fun x => 12*V x*∫⁻ t, w i t x ∂logTime T) :=
        (measurable_const.mul hV).mul ((hwm i hi).lintegral_prod_left')
      rw [Finset.sum_congr rfl hSwap,← lintegral_finsetSum indices hMeas]
      exact lintegral_congr fun x => (Finset.mul_sum ..).symm
    _ ≤ _ := by
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top))]
      apply lintegral_mono_ae
      filter_upwards [h.2.2.1.2.1] with x hx
      have hu := common_physical_activation_overlap S indices a ctx hK hs hT hCtxA hCtxV hx
      have hMul := mul_le_mul' (a := 12*V x) (b := 12*V x) le_rfl hu
      exact hMul.trans_eq (by change 12*V x*C = 12*C*V x; ac_rfl)

end YauGap.Endpoint
