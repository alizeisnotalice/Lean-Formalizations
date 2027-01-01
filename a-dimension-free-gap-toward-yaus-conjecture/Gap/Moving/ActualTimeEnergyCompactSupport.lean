module

public import Gap.Moving.ActualTimeEnergyBound

@[expose] public noncomputable section

open MeasureTheory Set Filter TensorProduct InnerProductSpace
open scoped TensorProduct InnerProductSpace Topology

namespace YauGap.Moving

open YauGap.Heat YauGap.Recovery

set_option maxHeartbeats 1800000 in
/-- For a fixed input the two moving time-energy integrands are uniformly
bounded at physical points and vanish on a common initial log interval. -/
theorem actual_time_energy_compact_support {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {T c₀ C₀ : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1) (hTU : 2*T ≤ ε^2/32)
    (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (hSmall : (768*C₀)*(2^52:ℝ)*T^48 ≤ 1) :
    let τ := weighted ρ
    let W := obstacleWeight b (weightedH2Value p u)
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let h := actualCentralProfile c₀ C₀
    ∃ a ≤ Real.log T, ∃ K ≥ 0, ∀ w ≤ Real.log T, ∀ x, ‖x‖ = Real.sqrt n →
      ∀ e : Amb n ⊗[ℝ] Amb n, ‖e‖ = 1 →
        (w ≤ a → movingTimeEnergyValue τ A W v h s (Real.exp w) x e = 0) ∧
        ‖movingTimeEnergyValue τ A W v h s (Real.exp w) x e‖ ≤ K := by
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value p u)
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let h := actualCentralProfile c₀ C₀
  obtain ⟨a,ha,hBelow⟩ := actual_primitive_profile_uniform_zero hn p pair hs hε hb hM
    u q hq hq₀ hu hT hTU hc hcc
  obtain ⟨B,hB,hV⟩ := actual_scale_uniform_jet hn p pair hs hε hb hM u q hq hq₀ hu hT hTU
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with y hy hz
    exact hy.trans ((le_abs_self _).trans hz)
  have hW := obstacleWeight_memLp p pair u b M huM
  have hWB : ∀ᵐ y ∂τ, ‖W y‖ ≤ M^4 := by
    filter_upwards [huM] with y hy
    rw [Real.norm_of_nonneg (obstacleWeight_nonneg _ _ _)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le ((sub_le_self _ hb).trans hy) hM) _
  obtain ⟨A₀,hA₀,hAv⟩ := actual_score_compact_average_bound hn pair (Real.exp_pos a) hW
    (pow_nonneg hM _) hWB
  obtain ⟨L,hL⟩ := smoothTransition_lipschitz
  have ha₀ : c₀/192 < c₀/96 := by linarith only [hc]
  have hb₀ : 4*C₀ < 8*C₀ := by linarith only [hc.trans_le hcc]
  let R := 2*((L:ℝ)/(c₀/96-c₀/192)+(L:ℝ)/(8*C₀-4*C₀))
  have hR : 0 ≤ R := by
    unfold R
    exact mul_nonneg (by norm_num) (add_nonneg (div_nonneg L.coe_nonneg (sub_pos.mpr ha₀).le)
      (div_nonneg L.coe_nonneg (sub_pos.mpr hb₀).le))
  have hh (r : ℝ) : h r ∈ Icc (0:ℝ) 1 := movingCentralProfile_bounds _ _ _ _ r
  have hh' (r : ℝ) : |deriv h r| ≤ R := by
    have h₂ := movingCentralProfile_derivative_sq (r := r) ha₀ hb₀ hL
    change (deriv h r)^2 ≤ R^2*h r at h₂
    have hd := h₂.trans (mul_le_of_le_one_right (sq_nonneg _) (hh r).2)
    have hd' : |deriv h r|^2 ≤ R^2 := by rw [sq_abs]; exact hd
    exact le_of_sq_le_sq hd' hR
  let q₀ := (c₀/768)*s
  let J := A₀+8*(68*B+A₀)^2/q₀
  let P := (136*B)^2
  let K := J+P/q₀+R*P/s
  have hq₀p : 0 < q₀ := mul_pos (div_pos hc (by norm_num)) hs
  have hK : 0 ≤ K := by unfold K J P; positivity
  refine ⟨a,ha,K,hK,?_⟩
  intro w hw x hx e he
  let t := Real.exp w
  let r := scalePrimitive v t x/s
  let E := movingTimeEnergyValue τ A W v h s t x e
  have hZero (hz : h r = 0) : E = 0 := by
    have h' : deriv h r = 0 := by
      have hMin : IsLocalMin h r := by
        change ∀ᶠ y in 𝓝 r, h r ≤ h y
        exact Eventually.of_forall fun y => hz.trans_le (hh y).1
      exact hMin.deriv_eq_zero
    unfold E movingTimeEnergyValue
    change (h r*_,h r*_+(deriv h r/s)*_) = _
    rw [hz,h']
    simp
  refine ⟨fun hw₀ => hZero (hBelow w hw₀ x hx),?_⟩
  change ‖E‖ ≤ K
  by_cases hz : h r = 0
  · rw [hZero hz,norm_zero]
    exact hK
  have hpos : 0 < h r := lt_of_le_of_ne (hh r).1 (Ne.symm hz)
  have hw₀ : a ≤ w := le_of_not_gt (fun hz' => hz (hBelow w hz'.le x hx))
  have ht : t ∈ Ioc 0 T := ⟨Real.exp_pos _,(Real.le_log_iff_exp_le hT).mp hw⟩
  have htU : 2*t ≤ ε^2/32 := (mul_le_mul_of_nonneg_left ht.2 (by norm_num)).trans hTU
  have hAt : t ∈ Icc (Real.exp a) 1 :=
    ⟨Real.exp_le_exp.mpr hw₀,ht.2.trans hT₁⟩
  have hSmall' : (768*C₀)*(2^52:ℝ)*t^48 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48)
      (by have := hc.trans_le hcc; positivity)).trans hSmall
  have hLower : q₀ ≤ v t x :=
    ((actual_central_profile_band hn p pair hs hε hb hM u q hq hq₀ hu ht.1 htU
      hc hcc hSmall' hx).2 hpos).1
  have hGrad := (hV t ht x hx).2
  have hSqrt : Real.sqrt t ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hAt.2
  have hGv : ‖gradS (v t) x‖ ≤ 68*B := hGrad.1.trans (mul_le_of_le_one_right (by positivity) hSqrt)
  have hGV : ‖scalePrimitiveGradient v t x‖ ≤ 136*B :=
    hGrad.2.trans (mul_le_of_le_one_right (by positivity) hSqrt)
  obtain ⟨hA₁,hA₂⟩ := hAv t hAt x hx e he
  let M₁ := lineComplement e (sphereBivector n x (scalePrimitiveGradient v t x))
  have hM₁ : ‖M₁‖^2 ≤ P := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_lineComplement_le he _).trans ((norm_sphereBivector_le hn hx).trans hGV)) _
  have hErr : ‖movingBivectorError n τ A W v t (cutoffTime t) x e‖ ≤ 68*B+A₀ := by
    unfold movingBivectorError
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_lineComplement_le he _).trans ((norm_sphereBivector_le hn hx).trans hGv)) hA₂)
  let S := movingTimePositiveScore τ A W v t x e
  have hS : |S| ≤ J := by
    unfold S movingTimePositiveScore
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (hq₀p.le.trans hLower))]
    exact add_le_add hA₁ ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hErr 2) (by norm_num))
      (hq₀p.le.trans hLower)).trans (div_le_div_of_nonneg_left (by positivity) hq₀p hLower))
  have hBounds := time_energy_components_bounded (M := ‖M₁‖) (hh r) hs hq₀p hLower hS hM₁ (hh' r)
  rw [Prod.norm_def]
  change max |h r*(S+‖M₁‖^2/v t x)| |h r*S+(deriv h r/s)*‖M₁‖^2| ≤ K
  exact max_le (hBounds.1.trans (le_add_of_nonneg_right (by positivity : 0 ≤ R*P/s)))
    (hBounds.2.trans (by dsimp only [K]; linarith only [div_nonneg (sq_nonneg (136*B)) hq₀p.le]))

end YauGap.Moving
