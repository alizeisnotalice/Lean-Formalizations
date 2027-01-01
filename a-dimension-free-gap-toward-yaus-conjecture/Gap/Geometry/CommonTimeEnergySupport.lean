module

public import Gap.Geometry.CommonTimeEnergyBorel
public import Gap.Geometry.CommonRawGradientCap
public import Gap.Moving.ActualTimeEnergyCompactSupport

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace TensorProduct YauGap.Moving YauGap.Endpoint
  YauGap.Heat YauGap.Selection YauGap.Recovery
open scoped ContDiff Topology TensorProduct ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_time_active_band (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {a b t : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U)
    (hSmall : (96*b)*(2^52:ℝ)*t^48 ≤ 1) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hV : scalePrimitive Q.scale t x/s ∈ Icc a b) :
    (a/4)*s ≤ Q.scale t x ∧ Q.scale t x ≤ (96*b)*s := by
  have hPrim := actual_common_primitive_bounds Q hs ht htU hx
  have hUpper := (div_le_iff₀ hs).1 hV.2
  have hLower := (le_div_iff₀ hs).1 hV.1
  have hv : Q.scale t x ≤ (96*b)*s := by linarith only [hUpper,hPrim.2.1]
  have hceil : Q.scale t x ≤ scaleCeiling s t/(2^52:ℝ) := by
    apply hv.trans
    unfold scaleCeiling
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2^52)).2
    apply (le_div_iff₀ (pow_pos ht 48)).2
    have h := mul_le_mul_of_nonneg_right hSmall hs.le
    nlinarith only [h]
  exact ⟨by linarith only [hLower,hPrim.2.2 hceil],hv⟩

set_option maxHeartbeats 1500000 in
theorem common_time_energy_compact_support (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {a b T : ℝ} (ha : 0 < a) (hb : a ≤ b) (hT : 0 < T) (hT₁ : T ≤ 1) (hTU : 2*T ≤ Q.U)
    (hSmall : (96*b)*(2^52:ℝ)*T^48 ≤ 1)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hhC : HasCompactSupport h)
    (hRange : ∀ r, h r ∈ Icc (0:ℝ) 1) (hSupp : ∀ r ∉ Icc a b, h r = 0) :
    ∃ w₀ ≤ Real.log T, ∃ K ≥ 0, ∀ w ≤ Real.log T, ∀ x, ‖x‖ = Real.sqrt n →
      ∀ e : Amb n ⊗[ℝ] Amb n, ‖e‖ = 1 →
        (w ≤ w₀ → commonMovingTimeEnergyValue Q h (Real.exp w) x e = 0) ∧
        ‖commonMovingTimeEnergyValue Q h (Real.exp w) x e‖ ≤ K := by
  let τ := weighted ρ
  let W := Q.weight
  let v := Q.scale
  obtain ⟨δ,hδ,hZero⟩ := actual_common_primitive_cutoff_initial_zero Q hs ha h
    (fun r hr => hSupp r fun hr' => hr.not_ge hr'.1)
  let w₀ := Real.log (min δ T)
  have hδT := lt_min hδ hT
  have hw₀ : w₀ ≤ Real.log T := Real.log_le_log hδT (min_le_right _ _)
  have hBelow (w : ℝ) (hw : w ≤ w₀) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      h (scalePrimitive v (Real.exp w) x/s) = 0 :=
    hZero _ ⟨Real.exp_pos _,((Real.le_log_iff_exp_le hδT).mp hw).trans (min_le_left _ _)⟩ x hx
  obtain ⟨B,hB,hInit⟩ := actual_common_scale_initial_linear Q hs
  obtain ⟨D,hD,hPrim⟩ := actual_common_primitive_gradient_initial_bound Q hs hT hTU
  have hW : MemLp W 2 τ :=
    (actual_common_weight_HOne Q hs.le).1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  let C := commonWeightCap Q
  have hC : 0 ≤ C := Finset.sum_nonneg fun i hi =>
    mul_nonneg (Q.positive i hi).le (pow_nonneg (Q.component i).M_nonneg 4)
  have hWB : ∀ᵐ y ∂τ, ‖W y‖ ≤ C := (Q.weight_bounded hs.le).2.2.mono fun y hy =>
    by rwa [Real.norm_of_nonneg ((Q.weight_bounded hs.le).1 y)]
  obtain ⟨C₁,hC₁,hA⟩ := actual_score_compact_average_bound hn pair (Real.exp_pos w₀) hW hC hWB
  have hdc : Continuous (deriv h) := ((show ContDiff ℝ ((∞ : ℕ∞ω)+1) h by simpa using hh).deriv').continuous
  obtain ⟨R,hR,hR'⟩ := exists_abs_bound_of_compact_support hdc hhC.deriv
  let q₀ := a/4*s
  have hq₀ : 0 < q₀ := mul_pos (div_pos ha (by norm_num)) hs
  let J := C₁+(200/49:ℝ)*(68*B+C₁)^2/q₀
  let K := J+D^2/q₀+R*D^2/s
  have hK : 0 ≤ K := by unfold K J; positivity
  refine ⟨w₀,hw₀,K,hK,?_⟩
  intro w hw x hx e he
  let t := Real.exp w
  let z := scalePrimitive v t x/s
  let E := commonMovingTimeEnergyValue Q h t x e
  have hZeroE (hz : h z = 0) : E = 0 := by
    have h' : deriv h z = 0 := by
      have hMin : IsLocalMin h z := by
        change ∀ᶠ y in 𝓝 z, h z ≤ h y
        exact Eventually.of_forall fun y => hz.trans_le (hRange y).1
      exact hMin.deriv_eq_zero
    change (h z*_,h z*_+(deriv h z/s)*_) = _
    rw [hz,h']
    simp
  refine ⟨fun hw' => hZeroE (hBelow _ hw' x hx),?_⟩
  change ‖E‖ ≤ K
  by_cases hz : h z = 0
  · rw [hZeroE hz,norm_zero]
    exact hK
  have hw' : w₀ ≤ w := le_of_not_gt fun h => hz (hBelow w h.le x hx)
  have ht : t ∈ Ioc 0 T := ⟨Real.exp_pos _,(Real.le_log_iff_exp_le hT).mp hw⟩
  have htU : 2*t ≤ Q.U := (mul_le_mul_of_nonneg_left ht.2 (by norm_num)).trans hTU
  have hBt : t ∈ Icc (Real.exp w₀) 1 := ⟨Real.exp_le_exp.mpr hw',ht.2.trans hT₁⟩
  have hb₀ : 0 < b := ha.trans_le hb
  have hSm : (96*b)*(2^52:ℝ)*t^48 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48) (by positivity)).trans hSmall
  have hLower : q₀ ≤ v t x :=
    (common_time_active_band Q hs ht.1 htU hSm hx (by by_contra h; exact hz (hSupp z h))).1
  have hGv : ‖gradS (v t) x‖ ≤ 68*B := by
    have hTime : t ≤ Q.U := by linarith only [ht.1,htU]
    have hGrad := (Q.spatial hs ht.1 hTime hx).1
    have hv := hInit t ht.1 x hx
    have hv₀ := (Q.temporal hs hx ht.1 htU).1
    have hv₂ := pow_le_pow_left₀ hv₀.le hv 2
    have h := (mul_le_mul_of_nonneg_right hGrad (inv_nonneg.mpr ht.1.le))
    have hS : ‖gradS (v t) x‖^2 ≤ (68*B)^2 := by
      change (t*‖gradS (v t) x‖^2)*t⁻¹ ≤ _ at h
      rw [show (t*‖gradS (v t) x‖^2)*t⁻¹ = ‖gradS (v t) x‖^2 by field_simp [ht.1.ne']] at h
      refine h.trans ?_
      have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv₂ (by norm_num : (0:ℝ) ≤ 4608))
        (inv_nonneg.mpr ht.1.le)
      have heq : (4608*(B*t)^2)*t⁻¹ = 4608*B^2*t := by field_simp [ht.1.ne']
      rw [heq] at h₁
      exact h₁.trans ((mul_le_of_le_one_right (by positivity : 0 ≤ 4608*B^2) hBt.2).trans (by nlinarith only [sq_nonneg B]))
    exact le_of_sq_le_sq hS (by positivity)
  have hGV : ‖scalePrimitiveGradient v t x‖ ≤ D := (hPrim t ht x hx).2
  obtain ⟨hA₁,hA₂⟩ := hA t hBt x hx e he
  let M₁ := lineComplement e (sphereBivector n x (scalePrimitiveGradient v t x))
  have hM₁ : ‖M₁‖^2 ≤ D^2 := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_lineComplement_le he _).trans ((norm_sphereBivector_le hn hx).trans hGV)) _
  have hErr : ‖movingBivectorError n τ A W v t (cutoffTime t) x e‖ ≤ 68*B+C₁ := by
    unfold movingBivectorError
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_lineComplement_le he _).trans ((norm_sphereBivector_le hn hx).trans hGv)) hA₂)
  let S := commonPositiveTimeScore Q t x e
  have hS : |S| ≤ J := by
    unfold S commonPositiveTimeScore
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (hq₀.le.trans hLower))]
    exact add_le_add hA₁ ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hErr 2) (by norm_num))
      (hq₀.le.trans hLower)).trans (div_le_div_of_nonneg_left (by positivity) hq₀ hLower))
  have hBounds := time_energy_components_bounded (M := ‖M₁‖) (hRange z) hs hq₀ hLower hS hM₁ (hR' z)
  rw [Prod.norm_def]
  change max |h z*(S+‖M₁‖^2/v t x)| |h z*S+(deriv h z/s)*‖M₁‖^2| ≤ K
  exact max_le (hBounds.1.trans (le_add_of_nonneg_right (by positivity : 0 ≤ R*D^2/s)))
    (hBounds.2.trans (by dsimp only [K]; linarith only [div_nonneg (sq_nonneg D) hq₀.le]))

end YauGap.Geometry
