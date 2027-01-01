module

public import Gap.Endpoint.CommonSaturatedJets

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Moving Selection Heat Recovery InnerProductSpace
open scoped Topology ENNReal ContDiff InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The two positive time-derivative budgets for the actual common
saturated scale. The positive jump at its upper time is included. -/
theorem CommonPhysicalSources.spatial_averaging_budget (S : CommonPhysicalSources hn p h s ι)
    (hs : 0 < s) {t : ℝ} (ht : 0 < t) (htU : t ≤ S.U) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := S.scale t x
    ∀ a ∈ ({(fun l => activeSaturation s S.raw l x),
      (fun l => activeSaturationRemainder s S.raw l x)} : Set (ℝ → ℝ)),
      let K := fun l => (l*deriv a l+48*a l)/l^97
      IntervalIntegrable K volume t S.U ∧ (∀ l ∈ Icc t S.U, 0 ≤ K l) ∧
        96*t^96*(∫ l in t..S.U, K l) ≤ 144*v := by
  dsimp only
  let H := S.raw
  let U := S.U
  let D := S.density
  let m₀ := fun l => saturatedScale s U heatCutoff D l x
  let c := scaleCeiling s
  let w := fun l => movingRawWeight H l x
  let m := fun l => activeSaturation s H l x
  let a := fun l => activeSaturationRemainder s H l x
  have hH (l : ℝ) (hl : l ∈ Ioc 0 U) : 0 < H l x :=
    S.raw_pos hs hx hl
  have hH' (l : ℝ) (hl : l ∈ Ioc 0 U) :
      DifferentiableAt ℝ (fun r => H r x) l ∧ -(201/400)*H l x/l ≤ deriv (fun r => H r x) l :=
    (S.raw_derivative hs.le hx hl)
  have hDEq (l : ℝ) (hl : l ∈ Ioc 0 U) : D l x = H l x :=
    congrFun (S.raw_eq_density hl).symm x
  have hDm : Measurable (fun l => D l x) := (S.density_measurable_bounded hs hx).1
  have hDP (l : ℝ) (hl : 0 < l) : 0 ≤ D l x := (S.density_measurable_bounded hs hx).2.1 l hl
  have hMi : IntegrableOn (fun l => m₀ l/l^97) (Ioi t) := saturatedScale_integrable hs hDP hDm ht
  have hTail (l : ℝ) (hl : U < l) : m₀ l = c l := by
    change saturatedScale s U heatCutoff D l x = c l
    rw [saturatedScale,ite_eq_right hl.not_ge]
  have hm (l : ℝ) (hl : l ∈ Icc t U) : m₀ l = m l := by
    change saturatedScale s U heatCutoff D l x = m l
    rw [saturatedScale,ite_eq_left hl.2,hDEq l ⟨ht.trans_le hl.1,hl.2⟩]
    rfl
  have hCeil (l : ℝ) (hl : l ∈ Icc t U) : m l ≤ c l :=
    mul_le_of_le_one_right (scaleCeiling_pos hs (ht.trans_le hl.1)).le (heatCutoff_le_one _)
  have hMA (l : ℝ) (hl : l ∈ Icc t U) : 0 < m l ∧ 0 ≤ a l ∧ a l ≤ m l := by
    have hP := S.saturation_bounds hs hx ⟨ht.trans_le hl.1,hl.2⟩
    exact ⟨hP.1,hP.2.1,hP.2.2.1⟩
  have hDer (l : ℝ) (hl : l ∈ Icc t U) :
      HasDerivAt m (deriv m l) l ∧ HasDerivAt a (deriv a l) l ∧
      0 ≤ l*deriv m l+48*m l ∧ 0 ≤ l*deriv a l+48*a l := by
    have hl₀ := ht.trans_le hl.1
    have hdH := hH' l ⟨hl₀,hl.2⟩
    have hwl := (hasDerivAt_id l).mul hdH.1.hasDerivAt
    change HasDerivAt w (1*H l x + l*deriv (fun r => H r x) l) l at hwl
    have hcD := hasDerivAt_scaleCeiling s hl₀
    have hcp := scaleCeiling_pos hs hl₀
    have hQ := hwl.div hcD hcp.ne'
    have hdM := hcD.mul ((hasDerivAt_heatCutoff (w l/c l)).comp l hQ)
    have hdA := hcD.mul ((hasDerivAt_cutoffRemainder (w l/c l)).comp l hQ)
    change HasDerivAt m _ l at hdM
    change HasDerivAt a _ l at hdA
    refine ⟨hdM.deriv.symm ▸ hdM,hdA.deriv.symm ▸ hdA,?_⟩
    have he := scaled_cutoff_time_derivative hl₀ hcp hcD hwl
    change (l*deriv m l+48*m l = _) ∧ (l*deriv a l+48*a l = _) at he
    have hHp := hH l ⟨hl₀,hl.2⟩
    have hE : 0 ≤ l*(1*H l x+l*deriv (fun r => H r x) l)+48*w l := by
      have hder : 0 ≤ deriv (fun r => H r x) l + (201/400)*H l x/l :=
        neg_le_iff_add_nonneg.mp (by simpa only [neg_mul,neg_div] using hdH.2)
      have heq : l*(1*H l x+l*deriv (fun r => H r x) l)+48*w l =
          l^2*(deriv (fun r => H r x) l + (201/400)*H l x/l) + (19399/400)*(l*H l x) := by
        dsimp [w,movingRawWeight]
        field_simp [hl₀.ne']
        <;> ring
      rw [heq]
      positivity
    rw [he.1,he.2]
    refine ⟨mul_nonneg (saturationSlope_nonneg _) hE,?_⟩
    exact mul_nonneg (mul_nonneg (neg_nonneg.mpr (saturationSlope_deriv_nonpos _))
      (div_nonneg (mul_nonneg hl₀.le hHp.le) hcp.le)) hE
  have derive (g : ℝ → ℝ) (hg : ∀ l ∈ Icc t U, g l ≤ m l)
      (hg₀ : 0 ≤ g t) (hgD : ∀ l ∈ Icc t U, HasDerivAt g (deriv g l) l)
      (hgP : ∀ l ∈ Icc t U, 0 ≤ l*deriv g l+48*g l) :
      IntervalIntegrable (fun l => (l*deriv g l+48*g l)/l^97) volume t U ∧
      (∀ l ∈ Icc t U, 0 ≤ (l*deriv g l+48*g l)/l^97) ∧
      96*t^96*(∫ l in t..U, (l*deriv g l+48*g l)/l^97) ≤ 144*scaleAverage m₀ t := by
    have hB := Moving.spatial_averaging_budget ht htU hgD hgP hg₀
      ((hg U ⟨htU,le_rfl⟩).trans (hCeil U ⟨htU,le_rfl⟩))
      (fun l hl => (hg l hl).trans_eq (hm l hl).symm) hMi hTail
    exact ⟨hB.1,fun l hl => div_nonneg (hgP l hl) (pow_nonneg (ht.trans_le hl.1).le _),hB.2⟩
  intro g hg
  rcases (Set.mem_insert_iff.mp hg) with hgm | hga
  · change g = m at hgm
    subst g
    exact derive m (fun _ _ => le_rfl) (hMA t ⟨le_rfl,htU⟩).1.le
      (fun l hl => (hDer l hl).1) (fun l hl => (hDer l hl).2.2.1)
  · have he := Set.mem_singleton_iff.mp hga
    change g = a at he
    subst g
    exact derive a (fun l hl => (hMA l hl).2.2) (hMA t ⟨le_rfl,htU⟩).2.1
      (fun l hl => (hDer l hl).2.1) (fun l hl => (hDer l hl).2.2.2)


set_option maxHeartbeats 500000 in
/-- The common scale splits into the integral over active heat time and
a spatially constant ceiling integral. -/
theorem CommonPhysicalSources.scale_formula (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (htU : t ≤ S.U) :
    let G := fun l y => activeSaturation s S.raw l y/l^97
    let β := ∫ l in Ioi S.U, scaleCeiling s l/l^97
    S.scale t = fun y => (96*t^96)*((∫ l in t..S.U, G l y)+β) := by
  dsimp only
  let U := S.U
  let H := S.raw
  let m := activeSaturation s H
  let G := fun l y => m l y / l^97
  let D := S.density
  have hJ := S.cutoff_jets hs ht
  change (∀ l ∈ Icc t U, ContDiff ℝ ∞ (G l)) ∧
    ContinuousOn (fun z : Amb n × ℝ => G z.2 z.1) (univ ×ˢ Icc t U) ∧
    ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (G z.2) z.1) (univ ×ˢ Icc t U) ∧
    ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (gradS (G z.2)) z.1) (univ ×ˢ Icc t U) at hJ
  have hMap (y : Amb n) : MapsTo (fun l => (y,l)) (Icc t U) (univ ×ˢ Icc t U) :=
    fun l hl => ⟨mem_univ _,hl⟩
  have hComp (y : Amb n) : ContinuousOn (fun l => G l y) (Icc t U) := by
    let f := fun z : Amb n × ℝ => G z.2 z.1
    let k := fun l : ℝ => (y,l)
    have hmap : Continuous k := continuous_const.prodMk continuous_id
    have hc : ContinuousOn f (univ ×ˢ Icc t U) := hJ.2.1
    change ContinuousOn (f ∘ k) (Icc t U)
    exact hc.comp hmap.continuousOn (hMap y)
  have hG (y : Amb n) : IntervalIntegrable (fun l => G l y) volume t U := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le htU]
    exact hComp y
  funext y
  change scaleAverage (fun l => saturatedScale s U heatCutoff D l y) t = _
  apply scaleAverage_split ht htU (hG y)
  · intro l hl
    change saturatedScale s U heatCutoff D l y/l^97 = G l y
    have hde : D l y = H l y := congrFun (S.raw_eq_density ⟨ht.trans hl.1,hl.2⟩).symm y
    rw [saturatedScale,ite_eq_left hl.2,hde]
    rfl
  · intro l hl
    change saturatedScale s U heatCutoff D l y = _
    rw [saturatedScale,ite_eq_right hl.not_ge]


set_option maxHeartbeats 900000 in
/-- Dimension-free spatial estimates for the actual common time-averaged
scale of Proposition 8.3. -/
theorem CommonPhysicalSources.spatial (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (htU : t ≤ S.U) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := S.scale t
    t*‖gradS v x‖^2 ≤ 4608*(v x)^2 ∧ t*|lapS v x| ≤ 4752*v x ∧
      Differentiable ℝ v ∧ DifferentiableAt ℝ (gradS v) x := by
  dsimp only
  let U := S.U
  let H := S.raw
  let m := activeSaturation s H
  let a := activeSaturationRemainder s H
  let G := fun l y => m l y / l^97
  let D := S.density
  let v := movingScale s U heatCutoff D t
  let α := 96*t^96
  let β := ∫ l in Ioi U, scaleCeiling s l/l^97
  have hα : 0 < α := by dsimp [α]; positivity
  have hU := ht.trans_le htU
  have hβ : 0 ≤ β := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
    exact div_nonneg (scaleCeiling_pos hs (ht.trans_le (htU.trans hl.le))).le
      (pow_nonneg (hU.trans hl).le _)
  have hJ := S.cutoff_jets hs ht
  change (∀ l ∈ Icc t U, ContDiff ℝ ∞ (G l)) ∧
    ContinuousOn (fun z : Amb n × ℝ => G z.2 z.1) (univ ×ˢ Icc t U) ∧
    ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (G z.2) z.1) (univ ×ˢ Icc t U) ∧
    ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (gradS (G z.2)) z.1) (univ ×ˢ Icc t U) at hJ
  have hMap (y : Amb n) : MapsTo (fun l => (y,l)) (Icc t U) (univ ×ˢ Icc t U) :=
    fun l hl => ⟨mem_univ _,hl⟩
  have hk (y : Amb n) : Continuous (fun l : ℝ => (y,l)) := continuous_const.prodMk continuous_id
  have hComp (y : Amb n) : ContinuousOn (fun l => G l y) (Icc t U) := by
    change ContinuousOn ((fun z : Amb n × ℝ => G z.2 z.1) ∘ (fun l : ℝ => (y,l))) (Icc t U)
    exact hJ.2.1.comp (hk y).continuousOn (hMap y)
  have hV : v = fun y => α*((∫ l in t..U, G l y)+β) :=
    S.scale_formula hs ht htU
  have hT := round_time_integral_affine (g := G) htU hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2 α β x
  change gradS (fun y => α*((∫ l in t..U, G l y)+β)) x = _ ∧
    lapS (fun y => α*((∫ l in t..U, G l y)+β)) x = _ ∧
    Differentiable ℝ (fun y => α*((∫ l in t..U, G l y)+β)) ∧
    DifferentiableAt ℝ (gradS (fun y => α*((∫ l in t..U, G l y)+β))) x at hT
  rw [← hV] at hT
  have hS (l : ℝ) (hl : l ∈ Icc t U) :=
    S.saturation_bounds hs hx ⟨ht.trans_le hl.1,hl.2⟩
  have hGP (l : ℝ) (hl : l ∈ Icc t U) : 0 < G l x :=
    div_pos (hS l hl).1 (pow_pos (ht.trans_le hl.1) _)
  have hSmooth (l : ℝ) (hl : l ∈ Icc t U) : ContDiff ℝ ∞ (m l) := by
    have hH := (S.raw_jets hs.le ht).1 l hl
    exact contDiff_const.mul (heatCutoff_smooth.comp ((contDiff_const.mul hH).div_const _))
  let Y := fun l => ‖gradS (G l) x‖
  let Q := fun l => Y l ^ 2/G l x
  let Z := fun l => |lapS (G l) x|
  let B := fun l => (l*deriv (fun r => m r x) l+48*m l x)/l^97
  let C := fun l => (l*deriv (fun r => a r x) l+48*a l x)/l^97
  have hGc : ContinuousOn (fun l => gradS (G l) x) (Icc t U) := by
    let T := (proj x).comp (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hF : ContinuousOn (fun l => fderiv ℝ (G l) x) (Icc t U) := by
      change ContinuousOn ((fun z : Amb n × ℝ => fderiv ℝ (G z.2) z.1) ∘
        (fun l : ℝ => (x,l))) (Icc t U)
      exact hJ.2.2.1.comp (hk x).continuousOn (hMap x)
    exact T.continuous.comp_continuousOn hF
  have hY : ContinuousOn Y (Icc t U) := hGc.norm
  have hYI : IntervalIntegrable Y volume t U := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le htU]
  have hQ : ContinuousOn Q (Icc t U) := (hY.pow 2).div (hComp x) (fun l hl => (hGP l hl).ne')
  have hQI : IntervalIntegrable Q volume t U := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le htU]
  have hZ : ContinuousOn Z (Icc t U) := by
    have hF : ContinuousOn (fun l => fderiv ℝ (gradS (G l)) x) (Icc t U) := by
      change ContinuousOn ((fun z : Amb n × ℝ => fderiv ℝ (gradS (G z.2)) z.1) ∘
        (fun l : ℝ => (x,l))) (Icc t U)
      exact hJ.2.2.2.comp (hk x).continuousOn (hMap x)
    exact ((roundLapPost x).continuous.comp_continuousOn hF).abs
  have hZI : IntervalIntegrable Z volume t U := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le htU]
  have hBud := S.spatial_averaging_budget hs ht htU hx
  have hB := hBud (fun l => m l x) (by left; rfl)
  have hC := hBud (fun l => a l x) (by right; exact mem_singleton_self _)
  change IntervalIntegrable B volume t U ∧ (∀ l ∈ Icc t U, 0 ≤ B l) ∧ α*(∫ l in t..U, B l) ≤ 144*v x at hB
  change IntervalIntegrable C volume t U ∧ (∀ l ∈ Icc t U, 0 ≤ C l) ∧ α*(∫ l in t..U, C l) ≤ 144*v x at hC
  have hQB (l : ℝ) (hl : l ∈ Icc t U) : t*Q l ≤ 32*B l := by
    have hp := (hS l hl).1
    have hl₀ := ht.trans_le hl.1
    have he : G l = (l^97)⁻¹ • m l := by funext y; simp only [Pi.smul_apply,smul_eq_mul,G,div_eq_mul_inv,mul_comm]
    have hEq : Q l = (‖gradS (m l) x‖^2/m l x)/l^97 := by
      unfold Q Y
      rw [he,congrFun (gradS_smul _ (hSmooth l hl)) x,Pi.smul_apply,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hl₀.le _))]
      change ((l^97)⁻¹ * ‖gradS (m l) x‖)^2 / ((l^97)⁻¹ * m l x) = _
      field_simp [hp.ne',hl₀.ne']
    have hh := div_le_div_of_nonneg_right (hS l hl).2.2.2.1 (pow_nonneg hl₀.le 97)
    have ht' := mul_le_mul_of_nonneg_right hl.1 (show 0 ≤ Q l by exact div_nonneg (sq_nonneg _) (hGP l hl).le)
    rw [hEq] at ht' ⊢
    have hEe : l*(‖gradS (m l) x‖^2/m l x)/l^97 = l*((‖gradS (m l) x‖^2/m l x)/l^97) := by ring
    rw [hEe] at hh
    exact ht'.trans (by simpa only [B,mul_div_assoc] using hh)
  have hZB (l : ℝ) (hl : l ∈ Icc t U) : t*Z l ≤ B l+32*C l := by
    have hl₀ := ht.trans_le hl.1
    have he : G l = (l^97)⁻¹ • m l := by funext y; simp only [Pi.smul_apply,smul_eq_mul,G,div_eq_mul_inv,mul_comm]
    have hEq : Z l = |lapS (m l) x|/l^97 := by
      unfold Z
      rw [he,congrFun (lapS_smul _ (hSmooth l hl)) x,Pi.smul_apply,smul_eq_mul,abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hl₀.le _)),div_eq_mul_inv,mul_comm]
    have hh := div_le_div_of_nonneg_right (hS l hl).2.2.2.2 (pow_nonneg hl₀.le 97)
    have ht' := mul_le_mul_of_nonneg_right hl.1 (abs_nonneg (lapS (G l) x))
    change t*Z l ≤ l*Z l at ht'
    rw [hEq] at ht' ⊢
    have heq : l*|lapS (m l) x|/l^97 = l*(|lapS (m l) x|/l^97) := by ring
    rw [heq,add_div,mul_div_assoc] at hh
    exact ht'.trans hh
  have hQa := intervalIntegral.integral_mono_on htU (hQI.const_mul t) (hB.1.const_mul 32) hQB
  simp only [intervalIntegral.integral_const_mul] at hQa
  have hZa := intervalIntegral.integral_mono_on htU (hZI.const_mul t) (hB.1.add (hC.1.const_mul 32)) hZB
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hB.1 (hC.1.const_mul 32),
    intervalIntegral.integral_const_mul] at hZa
  have hQb := mul_le_mul_of_nonneg_left hQa hα.le
  have hZb := mul_le_mul_of_nonneg_left hZa hα.le
  have hv : α*(∫ l in t..U, G l x) ≤ v x := by rw [hV]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hβ) hα.le
  have hv₀ : 0 ≤ v x := by
    have hi := intervalIntegral.integral_nonneg (μ := volume) htU (fun l hl => (hGP l hl).le)
    exact (mul_nonneg hα.le hi).trans hv
  have hQt : α*t*(∫ l in t..U, Q l) ≤ 4608*v x := by nlinarith only [hQb,hB.2.2]
  have hZt : α*t*(∫ l in t..U, Z l) ≤ 4752*v x := by nlinarith only [hZb,hB.2.2,hC.2.2]
  refine ⟨?_,?_,hT.2.2.1,hT.2.2.2⟩
  · change t*‖gradS v x‖^2 ≤ 4608*(v x)^2
    rw [hT.1]
    exact spatial_average_norm_sq ht.le htU hα.le hv₀ hY (hComp x) hGP hv hQt
  · change t*|lapS v x| ≤ 4752*v x
    rw [hT.2.1]
    exact spatial_average_abs ht.le htU hα.le hZt

end YauGap.Endpoint
