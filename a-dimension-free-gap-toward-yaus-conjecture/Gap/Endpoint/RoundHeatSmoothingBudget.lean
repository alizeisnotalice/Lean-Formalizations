module

public import Gap.Endpoint.RoundHeatPrimitiveGraph
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Set Moving Selection Recovery Geometry YauGap.Limit
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ}

theorem roundHeatL2At_continuous (hn : 0 < n) (f : RoundL2 n) :
    Continuous (fun r => roundHeatL2At hn r f) := by
  have hc := roundHeatOperator_continuousOn hn (Heat.actual_heat_kernel hn) f
  have hmax : Continuous (fun r : ℝ => max r 0) := continuous_id.max continuous_const
  have hc' := hc.comp_continuous hmax (fun r => le_max_right r 0)
  apply hc'.congr
  intro r
  change roundHeatL2At hn (max r 0) f = roundHeatL2At hn r f
  by_cases hr : 0 ≤ r
  · rw [max_eq_left hr]
  · have hr' : r ≤ 0 := (lt_of_not_ge hr).le
    simp [max_eq_right hr', roundHeatL2At, roundHeatOperator, not_lt.mpr hr']

/-- The strong positive-time generator identity, obtained from the physical
finite-time primitive on the closed second-order graph. -/
theorem roundHeatL2At_hasDerivAt (hn : 0 < n) (u : RoundDomain n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => roundHeatL2At hn r (roundH2Value u))
      (-(roundHeatL2At hn t (roundH2D n u))) t := by
  let g := fun r => roundHeatL2At hn r (roundH2D n u)
  have hc : Continuous g := roundHeatL2At_continuous hn _
  have hi : HasDerivAt (fun b => ∫ a in 0..b, g a) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hD : HasDerivAt (fun b => roundH2Value u - ∫ a in 0..b, g a) (-g t) t := by
    change HasDerivAt ((fun _ : ℝ => roundH2Value u) - fun b => ∫ a in 0..b, g a) (-g t) t
    simpa only [zero_sub] using (hasDerivAt_const t (roundH2Value u)).sub hi
  apply hD.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with b hb
  have he := roundHeatL2Primitive_D hn hb.le u
  change (∫ a in 0..b, g a) = _ at he
  rw [he, sub_sub_cancel]

theorem roundHeatL2At_comp_apply (hn : 0 < n) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r)
    (f : RoundL2 n) :
    roundHeatL2At hn (t+r) f = roundHeatL2At hn t (roundHeatL2At hn r f) :=
  DFunLike.congr_fun
    (roundHeatOperator_comp hn (Heat.actual_heat_kernel hn) (Heat.joint_laplacian hn) hr ht) f

theorem roundHeatL2At_inner_double (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (f g : RoundL2 n) :
    ⟪f, roundHeatL2At hn (2*t) g⟫_ℝ = ⟪roundHeatL2At hn t f, roundHeatL2At hn t g⟫_ℝ := by
  rw [two_mul, roundHeatL2At_comp_apply hn ht ht]
  exact (roundHeatOperator_symmetric (Heat.actual_heat_kernel hn) t _ _).symm

/-- Dimension-free scalar estimates for the actual sphere heat, with smooth
initial data. Both estimates use the same normalized volume. -/
theorem roundHeatL2_smooth_data_budget (hn : 0 < n)
    (f : SmoothSphereTests n) {t : ℝ} (ht : 0 < t) :
    let u := smoothRoundH2 (round n) (round_support n) f.val (SmoothSphereTests.smooth f)
    ⟪roundHeatL2At hn t (roundH2Value u), roundHeatL2At hn t (roundH2D n u)⟫_ℝ ≤
      ‖roundH2Value u‖ ^ 2 / (2*t) ∧
      ‖roundHeatL2At hn t (roundH2D n u)‖ ^ 2 ≤ ‖roundH2Value u‖ ^ 2 / t^2 := by
  let u := smoothRoundH2 (round n) (round_support n) f.val (SmoothSphereTests.smooth f)
  let P := roundHeatL2At hn
  let v := roundH2Value u
  let d := roundH2D n u
  let F := fun r => ⟪v, P (2*r) v⟫_ℝ
  let G := fun r => ⟪d, P (2*r) v⟫_ℝ
  let Q := fun r => ‖P r d‖ ^ 2
  have hFnonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ F r := by
    change 0 ≤ ⟪v, P (2*r) v⟫_ℝ
    rw [roundHeatL2At_inner_double hn hr, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hGnonneg (r : ℝ) (hr : 0 < r) : 0 ≤ G r := by
    obtain ⟨w, hV, hD⟩ := roundHeatL2_commutes_smooth hn (Heat.actual_heat_kernel hn)
      (Heat.joint_laplacian hn) hr f
    have hV' : roundH2Value w = P r v := by simpa [P,roundHeatOperator,hr] using hV
    have hD' : roundH2D n w = P r d := by simpa [P,roundHeatOperator,hr] using hD
    change 0 ≤ ⟪d, P (2*r) v⟫_ℝ
    rw [roundHeatL2At_inner_double hn hr.le, ← hD', ← hV', real_inner_comm,
      round_graph_green hn, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hDerivF (r : ℝ) (hr : 0 < r) :
      HasDerivAt F (-2 * G r) r := by
    have hPos : 0 < 2*r := by positivity
    have hL := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt _
      (roundHeatL2At_hasDerivAt hn u hPos)
    have hmul : HasDerivAt (fun x : ℝ => 2 * x) 2 r := by
      simpa using (hasDerivAt_id r).const_mul 2
    have H := hL.comp r hmul
    change HasDerivAt F (⟪v, -(P (2*r) d)⟫_ℝ * 2) r at H
    refine H.congr_deriv ?_
    rw [inner_neg_right, ← roundHeatOperator_symmetric (Heat.actual_heat_kernel hn) (2*r),
      real_inner_comm]
    dsimp only [G]
    ring
  have hDerivG (r : ℝ) (hr : 0 < r) :
      HasDerivAt G (-2 * Q r) r := by
    have hPos : 0 < 2*r := by positivity
    have hL := (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt _
      (roundHeatL2At_hasDerivAt hn u hPos)
    have hmul : HasDerivAt (fun x : ℝ => 2*x) 2 r := by
      simpa using (hasDerivAt_id r).const_mul 2
    have H := hL.comp r hmul
    change HasDerivAt G (⟪d, -(P (2*r) d)⟫_ℝ * 2) r at H
    refine H.congr_deriv ?_
    rw [inner_neg_right, roundHeatL2At_inner_double hn hr.le, real_inner_self_eq_norm_sq]
    dsimp only [Q]
    ring
  have hF' : Continuous F := continuous_const.inner ((roundHeatL2At_continuous hn v).comp
    (continuous_const.mul continuous_id))
  have hG' : Continuous G := continuous_const.inner ((roundHeatL2At_continuous hn v).comp
    (continuous_const.mul continuous_id))
  have hQ' : Continuous Q := (roundHeatL2At_continuous hn d).norm.pow 2
  have hAntiG : AntitoneOn G (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi _) hG'.continuousOn
      (fun r hr => (hDerivG r (by rwa [interior_Ioi] at hr)).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    rw [interior_Ioi] at hr
    rw [(hDerivG r hr).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  have hAntiQ : AntitoneOn Q (Ici 0) := by
    intro r hr b hb hrb
    have hShift : P b d = P (b-r) (P r d) := by
      have h := roundHeatL2At_comp_apply hn (sub_nonneg.mpr hrb) hr d
      simpa [sub_add_cancel] using h
    change ‖P b d‖ ^ 2 ≤ ‖P r d‖ ^ 2
    rw [hShift]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (roundHeatOperator_norm_apply_le (Heat.actual_heat_kernel hn) (b-r) (P r d)) 2
  have hZero : F 0 = ‖v‖ ^ 2 := by
    simp [F,P,roundHeatOperator]
  have hGbound (r : ℝ) (hr : 0 < r) : G r ≤ ‖v‖ ^ 2 / (2*r) := by
    have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le hF'.continuousOn
      (fun a ha => hDerivF a ha.1) ((hG'.const_mul (-2 : ℝ)).intervalIntegrable 0 r)
    rw [intervalIntegral.integral_const_mul, hZero] at hInt
    have hm := intervalIntegral.integral_mono_on_of_le_Ioo hr.le (intervalIntegrable_const (μ := volume))
      (hG'.intervalIntegrable 0 r) (fun a ha => hAntiG ha.1 hr ha.2.le)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
    apply (le_div_iff₀ (by positivity : 0 < 2*r)).mpr
    nlinarith only [hInt, hm, hFnonneg r hr.le]
  have hQbound : Q t ≤ ‖v‖ ^ 2 / t^2 := by
    have hhalf : 0 < t/2 := half_pos ht
    have htH : t/2 ≤ t := (half_lt_self ht).le
    have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htH hG'.continuousOn
      (fun a ha => hDerivG a (hhalf.trans ha.1)) ((hQ'.const_mul (-2 : ℝ)).intervalIntegrable (t/2) t)
    rw [intervalIntegral.integral_const_mul] at hInt
    have hm := intervalIntegral.integral_mono_on htH (intervalIntegrable_const (μ := volume))
      (hQ'.intervalIntegrable (t/2) t)
      (fun a ha => hAntiQ (hhalf.le.trans ha.1) ht.le ha.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    have htb : t * Q t ≤ G (t/2) := by
      nlinarith only [hInt, hm, hGnonneg t ht]
    have hgb := hGbound (t/2) hhalf
    rw [show 2 * (t/2) = t by ring] at hgb
    apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
    have hh := (le_div_iff₀ ht).mp (htb.trans hgb)
    nlinarith only [hh]
  have hGAt : G t = ⟪P t v, P t d⟫_ℝ := by
    change ⟪d, P (2*t) v⟫_ℝ = _
    rw [roundHeatL2At_inner_double hn ht.le, real_inner_comm]
  exact ⟨hGAt ▸ hGbound t ht, hQbound⟩

/-- The corresponding volume gradient and Hessian budgets for arbitrary
round L² input, evaluated on the actual kernel-smoothed representative.
Splitting the time in half avoids any assumption on the initial derivative. -/
theorem actual_roundHeat_smoothing_budget (hn : 0 < n)
    (f : RoundL2 n) {t : ℝ} (ht : 0 < t) :
    let p := heatApply (Heat.kernel n) t f
    (∫ x, p x ^ 2 ∂round n) ≤ ‖f‖ ^ 2 ∧
    (∫ x, ‖gradS p x‖ ^ 2 ∂round n) ≤ ‖f‖ ^ 2 / t ∧
    (∫ x, hsSq (hessS p x) ∂round n) + (∫ x, ‖gradS p x‖ ^ 2 ∂round n) ≤
      4 * ‖f‖ ^ 2 / t ^ 2 := by
  let K := Heat.kernel n
  let hK := Heat.actual_heat_kernel hn
  let P := roundHeatL2At hn
  have ht₂ : 0 < t/2 := half_pos ht
  let f₂ : SmoothSphereTests n := ⟨heatApply K (t/2) f, roundHeatL2_smooth hK ht₂ f⟩
  let z := smoothRoundH2 (round n) (round_support n) f₂.val (SmoothSphereTests.smooth f₂)
  let p := heatApply K t f
  let hp := roundHeatL2_smooth hK ht f
  let u := smoothRoundH2 (round n) (round_support n) p hp
  have hVZ : roundH2Value z = P (t/2) f := by
    change _ = roundHeatOperator hK (t/2) f
    rw [roundHeatOperator, dite_eq_left ht₂]
    exact (roundHeatL2_eq_toLp hK ht₂ f).symm
  have hVU : roundH2Value u = P t f := by
    change _ = roundHeatOperator hK t f
    rw [roundHeatOperator, dite_eq_left ht]
    exact (roundHeatL2_eq_toLp hK ht f).symm
  have hPZ : P (t/2) (roundH2Value z) = roundH2Value u := by
    rw [hVZ, ← roundHeatL2At_comp_apply hn ht₂.le ht₂.le, show t/2+t/2=t by ring, hVU]
  obtain ⟨w, hV, hD⟩ := roundHeatL2_commutes_smooth hn hK (Heat.joint_laplacian hn) ht₂ f₂
  have hV' : roundH2Value w = P (t/2) (roundH2Value z) := by
    change roundH2Value w = roundHeatOperator hK (t/2) (roundH2Value z)
    simpa only [roundHeatOperator, dite_eq_left ht₂] using hV
  have hD' : roundH2D n w = P (t/2) (roundH2D n z) := by
    change roundH2D n w = roundHeatOperator hK (t/2) (roundH2D n z)
    simpa only [roundHeatOperator, dite_eq_left ht₂] using hD
  have hw : w = u := roundH2Value_injective hn (hV'.trans hPZ)
  rw [hw] at hD'
  have hNorm (r : ℝ) : ‖P r f‖ ^ 2 ≤ ‖f‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (roundHeatOperator_norm_apply_le hK r f) 2
  have hVae : roundH2Value u =ᵐ[round n] p :=
    (memLp_roundSupport (round_support n) hp.continuous).coeFn_toLp
  have hrNorm {v : RoundL2 n} {g : Amb n → ℝ} (h : v =ᵐ[round n] g) :
      ‖v‖ ^ 2 = ∫ x, g x ^ 2 ∂round n := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h] with x hx
    rw [real_inner_self_eq_norm_sq, hx, Real.norm_eq_abs, sq_abs]
  have hm : ‖roundH2Value u‖ ^ 2 = ∫ x, p x ^ 2 ∂round n := hrNorm hVae
  have hGrad : ⟪roundH2Value u, roundH2D n u⟫_ℝ =
      ∫ x, ‖gradS p x‖ ^ 2 ∂round n := by
    rw [round_graph_green hn, real_inner_self_eq_norm_sq]
    exact norm_sq_toLp (memLp_roundSupport (round_support n) (Moving.contDiff_roundGrad hp).continuous)
  have hLap : ‖roundH2D n u‖ ^ 2 = ∫ x, lapS p x ^ 2 ∂round n := by
    simpa only [neg_sq] using hrNorm (roundH2D_smooth_ae hp)
  have hh := roundHeatL2_smooth_data_budget hn f₂ ht₂
  change ⟪P (t/2) (roundH2Value z), P (t/2) (roundH2D n z)⟫_ℝ ≤
      ‖roundH2Value z‖ ^ 2 / (2*(t/2)) ∧
      ‖P (t/2) (roundH2D n z)‖ ^ 2 ≤ ‖roundH2Value z‖ ^ 2 / (t/2)^2 at hh
  rw [hPZ, ← hD', hVZ, hGrad, hLap, show 2*(t/2)=t by ring] at hh
  have hG := hh.1.trans (div_le_div_of_nonneg_right (hNorm _) ht.le)
  have hD' := hh.2.trans (div_le_div_of_nonneg_right (hNorm _) (sq_nonneg _))
  change (∫ x, p x ^ 2 ∂round n) ≤ ‖f‖ ^ 2 ∧
    (∫ x, ‖gradS p x‖ ^ 2 ∂round n) ≤ ‖f‖ ^ 2 / t ∧
    (∫ x, hsSq (hessS p x) ∂round n) + (∫ x, ‖gradS p x‖ ^ 2 ∂round n) ≤
      4 * ‖f‖ ^ 2 / t ^ 2
  have hBoch := Geometry.round_bochner hn (f := p) hp
  rw [hBoch]
  have hq : ‖f‖ ^ 2 / (t/2)^2 = 4 * ‖f‖ ^ 2 / t ^ 2 := by
    field_simp [ht.ne']
    ring
  refine ⟨?_, hG, hD'.trans_eq hq⟩
  rw [← hm,hVU]
  exact hNorm t

/-- The two scaled volume norms of the true heat of an exceptional set,
as used at the start of (P:23). The constant depends only on the fixed
heat fraction and is uniform in the dimension, the time and the set. -/
theorem actual_exceptional_center_heat_budget (hn : 0 < n)
    (D : Set (Amb n)) (hD : MeasurableSet D) {t s ε : ℝ}
    (ht : 0 < t) (hs : 0 ≤ s) (hε : 0 < ε) :
    let p := heatApply (Heat.kernel n) (ε*t) (D.indicator (fun _ => (1 : ℝ)))
    (s/t) * (t⁻¹ * (∫ x, p x ^ 2 ∂round n) + ∫ x, ‖gradS p x‖ ^ 2 ∂round n) +
      s * (t⁻¹ * (∫ x, ‖gradS p x‖ ^ 2 ∂round n) + ∫ x, hsSq (hessS p x) ∂round n) ≤
      (1 + 2/ε + 4/ε^2) * ((s/t^2) * (round n).real D) := by
  let f : RoundL2 n := indicatorConstLp 2 hD.nullMeasurableSet (measure_ne_top (round n) D) (1 : ℝ)
  let w := D.indicator (fun _ => (1 : ℝ))
  let p := heatApply (Heat.kernel n) (ε*t) w
  let q := heatApply (Heat.kernel n) (ε*t) f
  let m := (round n).real D
  have hεt : 0 < ε*t := mul_pos hε ht
  have heq : q = p := Recovery.heatApply_congr_ae_of_ne_zero (Heat.kernel n) hεt.ne' indicatorConstLp_coeFn
  have hNorm : ‖f‖ ^ 2 = m := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hLift : f =ᵐ[round n] w := indicatorConstLp_coeFn
    have hEq : (fun x => ⟪f x, f x⟫_ℝ) =ᵐ[round n] w := by
      filter_upwards [hLift] with x hx
      rw [hx]
      by_cases hxD : x ∈ D
      · simp [w, Set.indicator_of_mem hxD]
      · simp [w, Set.indicator_of_notMem hxD]
    rw [integral_congr_ae hEq]
    exact integral_indicator_one hD
  have hh := actual_roundHeat_smoothing_budget hn f hεt
  change (∫ x, q x ^ 2 ∂round n) ≤ ‖f‖ ^ 2 ∧ (∫ x, ‖gradS q x‖ ^ 2 ∂round n) ≤ ‖f‖ ^ 2 / (ε*t) ∧
    (∫ x, hsSq (hessS q x) ∂round n) + (∫ x, ‖gradS q x‖ ^ 2 ∂round n) ≤
      4 * ‖f‖ ^ 2 / (ε*t)^2 at hh
  rw [heq,hNorm] at hh
  have hDT : (∫ x, hsSq (hessS p x) ∂round n) ≤ 4 * m / (ε*t)^2 :=
    (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)).trans hh.2.2
  have hfirst := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hh.1 (inv_nonneg.mpr ht.le)) hh.2.1)
    (div_nonneg hs ht.le)
  have hsecond := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hh.2.1 (inv_nonneg.mpr ht.le)) hDT) hs
  refine (add_le_add hfirst hsecond).trans_eq ?_
  change _ = (1 + 2/ε + 4/ε^2) * (s/t^2*m)
  field_simp [ht.ne',hε.ne']
  ring

end YauGap.Endpoint
