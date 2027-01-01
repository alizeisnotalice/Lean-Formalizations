module

public import Gap.Endpoint.CommonAveragedSpatial
public import Gap.Moving.ActualLogDisplacement

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Moving Selection Heat Recovery InnerProductSpace Metric
open scoped Topology ENNReal ContDiff InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- Value, gradient and Laplacian approximants of the actual common moving
scale, all built from its own smooth positive-time slices. -/
theorem CommonPhysicalSources.smooth_approx (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (htU : t ≤ S.U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧ ∀ x, ‖x‖ = Real.sqrt n →
      |S.scale t x-f x| ≤ δ ∧ ‖gradS (S.scale t) x-gradS f x‖ ≤ δ ∧
        |lapS (S.scale t) x-lapS f x| ≤ δ := by
  rw [S.scale_formula hs ht htU]
  have hJ := S.cutoff_jets hs ht
  exact exists_smooth_time_average_jet_approx htU hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2
    (show 0 < 96*t^96 by positivity) _ hδ

/-- The logarithmic spatial rates in (M:6) for a physically constructed
common source, with dimension-free constants. -/
theorem CommonPhysicalSources.log_spatial_rates (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ S.U) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := S.scale
    let g := Real.log ∘ v t
    0 < v t x ∧
      (-48 ≤ t*deriv (fun l => Real.log (v l x)) t ∧ t*deriv (fun l => Real.log (v l x)) t ≤ 96) ∧
      ‖gradS g x‖ ≤ 68/Real.sqrt t ∧ |lapS g x| ≤ 9360/t := by
  let v := S.scale
  let g := Real.log ∘ v t
  have htime := S.temporal hs hx ht htU
  have hspace := S.spatial hs ht (show t ≤ S.U by linarith only [ht,htU]) hx
  have hv : 0 < v t x := htime.1
  have hchain := round_log_chain hn hspace.2.2.1 hx hv hspace.2.2.2
  have hgrad : t*‖gradS g x‖^2 ≤ 4608 := by
    change gradS g x = (v t x)⁻¹ • gradS (v t) x ∧ _ at hchain
    rw [hchain.1,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv),mul_pow,inv_pow]
    have hbnd := hspace.1
    change t*‖gradS (v t) x‖^2 ≤ 4608*(v t x)^2 at hbnd
    have he : t*((v t x)^2)⁻¹*‖gradS (v t) x‖^2 =
        (t*‖gradS (v t) x‖^2)/(v t x)^2 := by ring
    rw [← mul_assoc,he]
    exact (div_le_iff₀ (pow_pos hv 2)).mpr hbnd
  have hLap : t*|lapS g x| ≤ 9360 := by
    have hEq₁ : lapS g x = (v t x)⁻¹*lapS (v t) x - ((v t x)^2)⁻¹*‖gradS (v t) x‖^2 := hchain.2
    have htri := mul_le_mul_of_nonneg_left (abs_sub ( (v t x)⁻¹*lapS (v t) x)
      (((v t x)^2)⁻¹*‖gradS (v t) x‖^2)) ht.le
    have hAbs : |((v t x)^2)⁻¹*‖gradS (v t) x‖^2| = ((v t x)^2)⁻¹*‖gradS (v t) x‖^2 :=
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _))
    rw [← hEq₁,abs_mul (v t x)⁻¹,abs_of_nonneg (inv_nonneg.mpr hv.le),hAbs] at htri
    have h₁ : t*((v t x)⁻¹*|lapS (v t) x|) ≤ 4752 := by
      have he : t*((v t x)⁻¹*|lapS (v t) x|) = (t*|lapS (v t) x|)/(v t x) := by ring
      rw [he]
      exact (div_le_iff₀ hv).mpr hspace.2.1
    have h₂ : t*(((v t x)^2)⁻¹*‖gradS (v t) x‖^2) ≤ 4608 := by
      have he : t*(((v t x)^2)⁻¹*‖gradS (v t) x‖^2) =
          (t*‖gradS (v t) x‖^2)/(v t x)^2 := by ring
      rw [he]
      exact (div_le_iff₀ (pow_pos hv 2)).mpr hspace.1
    linarith only [htri,h₁,h₂]
  refine ⟨hv,htime.2.1,?_,?_⟩
  · have hG : (‖gradS g x‖ * Real.sqrt t)^2 ≤ (68 : ℝ)^2 := by
      rw [mul_pow,Real.sq_sqrt ht.le]
      linarith only [hgrad]
    exact (le_div_iff₀ (Real.sqrt_pos.2 ht)).mpr (by nlinarith only [hG,show 0 ≤ ‖gradS g x‖*Real.sqrt t by positivity])
  · exact (le_div_iff₀ ht).mpr (by linarith only [hLap])


/-- Round heat at real time has the Gaussian tail in the actual logarithmic
coordinate of the common cutoff scale. -/
theorem CommonPhysicalSources.log_displacement (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {t h B : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U) (hh : 0 < h) (hB : 120000*h/t ≤ B)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let g := Real.log ∘ Q.scale t
    (∫ y in {y | B < |g y-g x|}, kernel n h x y ∂round n) ≤
      2*Real.exp (-(B^2*t)/(1920000*h)) := by
  let v := Q.scale t
  let g := Real.log ∘ v
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have hxS : x ∈ S := by simpa only [S,mem_sphere,dist_zero_right] using hx
  have htU' : t ≤ Q.U := by linarith only [ht,htU]
  have hSp (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :=
    Q.spatial hs ht htU' hy
  have hv : Continuous v := (hSp x hx).2.2.1.continuous
  obtain ⟨y₀,hy₀,hmin⟩ := (isCompact_sphere (0 : Amb n) _).exists_isMinOn
    ⟨x,hxS⟩ hv.continuousOn
  let m := v y₀
  have hm : 0 < m := (Q.temporal hs (show ‖y₀‖ = Real.sqrt n by simpa only [S,mem_sphere,dist_zero_right] using hy₀) ht htU).1
  have hmp (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : m ≤ v y := hmin
    (by simpa only [S,mem_sphere,dist_zero_right] using hy)
  have hB₀ : 0 < B := (show 0 < (120000:ℝ)*h/t by positivity).trans_le hB
  obtain ⟨G,hG,hGjet⟩ := exists_smooth_log_approx hn ht hm (v := v) hmp
    (fun y hy => (hSp y hy).1) (fun y hy => (hSp y hy).2.1)
    (fun d hd => Q.smooth_approx hs ht htU' hd)
    (show 0 < B/4 by positivity)
  let A₀ := {y : Amb n | B < |g y-g x|}
  let A₁ := {y : Amb n | B/2 ≤ G y-G x}
  let A₂ := {y : Amb n | B/2 ≤ -G y-(-G x)}
  let μ := roundTransition n h x
  let : IsProbabilityMeasure μ := roundTransition_probability hn hh hx
  have hA₀ : MeasurableSet A₀ := by
    have hcg : Measurable g := Real.measurable_log.comp hv.measurable
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (hcg.sub measurable_const))
  have hA₁ : MeasurableSet A₁ := measurableSet_le measurable_const (hG.continuous.measurable.sub measurable_const)
  have hA₂ : MeasurableSet A₂ := measurableSet_le measurable_const (hG.continuous.measurable.neg.sub measurable_const)
  have hSub : ∀ᵐ y ∂μ, y ∈ A₀ → y ∈ A₁ ∪ A₂ := by
    filter_upwards [roundTransition_support n h x] with y hy hyA
    change B < |g y-g x| at hyA
    have hT := abs_add_le (G y-G x) ((g y-G y)-(g x-G x))
    rw [show (G y-G x)+((g y-G y)-(g x-G x)) = g y-g x by ring] at hT
    have hT' := abs_sub (g y-G y) (g x-G x)
    have hyD := (hGjet y hy).1
    have hxD := (hGjet x hx).1
    change |g y-G y| ≤ B/4 at hyD
    change |g x-G x| ≤ B/4 at hxD
    have ht' : B/2 ≤ |G y-G x| := by linarith only [hT,hT',hyA,hyD,hxD]
    rcases le_total 0 (G y-G x) with he | he
    · rw [abs_of_nonneg he] at ht'
      exact Or.inl ht'
    · rw [abs_of_nonpos he] at ht'
      exact Or.inr (by change B/2 ≤ -G y-(-G x); linarith only [ht'])
  have hT₁ := round_heat_oneSided_tail hn hG (D := 30000) (by norm_num) ht hh hx
    (show 2*((30000 : ℝ)/t)*h ≤ B/2 by
      rw [show 2*((30000 : ℝ)/t)*h = (120000*h/t)/2 by ring]
      exact div_le_div_of_nonneg_right hB (by norm_num))
    (fun y hy => (hGjet y hy).2.1) (fun y hy => (hGjet y hy).2.2)
  have hNeg : ContDiff ℝ ∞ (-G) := hG.neg
  have hNeg₁ : ∀ y, ‖y‖ = Real.sqrt n → ‖gradS (-G) y‖^2 ≤ 30000/t := by
    intro y hy
    rw [show -G = (-1 : ℝ) • G by simp,congrFun (gradS_smul _ hG) y,Pi.smul_apply,neg_one_smul,norm_neg]
    exact (hGjet y hy).2.1
  have hNeg₂ : ∀ y, ‖y‖ = Real.sqrt n → |lapS (-G) y| ≤ 30000/t := by
    intro y hy
    rw [show -G = (-1 : ℝ) • G by simp,congrFun (lapS_smul _ hG) y,Pi.smul_apply,
      neg_one_smul,abs_neg]
    exact (hGjet y hy).2.2
  have hT₂ := round_heat_oneSided_tail hn hNeg (D := 30000) (by norm_num) ht hh hx
    (show 2*((30000 : ℝ)/t)*h ≤ B/2 by
      rw [show 2*((30000 : ℝ)/t)*h = (120000*h/t)/2 by ring]
      exact div_le_div_of_nonneg_right hB (by norm_num)) hNeg₁ hNeg₂
  have he : -((B/2)^2*t)/(16*30000*h) = -(B^2*t)/(1920000*h) := by ring
  rw [he] at hT₁ hT₂
  change (∫ y in A₀, kernel n h x y ∂round n) ≤ _
  rw [← roundTransition_real_apply hn hh hx hA₀]
  have hμA : μ A₀ ≤ μ A₁+μ A₂ := (measure_mono_ae hSub).trans (measure_union_le _ _)
  have hfin : μ A₁+μ A₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩
  have hhμ := ENNReal.toReal_mono hfin hμA
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    roundTransition_real_apply hn hh hx hA₁,roundTransition_real_apply hn hh hx hA₂] at hhμ
  change (∫ y in A₁, kernel n h x y ∂round n) ≤ _ at hT₁
  change (∫ y in A₂, kernel n h x y ∂round n) ≤ _ at hT₂
  exact hhμ.trans ((add_le_add hT₁ hT₂).trans_eq (by ring))

end YauGap.Endpoint
