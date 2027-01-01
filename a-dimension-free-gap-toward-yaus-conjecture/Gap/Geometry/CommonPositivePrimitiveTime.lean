module

public import Gap.Geometry.CommonLateBandPrimitive
public import Gap.Geometry.CommonShortBandPrimitive
public import Gap.Moving.PositivePrimitiveSymmetric

/-! # Common W9 primitive and testing against any finite positive spherical source -/

@[expose] public noncomputable section

open Filter MeasureTheory Set YauGap.Endpoint YauGap.Moving YauGap.Comparison YauGap.Transport YauGap.Heat
open scoped ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonPositivePrimitiveConstant (c C : ℝ) :=
  ((24*C*Real.exp 1935000)*(100/49:ℝ)+(144*C*Real.exp 1935000)/92)*
    commonGaussianOccupationConstant c C

theorem common_positive_primitive_measurable (S : CommonPhysicalSources hn p pair s ι) (hs : 0 ≤ s)
    (c C : ℝ) :
    Measurable (fun q : ℝ × Amb n =>
      positiveStressPrimitive (S.law.restrict (centralBand c C s S.scale q.1)) q.1 q.2) := by
  let P₀ (q : ℝ × ℝ × Amb n) := ∫⁻ y,positiveKernel n (q.2.1,q.2.2,y) ∂S.law.restrict
    (centralBand c C s S.scale q.1)
  let j (q : (ℝ × Amb n) × ℝ) := (q.1.1,q.2,q.1.2)
  have hM : Measurable j :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hP₀ : Measurable P₀ := commonBand_positiveKernel_measurable S hs c C
  have hP : Measurable (P₀ ∘ j) := hP₀.comp hM
  let K (q : (ℝ × Amb n) × ℝ) := ENNReal.ofReal (timeKernel q.1.1 q.2)
  have hK : Measurable K := by unfold K timeKernel; fun_prop
  have hS := (hK.mul hP).lintegral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))
  change Measurable (fun q : ℝ × Amb n => ∫⁻ l,K (q,l)*P₀ (j (q,l)) ∂volume.restrict (Ioi (0:ℝ)))
  exact hS

set_option maxHeartbeats 1000000 in
theorem common_positive_primitive_time (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {c C T : ℝ} (hc : 0 < c) (hcc : c ≤ C) (hT : 0 < T) (hTU : 2*T ≤ S.U)
    (hSmall : C*Real.exp 1920000*(2^52 : ℝ)*T^48 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∫⁻ t,positiveStressPrimitive (S.law.restrict (centralBand c C s S.scale t)) t x ∂logTime T) ≤
      ENNReal.ofReal (commonPositivePrimitiveConstant c C*s) := by
  let σ t := S.law.restrict (centralBand c C s S.scale t)
  let P₀ (q : ℝ × ℝ × Amb n) := ∫⁻ y,positiveKernel n (q.2.1,q.2.2,y) ∂σ q.1
  let j (q : ℝ × ℝ) := (q.1,q.2,x)
  let P t l := ENNReal.ofReal (timeKernel t l)*P₀ (j (t,l))
  let E t := Real.exp (-((max 0 (distBand c C s S.scale t x-240000))^2/1000000000))
  let B := (24*C*Real.exp 1935000)*(100/49:ℝ)*s
  let D := (144*C*Real.exp 1935000)*(commonGaussianOccupationConstant c C)*s/92
  let H := commonGaussianOccupationConstant c C
  have hO := commonGaussianOccupationConstant_nonneg hc hcc
  have hC := hc.trans_le hcc
  have hB : 0 ≤ B := by unfold B; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hP : Measurable (Function.uncurry P) := by
    have hF : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (timeKernel q.1 q.2)) := by unfold timeKernel; fun_prop
    have hM : Measurable j :=
      measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    have hP₀ : Measurable P₀ := commonBand_positiveKernel_measurable S hs.le c C
    have hB : Measurable (P₀ ∘ j) := hP₀.comp hM
    exact hF.mul hB
  let J t := ∫⁻ l in Ioi t,P t l
  have hJ : Measurable J := by
    let E := {q : ℝ × ℝ | q.1 < q.2}
    have hE : MeasurableSet E := measurableSet_lt measurable_fst measurable_snd
    have he (t : ℝ) : J t = ∫⁻ l,E.indicator (Function.uncurry P) (t,l) := by
      unfold J
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro l
      by_cases hl : l ∈ Ioi t
      · rw [indicator_of_mem hl,indicator_of_mem (show (t,l) ∈ E from hl)]
        rfl
      · rw [indicator_of_notMem hl,indicator_of_notMem (show (t,l) ∉ E from hl)]
    rw [show J = _ from funext he]
    exact (hP.indicator hE).lintegral_prod_right'
  have hPt : ∀ᵐ t ∂logTime T, positiveStressPrimitive (σ t) t x ≤ ENNReal.ofReal B*ENNReal.ofReal (E t)+J t := by
    filter_upwards [ae_time T] with t ht
    have hTU' : 2*t ≤ S.U := (mul_le_mul_of_nonneg_left ht.2 (by norm_num)).trans hTU
    have hsmall := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48)
      (show 0 ≤ C*Real.exp 1920000*(2^52:ℝ) by positivity)).trans hSmall
    have hS : Ioc 0 t ∪ Ioi t = Ioi 0 := by
      ext l
      constructor
      · rintro (hl|hl)
        · exact hl.1
        · exact ht.1.trans hl
      · intro hl
        rcases le_or_gt l t with hv|hv
        · exact Or.inl ⟨hl,hv⟩
        · exact Or.inr hv
    have hDis : Disjoint (Ioc 0 t) (Ioi t) := disjoint_left.mpr (fun _ h₁ h₂ => h₂.not_ge h₁.2)
    change (∫⁻ l in Ioi 0,P t l) ≤ _
    rw [← hS,lintegral_union measurableSet_Ioi hDis,← ENNReal.ofReal_mul hB]
    refine add_le_add ?_ le_rfl
    exact common_short_band_primitive S hs hc hcc ht.1 hTU' hsmall hx
  refine (lintegral_mono_ae hPt).trans ?_
  rw [lintegral_add_right _ hJ,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hE : (∫⁻ t,ENNReal.ofReal (E t) ∂logTime T) ≤ ENNReal.ofReal H := by
    have hh := common_gaussian_occupation S hs hc hcc hT hTU (z := 1) le_rfl hx
    simpa only [E,H,mul_one,one_pow,neg_div] using hh
  have hJb : (∫⁻ t,J t ∂logTime T) ≤ ENNReal.ofReal D :=
    common_late_band_primitive_time S hs hc hcc hT hTU hSmall hx
  refine (add_le_add (mul_le_mul_right hE _) hJb).trans_eq ?_
  rw [← ENNReal.ofReal_mul hB,← ENNReal.ofReal_add (mul_nonneg hB hO) hD]
  congr 1
  unfold commonPositivePrimitiveConstant B D
  ring

theorem common_positive_primitive_pair_time (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {c C T : ℝ} (hc : 0 < c) (hcc : c ≤ C) (hT : 0 < T) (hTU : 2*T ≤ S.U)
    (hSmall : C*Real.exp 1920000*(2^52 : ℝ)*T^48 ≤ 1)
    {ν : Measure (Amb n)} [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n) :
    (∫⁻ t,∫⁻ x,positiveStressPrimitive ν t x ∂S.law.restrict (centralBand c C s S.scale t) ∂logTime T) ≤
      ENNReal.ofReal (commonPositivePrimitiveConstant c C*s)*ν univ := by
  let σ t := S.law.restrict (centralBand c C s S.scale t)
  let : IsFiniteMeasure S.law := ⟨by exact (S.law_mass_sq_budget hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have he : (∫⁻ t,∫⁻ x,positiveStressPrimitive ν t x ∂σ t ∂logTime T) =
      ∫⁻ t,∫⁻ y,positiveStressPrimitive (σ t) t y ∂ν ∂logTime T := by
    apply lintegral_congr_ae
    filter_upwards [ae_time T] with t ht
    exact positiveStressPrimitive_pair_symm hn ht.1
  change (∫⁻ t,∫⁻ x,positiveStressPrimitive ν t x ∂σ t ∂logTime T) ≤ _
  rw [he,lintegral_lintegral_swap (common_positive_primitive_measurable S hs.le c C).aemeasurable]
  refine (lintegral_mono_ae (hν.mono fun x hx => common_positive_primitive_time S hs hc hcc hT hTU hSmall hx)).trans_eq ?_
  rw [lintegral_const,mul_comm]

end YauGap.Geometry
