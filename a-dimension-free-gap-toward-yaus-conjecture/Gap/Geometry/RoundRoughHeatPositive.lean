module

public import Gap.Geometry.RoughHeatMinimum
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Positivity and the order interval for the genuine rough heat -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem roundRoughHeat_tangent (hn : 0 < n) (t : NNReal) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ a b, ⟪a,V y b⟫_ℝ = ⟪b,V y a⟫_ℝ) :
    TangentRoundTensor (roundRoughHeat hn t V) := by
  intro y hy
  let m := (n : ℝ)+1
  let q := Real.exp (2*m*(t : ℝ)/(n : ℝ))
  let p := (1-q)*m⁻¹*scalarRotationHeat hn t (roundTensorTrace V) y
  have h := tensorRotationHeat_tangent hn t hV.continuous hTan hSym y hy
  constructor
  · change q • tensorRotationHeat hn t V y y + p • proj y y = 0
    rw [h.1,proj_position_zero hn hy,smul_zero,smul_zero,add_zero]
  · intro u
    change ⟪q • tensorRotationHeat hn t V y u + p • proj y u, y⟫_ℝ = 0
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,h.2,proj_tangent hn hy,
      mul_zero,mul_zero,add_zero]

set_option maxHeartbeats 700000 in
theorem positive_unit_of_solves_rough_heat (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {U : ℝ → Amb n → End n}
    (hU : ContinuousOn (Function.uncurry U) (Ici (0:ℝ) ×ˢ univ))
    (hSmooth : ∀ r ≥ 0, ContDiff ℝ ∞ (U r))
    (hTangent : ∀ r ≥ 0, TangentRoundTensor (U r))
    (hPDE : ∀ r > 0, ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ w,
      HasDerivAt (fun a => ⟪w,U a y w⟫_ℝ) ⟪w,roughLapTensor (U r) y w⟫_ℝ r)
    (hPos : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ v, ⟪v,y⟫_ℝ = 0 → 0 ≤ ⟪v,U 0 y v⟫_ℝ)
    {x v : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (hv : ‖v‖ = 1) (hvt : ⟪v,x⟫_ℝ = 0) :
    0 ≤ ⟪v,U t x v⟫_ℝ := by
  rcases ht.eq_or_lt with ht0 | ht'
  · subst t
    exact hPos x hx v hvt
  change 0 ≤ ⟪v,U t x v⟫_ℝ
  by_contra! hneg
  let ε := -⟪v,U t x v⟫_ℝ/(2*t)
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  let S := Icc 0 t ×ˢ roundUnitTangentBundle n
  let F : ℝ × Amb n × Amb n → ℝ := fun p =>
    ⟪p.2.2,U p.1 p.2.1 p.2.2⟫_ℝ + ε*p.1
  have hFc : ContinuousOn F S := by
    let a : ℝ × Amb n × Amb n → ℝ × Amb n := fun p => (p.1,p.2.1)
    let b : ℝ × Amb n × Amb n → Amb n := fun p => p.2.2
    have ha : Continuous a := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hb : Continuous b := continuous_snd.comp continuous_snd
    have hm : MapsTo a S (Ici (0:ℝ) ×ˢ (univ : Set (Amb n))) :=
      fun p hp => ⟨hp.1.1,mem_univ _⟩
    have hF1 : ContinuousOn (fun p : ℝ × Amb n × Amb n => U p.1 p.2.1) S :=
      hU.comp ha.continuousOn hm
    exact (hb.continuousOn.inner (hF1.clm_apply hb.continuousOn)).add
      ((continuous_fst.const_mul ε).continuousOn)
  have hst : (t,(x,v)) ∈ S := ⟨right_mem_Icc.mpr ht'.le,hx,hv,hvt⟩
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_roundUnitTangentBundle n)
  obtain ⟨p,hp,hMin⟩ := hS.exists_isMinOn ⟨_,hst⟩ hFc
  let r := p.1
  let y := p.2.1
  let w := p.2.2
  have hry : r ∈ Icc 0 t := hp.1
  have hy : ‖y‖ = Real.sqrt (n : ℝ) := hp.2.1
  have hw : ‖w‖ = 1 := hp.2.2.1
  have hwt : ⟪w,y⟫_ℝ = 0 := hp.2.2.2
  have heg : F (t,(x,v)) < 0 := by
    change ⟪v,U t x v⟫_ℝ+ε*t < 0
    have hE : ε*t = -⟪v,U t x v⟫_ℝ/2 := by
      dsimp only [ε]
      field_simp [ht'.ne']
    rw [hE]
    linarith
  have hr : 0 < r := by
    by_contra! hn0
    have h0 := le_antisymm hn0 hry.1
    have hFx : F p < 0 := (hMin hst).trans_lt heg
    change ⟪w,U r y w⟫_ℝ + ε*r < 0 at hFx
    rw [h0, mul_zero, add_zero] at hFx
    exact hFx.not_ge (hPos y hy w hwt)
  have hSpace : ∀ z ∈ roundUnitTangentBundle n, ⟪w,U r y w⟫_ℝ ≤ ⟪z.2,U r z.1 z.2⟫_ℝ := by
    intro z hz
    have h := hMin (show (r,z) ∈ S from ⟨hry,hz⟩)
    change ⟪w,U r y w⟫_ℝ + ε*r ≤ ⟪z.2,U r z.1 z.2⟫_ℝ + ε*r at h
    exact le_of_add_le_add_right h
  have hUr : ContDiff ℝ ∞ (U r) := hSmooth r hr.le
  have hUrTan : TangentRoundTensor (U r) := hTangent r hr.le
  have hD : 0 ≤ ⟪w,roughLapTensor (U r) y w⟫_ℝ :=
    roughLapTensor_nonneg_at_bundle_min hn (V := U r) hUr hUrTan (x := y) (v := w) hy hw hwt hSpace
  let f := fun r' => ⟪w,U r' y w⟫_ℝ + ε*r'
  have hMinT : IsMinOn f (Icc 0 t) r := by
    intro z hz
    have h := hMin (show (z,(y,w)) ∈ S from ⟨hz,hy,hw,hwt⟩)
    change f r ≤ f z at h
    exact h
  have hf : HasDerivAt f (⟪w,roughLapTensor (U r) y w⟫_ℝ + ε) r := by
    have hA : HasDerivAt (fun s => ⟪w,U s y w⟫_ℝ) ⟪w,roughLapTensor (U r) y w⟫_ℝ r :=
      hPDE r hr y hy w
    have hB : HasDerivAt (fun s : ℝ => ε*s) ε r := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id r).const_mul ε
    have hEq : f =ᶠ[𝓝 r] ((fun s => ⟪w,U s y w⟫_ℝ) + (fun s : ℝ => ε*s)) :=
      Eventually.of_forall fun _ => rfl
    exact (hA.add hB).congr_of_eventuallyEq hEq
  have hc : 0-r ∈ posTangentConeAt (Icc 0 t) r :=
    sub_mem_posTangentConeAt_of_segment_subset (by
      rw [segment_symm,segment_eq_Icc hr.le]
      exact Icc_subset_Icc_right hry.2)
  have hnon := hMinT.isLocalMinOn.hasFDerivWithinAt_nonneg hf.hasFDerivAt.hasFDerivWithinAt hc
  simp only [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,zero_sub] at hnon
  exact (not_le_of_gt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) (add_pos_of_nonneg_of_pos hD hε))) hnon

private theorem roundRoughHeat_positive_unit (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ a b, ⟪a,V y b⟫_ℝ = ⟪b,V y a⟫_ℝ)
    (hPos : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ v, ⟪v,y⟫_ℝ = 0 → 0 ≤ ⟪v,V y v⟫_ℝ)
    {x v : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (hv : ‖v‖ = 1) (hvt : ⟪v,x⟫_ℝ = 0) :
    0 ≤ ⟪v,roundRoughHeat hn (Real.toNNReal t) V x v⟫_ℝ := by
  refine positive_unit_of_solves_rough_heat hn ht (U := fun r => roundRoughHeat hn (Real.toNNReal r) V)
    (roundRoughHeat_joint_continuous hn hV).continuousOn
    (fun r _ => roundRoughHeat_contDiff hn _ hV)
    (fun r _ => roundRoughHeat_tangent hn _ hV hTan hSym)
    (fun r hr y hy w => roundRoughHeat_derivative hn hV hTan hSym hy w w hr) ?_ hx hv hvt
  intro y hy w hw
  simpa only [Real.toNNReal_zero,roundRoughHeat_zero] using hPos y hy w hw

/-- The genuine rough flow preserves positive semidefiniteness. -/
theorem roundRoughHeat_positive (hn : 0 < n) (t : NNReal) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ a b, ⟪a,V y b⟫_ℝ = ⟪b,V y a⟫_ℝ)
    (hPos : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ v, ⟪v,y⟫_ℝ = 0 → 0 ≤ ⟪v,V y v⟫_ℝ)
    {x v : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (hvt : ⟪v,x⟫_ℝ = 0) :
    0 ≤ ⟪v,roundRoughHeat hn t V x v⟫_ℝ := by
  by_cases hv : v = 0
  · simp [hv]
  · let w := ‖v‖⁻¹ • v
    have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hw : ‖w‖ = 1 := by
      change ‖‖v‖⁻¹ • v‖ = 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_cancel₀ hr.ne']
    have hwt : ⟪w,x⟫_ℝ = 0 := by
      change ⟪‖v‖⁻¹ • v,x⟫_ℝ = 0
      rw [real_inner_smul_left,hvt,mul_zero]
    have h := roundRoughHeat_positive_unit hn (NNReal.coe_nonneg t) hV hTan hSym hPos hx hw hwt
    rw [Real.toNNReal_coe] at h
    have he : v = ‖v‖ • w := by change v = ‖v‖ • (‖v‖⁻¹ • v); rw [smul_inv_smul₀ hr.ne']
    conv => rhs; rw [he]
    simp only [map_smul,real_inner_smul_left,real_inner_smul_right]
    exact mul_nonneg hr.le (mul_nonneg hr.le h)

end YauGap.Geometry
