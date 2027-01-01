module

public import Gap.Moving.CompactTimeQuadrature
public import Gap.Moving.ActualSaturation

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Moving

open YauGap.Geometry YauGap.Recovery YauGap.Limit

private abbrev SpatialJet (n : ℕ) := ℝ × (Amb n × ℝ)

private def spatialJetOf {n : ℕ} (f : Amb n → ℝ) (x : Amb n) : SpatialJet n :=
  (f x,gradS f x,lapS f x)

private theorem lapS_add {n : ℕ} {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    lapS (f+g) = lapS f+lapS g := by
  funext x
  change LinearMap.trace ℝ (Amb n) (hessS (f+g) x).toLinearMap =
    LinearMap.trace ℝ (Amb n) (hessS f x).toLinearMap + LinearMap.trace ℝ (Amb n) (hessS g x).toLinearMap
  rw [congrFun (hessS_add hf hg) x,Pi.add_apply,ContinuousLinearMap.toLinearMap_add,map_add]

private def smoothSpatialJet {n : ℕ} (x : Amb n) : SmoothSphereTests n →ₗ[ℝ] SpatialJet n where
  toFun f := spatialJetOf f.val x
  map_add' f g := by
    change spatialJetOf (f.val+g.val) x = spatialJetOf f.val x+spatialJetOf g.val x
    simp only [spatialJetOf,Prod.mk_add_mk,Pi.add_apply,gradS_add (SmoothSphereTests.smooth f)
      (SmoothSphereTests.smooth g),lapS_add (SmoothSphereTests.smooth f) (SmoothSphereTests.smooth g)]
  map_smul' c f := by
    change spatialJetOf (c • f.val) x = c • spatialJetOf f.val x
    simp only [spatialJetOf,Pi.smul_apply,gradS_smul _ (SmoothSphereTests.smooth f),
      lapS_smul _ (SmoothSphereTests.smooth f),Prod.smul_mk]

private theorem spatialJet_const {n : ℕ} (a : ℝ) (x : Amb n) :
    spatialJetOf (fun _ => a) x = (a,0,0) := by
  have hg : gradS (fun _ : Amb n => a) = fun _ => 0 := by
    funext y
    simp [gradS,gradient,fderiv_const_apply]
  simp [spatialJetOf,lapS,divS,covD,hg,fderiv_const_apply]

/-- One smooth ambient function approximates the value, gradient and
Laplacian of a time average on the whole compact physical sphere. -/
theorem exists_smooth_time_average_jet_approx {n : ℕ} {t U : ℝ} (htU : t ≤ U)
    {G : ℝ → Amb n → ℝ}
    (hG : ∀ r ∈ Icc t U, ContDiff ℝ ∞ (G r))
    (h₀ : ContinuousOn (fun p : Amb n × ℝ => G p.2 p.1) (univ ×ˢ Icc t U))
    (h₁ : ContinuousOn (fun p : Amb n × ℝ => fderiv ℝ (G p.2) p.1) (univ ×ˢ Icc t U))
    (h₂ : ContinuousOn (fun p : Amb n × ℝ => fderiv ℝ (gradS (G p.2)) p.1) (univ ×ˢ Icc t U))
    {α : ℝ} (hα : 0 < α) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let v := fun x => α*((∫ l in t..U, G l x)+β)
    ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x, ‖x‖ = Real.sqrt n →
        |v x-f x| ≤ δ ∧ ‖gradS v x-gradS f x‖ ≤ δ ∧ |lapS v x-lapS f x| ≤ δ := by
  let S := Metric.sphere (0 : Amb n) (Real.sqrt n)
  let D := (univ : Set (Amb n)) ×ˢ Icc t U
  let v := fun x => α*((∫ l in t..U, G l x)+β)
  let J := fun l x => spatialJetOf (G l) x
  let T := (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv
  have hG1 : ContinuousOn (fun z : Amb n × ℝ => gradS (G z.2) z.1) D :=
    (contDiff_roundProj.continuous.comp_continuousOn continuousOn_fst).clm_apply
      (T.continuous.comp_continuousOn h₁)
  have hP (x : Amb n) (B : End n) : roundLapPost x B =
      traceFiber n ((proj x).comp (B.comp (proj x))) := rfl
  have hG2 : ContinuousOn (fun z : Amb n × ℝ => lapS (G z.2) z.1) D := by
    let P := fun z : Amb n × ℝ => proj z.1
    let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
    have hP0 : ContinuousOn P D := (contDiff_roundProj.continuous.comp continuous_fst).continuousOn
    have hh := (traceFiber n).continuous.comp_continuousOn
      ((C.continuous.comp_continuousOn hP0).clm_apply
        ((C.continuous.comp_continuousOn h₂).clm_apply hP0))
    exact hh.congr (fun z _ => (hP z.1 _).symm)
  have hJs : ContinuousOn (fun z : Amb n × ℝ => J z.2 z.1) D :=
    h₀.prodMk (hG1.prodMk hG2)
  have hCc : ContinuousOn (Function.uncurry J) (Icc t U ×ˢ S) := by
    change ContinuousOn ((fun z : Amb n × ℝ => J z.2 z.1) ∘ Prod.swap) _
    exact hJs.comp continuous_swap.continuousOn (fun z hz => ⟨mem_univ _,hz.1⟩)
  obtain ⟨N,r,w,hw,hr,hQ⟩ := compact_time_quadrature (isCompact_sphere _ _) htU hCc (div_pos hδ hα)
  let g (i : ℕ) : SmoothSphereTests n := if hi : i < N then ⟨G (r i),hG _ (hr i hi)⟩ else 0
  let g₀ : SmoothSphereTests n := ⟨fun _ => β, by
    change ContDiff ℝ ∞ (fun _ : Amb n => β)
    exact contDiff_const⟩
  let f : SmoothSphereTests n := α • ((∑ i ∈ Finset.range N, w • g i)+g₀)
  refine ⟨f.val,SmoothSphereTests.smooth f,?_⟩
  intro x hx
  have hxS : x ∈ S := by simpa only [S,Metric.mem_sphere,dist_zero_right] using hx
  have hJI : IntervalIntegrable (fun l => J l x) volume t U := by
    have hC : ContinuousOn (fun l => J l x) (Icc t U) := hCc.uncurry_right x hxS
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le htU]
    exact hC
  have hT := round_time_integral_affine htU hG h₀ h₁ h₂ α β x
  let C₁ := ContinuousLinearMap.fst ℝ ℝ (Amb n × ℝ)
  let C₂ := (ContinuousLinearMap.fst ℝ (Amb n) ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (Amb n × ℝ))
  let C₃ := (ContinuousLinearMap.snd ℝ (Amb n) ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (Amb n × ℝ))
  have hjv : spatialJetOf v x = α • ((∫ l in t..U, J l x)+(β,0,0)) := by
    have h₁' := (C₁.intervalIntegral_comp_comm hJI).symm
    have h₂' := (C₂.intervalIntegral_comp_comm hJI).symm
    have h₃' := (C₃.intervalIntegral_comp_comm hJI).symm
    change (∫ l in t..U, J l x).1 = (∫ l in t..U, G l x) at h₁'
    change (∫ l in t..U, J l x).2.1 = (∫ l in t..U, gradS (G l) x) at h₂'
    change (∫ l in t..U, J l x).2.2 = (∫ l in t..U, lapS (G l) x) at h₃'
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change v x = α*((∫ l in t..U, J l x).1+β)
      rw [h₁']
    · change gradS v x = α • ((∫ l in t..U, J l x).2.1+0)
      rw [h₂',add_zero]
      exact hT.1
    · change lapS v x = α * ((∫ l in t..U, J l x).2.2+0)
      rw [h₃',add_zero]
      exact hT.2.1
  have hjf : spatialJetOf f.val x = α • ((∑ k ∈ Finset.range N, w • J (r k) x)+(β,0,0)) := by
    change smoothSpatialJet x f = _
    unfold f
    rw [map_smul,map_add,map_sum]
    have he : smoothSpatialJet x g₀ = (β,0,0) := spatialJet_const β x
    rw [he]
    congr 2
    apply Finset.sum_congr rfl
    intro k hk
    rw [map_smul]
    have hk' := Finset.mem_range.mp hk
    change w • spatialJetOf (g k).val x = w • J (r k) x
    have heq : (g k).val = G (r k) := by dsimp [g]; rw [dite_eq_left hk']
    rw [heq]
  have hNorm : ‖spatialJetOf v x-spatialJetOf f.val x‖ ≤ δ := by
    rw [hjv,hjf,← smul_sub,add_sub_add_right_eq_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hα]
    exact (mul_le_mul_of_nonneg_left (hQ x hxS) hα.le).trans_eq (by field_simp)
  have hN₁ := (norm_fst_le _).trans hNorm
  have hN₂ := (norm_fst_le _).trans ((norm_snd_le _).trans hNorm)
  have hN₃ := (norm_snd_le _).trans ((norm_snd_le _).trans hNorm)
  change ‖v x-f.val x‖ ≤ δ at hN₁
  change ‖gradS v x-gradS f.val x‖ ≤ δ at hN₂
  change ‖lapS v x-lapS f.val x‖ ≤ δ at hN₃
  exact ⟨by simpa only [Real.norm_eq_abs] using hN₁,hN₂,by simpa only [Real.norm_eq_abs] using hN₃⟩

end YauGap.Moving
