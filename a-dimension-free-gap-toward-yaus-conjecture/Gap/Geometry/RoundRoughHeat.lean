module

public import Gap.Geometry.RoundHeatGradient
public import Gap.Geometry.TensorRoughMetric
public import Gap.Geometry.TensorHeatTraceSplit

/-! # The genuine rough heat equation and the rotation restoration formula -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem scalarRotationHeat_derivative (hn : 0 < n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => scalarRotationHeat hn (Real.toNNReal s) f x)
      (lapS (scalarRotationHeat hn (Real.toNNReal t) f) x) t := by
  let K := Heat.kernel n
  have h := (Heat.heat_solves hn hf).2.2.2 t ht x hx
  have he : (fun s => scalarRotationHeat hn (Real.toNNReal s) f x) =ᶠ[𝓝 t]
      fun s => Selection.heatApply K s f x := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact scalarRotationHeat_eq_heatApply hn hs hf.continuous hx
  have hLap := lapS_eqOn_round hn (scalarRotationHeat_contDiff hn _ hf)
    ((Heat.heat_solves hn hf).2.1 t ht)
    (fun y hy => scalarRotationHeat_eq_heatApply hn ht hf.continuous hy) hx
  rw [hLap]
  exact h.congr_of_eventuallyEq he

/-- The trace of the actual tangent endomorphism, computed in the ambient
space because the radial eigenvalue is zero. -/
def roundTensorTrace (V : Amb n → End n) (x : Amb n) : ℝ :=
  LinearMap.trace ℝ (Amb n) (V x).toLinearMap

theorem contDiff_roundTensorTrace {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (roundTensorTrace V) := by
  let L := ((LinearMap.trace ℝ (Amb n)).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  exact L.contDiff.comp hV

/-- Rough heat obtained by removing the explicitly computed stabilizer
action from the genuine round group heat. The differential characterization
is `roundRoughHeat_derivative`. -/
def roundRoughHeat (hn : 0 < n) (t : NNReal) (V : Amb n → End n) : Amb n → End n :=
  undoRotationTrace hn t V (roundTensorTrace V)

theorem roundRoughHeat_contDiff (hn : 0 < n) (t : NNReal)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (roundRoughHeat hn t V) :=
  undoRotationTrace_contDiff hn t hV (contDiff_roundTensorTrace hV)

@[simp] theorem roundRoughHeat_zero (hn : 0 < n) (V : Amb n → End n) :
    roundRoughHeat hn 0 V = V := by
  funext x
  simp [roundRoughHeat, undoRotationTrace]
  exact zero_smul ℝ (proj x)

theorem roundRoughHeat_trace (hn : 0 < n) (t : NNReal)
    {V : Amb n → End n} (hV : Continuous V)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    roundTensorTrace (roundRoughHeat hn t V) x = scalarRotationHeat hn t (roundTensorTrace V) x :=
  undoRotationTrace_hasTrace hn t hV (fun _ _ => rfl) hx

private theorem hasDerivAt_trace_restoration {F p : ℝ → ℝ} {a m G D E t : ℝ}
    (hF : HasDerivAt F (D + a*(m⁻¹*p t*G-F t)) t) (hp : HasDerivAt p E t) :
    HasDerivAt
      (fun s => Real.exp (a*s)*F s + ((1-Real.exp (a*s))*m⁻¹*p s)*G)
      (Real.exp (a*t)*D + ((1-Real.exp (a*t))*m⁻¹*E)*G) t := by
  have hq : HasDerivAt (fun s => Real.exp (a*s)) (Real.exp (a*t)*a) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul a).exp
  have hP := (((hasDerivAt_const t (1 : ℝ)).sub hq).mul_const m⁻¹).mul hp
  have hd := (hq.mul hF).add (hP.mul_const G)
  convert hd using 1
  simp only [Pi.sub_apply]
  ring

/-- At every positive time this field solves the genuine spherical rough heat
equation, with the tensor values tested against arbitrary ambient vectors. -/
theorem roundRoughHeat_derivative (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ z, ‖z‖ = Real.sqrt (n : ℝ) → ∀ a b, ⟪a,V z b⟫_ℝ = ⟪b,V z a⟫_ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (u v : Amb n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ⟪u,roundRoughHeat hn (Real.toNNReal s) V x v⟫_ℝ)
      ⟪u,roughLapTensor (roundRoughHeat hn (Real.toNNReal t) V) x v⟫_ℝ t := by
  let m : ℝ := (n : ℝ)+1
  let a : ℝ := 2*m/(n : ℝ)
  let w := fun s => tensorRotationHeat hn (Real.toNNReal s) V
  let p := fun s => scalarRotationHeat hn (Real.toNNReal s) (roundTensorTrace V)
  let F := fun s : ℝ => ⟪u,w s x v⟫_ℝ
  let G := ⟪u,proj x v⟫_ℝ
  let D := ⟪u,roughLapTensor (w t) x v⟫_ℝ
  let E := lapS (p t) x
  have htr : roundTensorTrace (w t) x = p t x :=
    tensorRotationHeat_trace hn _ hV.continuous x
  have hW : ContDiff ℝ ∞ (w t) := tensorRotationHeat_contDiff hn _ hV
  have hP : ContDiff ℝ ∞ (p t) := scalarRotationHeat_contDiff hn _ (contDiff_roundTensorTrace hV)
  have hF : HasDerivAt F (D+a*(m⁻¹*p t x*G-F t)) t := by
    have h := round_tensor_heat_derivative hn hV hTan hSym hx u v ht
    change HasDerivAt F ⟪u,(roughLapTensor (w t) x +
      (2/(n : ℝ)) • (roundTensorTrace (w t) x • proj x - m • w t x)) v⟫_ℝ t at h
    rw [htr] at h
    convert h using 1
    change D+a*(m⁻¹*p t x*G-F t) =
      ⟪u,roughLapTensor (w t) x v + (2/(n : ℝ)) • (p t x • proj x v-m • w t x v)⟫_ℝ
    rw [inner_add_right, real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    have hm : m ≠ 0 := by dsimp [m]; positivity
    dsimp only [a]
    field_simp [hm]
    ring
  have hp : HasDerivAt (fun s => p s x) E t :=
    scalarRotationHeat_derivative hn (contDiff_roundTensorTrace hV) hx ht
  have hd := hasDerivAt_trace_restoration hF hp
  have harg (s : ℝ) (hs : 0 < s) :
      Real.exp (2*m*((Real.toNNReal s : NNReal) : ℝ)/(n : ℝ)) = Real.exp (a*s) := by
    rw [Real.coe_toNNReal s hs.le]
    congr 1
    dsimp only [a]
    ring
  have hform (s : ℝ) (hs : 0 < s) :
      roundRoughHeat hn (Real.toNNReal s) V =
        fun y => Real.exp (a*s) • w s y + ((1-Real.exp (a*s))*m⁻¹) • (p s y • proj y) := by
    funext y
    change Real.exp (2*m*((Real.toNNReal s : NNReal) : ℝ)/(n : ℝ)) • w s y +
      ((1-Real.exp (2*m*((Real.toNNReal s : NNReal) : ℝ)/(n : ℝ)))*m⁻¹*p s y) • proj y = _
    rw [harg s hs, smul_smul]
  have he : (fun s => ⟪u,roundRoughHeat hn (Real.toNNReal s) V x v⟫_ℝ) =ᶠ[𝓝 t]
      fun s => Real.exp (a*s)*F s + ((1-Real.exp (a*s))*m⁻¹*p s x)*G := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [hform s hs]
    change ⟪u,Real.exp (a*s) • w s x v + ((1-Real.exp (a*s))*m⁻¹) • (p s x • proj x v)⟫_ℝ = _
    rw [inner_add_right, real_inner_smul_right, smul_smul, real_inner_smul_right]
  have hPG : ContDiff ℝ ∞ (fun y => p t y • proj y) := hP.smul contDiff_proj
  have hL := roughLapTensor_add_smul hW hPG
    (Real.exp (a*t)) ((1-Real.exp (a*t))*m⁻¹) x
  rw [hform t ht, hL, roughLapTensor_scalar_metric hn hP hx]
  change HasDerivAt _ ⟪u,Real.exp (a*t) • roughLapTensor (w t) x v +
    ((1-Real.exp (a*t))*m⁻¹) • (E • proj x v)⟫_ℝ t
  rw [inner_add_right, real_inner_smul_right, smul_smul, real_inner_smul_right]
  exact hd.congr_of_eventuallyEq he

/-- Equation (T14) on the physical normalized sphere. -/
theorem round_tensor_rotation_formula (hn : 0 < n) (t : NNReal) (V : Amb n → End n)
    (x : Amb n) :
    tensorRotationHeat hn t V x =
      restoreRotationTrace (t : ℝ) (roundRoughHeat hn t V)
        (scalarRotationHeat hn t (roundTensorTrace V)) x :=
  (restore_undoRotationTrace hn t V (roundTensorTrace V) x).symm

/-- The second identity in (T13) for the genuine rough heat. -/
theorem roundRoughHeat_divergence (hn : 0 < n) (t : NNReal)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V)
    (hDiv : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → divTensor V x = gradS (roundTensorTrace V) x)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    divTensor (roundRoughHeat hn t V) x =
      roughDivergenceFactor n (t : ℝ) • gradS (scalarRotationHeat hn t (roundTensorTrace V)) x :=
  undoRotationTrace_divergence hn t hV (contDiff_roundTensorTrace hV) hDiv hx

end YauGap.Geometry
