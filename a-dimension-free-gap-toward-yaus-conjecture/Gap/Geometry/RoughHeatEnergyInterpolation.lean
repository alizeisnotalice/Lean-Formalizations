module

public import Gap.Geometry.RoughHeatJointJets
public import Gap.Geometry.RoundRoughHeatPositive
public import Gap.Geometry.RoughHeatGradientPropagation
public import Gap.Geometry.HeatTraceActual

/-! # Pointwise energy interpolation for the actual rough heat -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace Metric
open scoped ContDiff Topology InnerProductSpace
open YauGap.Selection YauGap.Recovery

namespace YauGap.Geometry

variable {n : ℕ}

private theorem round_integrable_of_continuousOn {F : Amb n → ℝ}
    (h : ContinuousOn F {y | ‖y‖ = Real.sqrt (n : ℝ)}) : Integrable F (round n) := by
  have hc : IsCompact {y : Amb n | ‖y‖ = Real.sqrt (n : ℝ)} := by
    simpa only [sphere,dist_zero_right] using isCompact_sphere (0 : Amb n) (Real.sqrt n)
  have hI := h.integrableOn_compact (μ := round n) hc
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (round_support n)] at hI

set_option maxHeartbeats 700000 in
theorem round_moving_heat_derivative (hn : 0 < n)
    {E Z D : ℝ → Amb n → ℝ}
    (hE : ∀ r > 0, ContDiff ℝ ∞ (E r))
    (hEC : ContinuousOn (Function.uncurry E) (Ioi (0 : ℝ) ×ˢ {y | ‖y‖ = Real.sqrt (n : ℝ)}))
    (hZC : ContinuousOn (Function.uncurry Z) (Ioi (0 : ℝ) ×ˢ {y | ‖y‖ = Real.sqrt (n : ℝ)}))
    (hD : ∀ r > 0, ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      HasDerivAt (fun a => E a y) (Z r y) r)
    (hEq : ∀ r > 0, ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → -lapS (E r) y + Z r y = D r y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) {T s : ℝ} (hs : 0 < s) (hsT : s < T) :
    HasDerivAt (fun r => heatApply (Heat.kernel n) (T-r) (E r) x)
      (heatApply (Heat.kernel n) (T-s) (D s) x) s := by
  let K := Heat.kernel n
  let F := fun r y => K (T-r) x y * E r y
  let F' := fun r y => -lapS (K (T-r) x) y * E r y + K (T-r) x y * Z r y
  let S := {y : Amb n | ‖y‖ = Real.sqrt (n : ℝ)}
  let I := Icc (s/2) ((s+T)/2)
  have hKs := Heat.actual_heat_kernel hn
  have hKj := actual_roundKernelEvolution hn
  have hIs : I ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hsi : s ∈ I := mem_of_mem_nhds hIs
  have hI0 (r : ℝ) (hr : r ∈ I) : 0 < r := (half_pos hs).trans_le hr.1
  have hIT (r : ℝ) (hr : r ∈ I) : 0 < T-r := by
    have h := hr.2
    change r ≤ (s+T)/2 at h
    linarith
  have hSS : IsCompact S := by
    simpa only [S,sphere,dist_zero_right] using isCompact_sphere (0 : Amb n) (Real.sqrt n)
  have hS : ∀ᵐ y ∂round n, y ∈ S := round_support n
  let q : ℝ × Amb n → ℝ × Amb n × Amb n := fun p => (T-p.1,x,p.2)
  have hq : Continuous q := (continuous_const.sub continuous_fst).prodMk
    (continuous_const.prodMk continuous_snd)
  have hq' : MapsTo q (I ×ˢ S) (Ioi (0:ℝ) ×ˢ (S ×ˢ S)) :=
    fun p hp => ⟨hIT _ hp.1,hx,hp.2⟩
  have hDsub : I ×ˢ S ⊆ Ioi (0 : ℝ) ×ˢ S := fun p hp => ⟨hI0 _ hp.1,hp.2⟩
  have hC : ContinuousOn (Function.uncurry F') (I ×ˢ S) :=
    ((hKj.2.1.comp hq.continuousOn hq').neg.mul (hEC.mono hDsub)).add
      ((hKj.1.comp hq.continuousOn hq').mul (hZC.mono hDsub))
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hSS).exists_bound_of_continuousOn hC
  have hKc (r : ℝ) (hr : r ∈ I) : ContDiff ℝ ∞ (K (T-r) x) := by
    let i : Amb n → Amb n × Amb n := fun y => (x,y)
    let k : Amb n × Amb n → ℝ := fun p => K (T-r) p.1 p.2
    have hi : ContDiff ℝ ∞ i := contDiff_const.prodMk contDiff_id
    have hk : ContDiff ℝ ∞ k := hKs.1 (T-r) (hIT r hr)
    exact ContDiff.comp (g := k) (f := i) hk hi
  have hFs (r : ℝ) (hr : r ∈ I) : Continuous (F r) :=
    (hKc r hr).continuous.mul ((hE r (hI0 r hr)).continuous)
  let j : Amb n → ℝ × Amb n := fun y => (s,y)
  have hj : Continuous j := continuous_const.prodMk continuous_id
  have hj' : MapsTo j S (I ×ˢ S) := fun y hy => ⟨hsi,hy⟩
  have hFK : ContinuousOn (F' s) S := by
    change ContinuousOn (Function.uncurry F' ∘ j) S
    exact ContinuousOn.comp (g := Function.uncurry F') (f := j) hC hj.continuousOn hj' 
  have hFM : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable (F r) (round n) :=
    (show ∀ᶠ r in 𝓝 s, r ∈ I from hIs).mono fun r hr => (hFs r hr).aestronglyMeasurable
  have hDM : ∀ᵐ y ∂round n, ∀ r ∈ I, HasDerivAt (fun a => F a y) (F' r y) r := by
    filter_upwards [hS] with y hy
    intro r hr
    have hk := (hKj.2.2 (T-r) (hIT r hr) x y hx hy).comp r
      ((hasDerivAt_const r T).sub (hasDerivAt_id r))
    have hd := hk.mul (hD r (hI0 r hr) y hy)
    simp only [F',F,Function.comp_def,zero_sub,mul_neg,mul_one] at hd ⊢
    exact hd
  have hBd : ∀ᵐ y ∂round n, ∀ r ∈ I, ‖F' r y‖ ≤ B :=
    hS.mono fun y hy r hr => hB (r,y) ⟨hr,hy⟩
  have hDiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le hIs hFM
    (round_integrable_of_continuous (hFs s hsi)) (round_integrable_of_continuousOn hFK).aestronglyMeasurable
    hBd (integrable_const B) hDM
  have hFun : (fun r => heatApply K (T-r) (E r) x) =ᶠ[𝓝 s] (fun r => ∫ y, F r y ∂round n) := by
    filter_upwards [hIs] with r hr
    exact ite_eq_right ((hIT r hr).ne')
  have hKd := hKc s hsi
  have hEd := hE s hs
  have hZj : MapsTo j S (Ioi (0:ℝ) ×ˢ S) := fun _ hy => ⟨hs,hy⟩
  have hZs : ContinuousOn (Z s) S := by
    change ContinuousOn (Function.uncurry Z ∘ j) S
    exact ContinuousOn.comp (g := Function.uncurry Z) (f := j) hZC hj.continuousOn hZj
  have hI₁ : Integrable (fun y => -lapS (K (T-s) x) y * E s y) (round n) :=
    round_integrable_of_continuous ((contDiff_lapS hKd).continuous.neg.mul hEd.continuous)
  have hI₂ : Integrable (fun y => K (T-s) x y * Z s y) (round n) :=
    round_integrable_of_continuousOn (hKd.continuous.continuousOn.mul hZs)
  have hI₃ : Integrable (fun y => -(K (T-s) x y * lapS (E s) y)) (round n) :=
    round_integrable_of_continuous (hKd.continuous.mul (contDiff_lapS hEd).continuous).neg
  apply (hDiff.2.congr_of_eventuallyEq hFun).congr_deriv
  change (∫ y, -lapS (K (T-s) x) y * E s y + K (T-s) x y * Z s y ∂round n) =
    heatApply K (T-s) (D s) x
  rw [integral_add hI₁ hI₂]
  have hPart : (∫ y, -lapS (K (T-s) x) y * E s y ∂round n) =
      ∫ y, -(K (T-s) x y * lapS (E s) y) ∂round n := by
    simp only [neg_mul,integral_neg,round_lap_pair_symm hn hKd hEd]
  rw [hPart, ← integral_add hI₃ hI₂,heatApply,ite_eq_right ((sub_pos.mpr hsT).ne')]
  apply integral_congr_ae
  filter_upwards [hS] with y hy
  calc
    _ = K (T-s) x y * (-lapS (E s) y + Z s y) := by ring
    _ = _ := by rw [hEq s hs y hy]

private theorem roundRoughHeat_hsSq_derivative (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ a b, ⟪a,V y b⟫_ℝ = ⟪b,V y a⟫_ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) {s : ℝ} (hs : 0 < s) :
    let U := fun r => roundRoughHeat hn (Real.toNNReal r) V
    HasDerivAt (fun r => hsSq (U r x))
      (2 * ⟪tensorCoordinates (U s x),tensorCoordinates (roughLapTensor (U s) x)⟫_ℝ) s := by
  let U := fun r => roundRoughHeat hn (Real.toNNReal r) V
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let C := fun (p : Fin (n+2) × Fin (n+2)) (T : End n) => ⟪e p.2,T (e p.1)⟫_ℝ
  have hC (p) :
      HasDerivAt (fun r => C p (U r x)^2) (2*C p (U s x)*C p (roughLapTensor (U s) x)) s := by
    have hb : HasDerivAt (fun r => C p (U r x)) (C p (roughLapTensor (U s) x)) s :=
      roundRoughHeat_derivative hn hV hTan hSym hx (e p.2) (e p.1) hs
    simpa only [Nat.cast_ofNat,show 2-1=1 by decide,pow_one] using hb.fun_pow 2
  have hD := HasDerivAt.fun_sum (u := Finset.univ) (fun p _ => hC p)
  have he (T : End n) : hsSq T = ∑ p, C p T^2 := EuclideanSpace.real_norm_sq_eq _
  change HasDerivAt (fun r => hsSq (U r x)) _ s
  simp_rw [he]
  apply hD.congr_deriv
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum,PiLp.inner_apply]
  simp only [RCLike.inner_apply,RCLike.conj_to_real]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- The moving heat balance for the rough tensor flow, at every positive
interior time on the physical sphere. -/
theorem roundRoughHeat_interpolation_derivative (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ∀ a b, ⟪a,V y b⟫_ℝ = ⟪b,V y a⟫_ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) {T s : ℝ} (hs : 0 < s) (hsT : s < T) :
    let U := fun r => roundRoughHeat hn (Real.toNNReal r) V
    HasDerivAt (fun r => heatApply (Heat.kernel n) (T-r) (fun y => hsSq (U r y)) x)
      (-2 * heatApply (Heat.kernel n) (T-s) (tensorGradientSq (U s)) x) s := by
  let U := fun r => roundRoughHeat hn (Real.toNNReal r) V
  let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  let E := fun r y => hsSq (U r y)
  let Z := fun r y => 2 * ⟪J (U r y),J (roughLapTensor (U r) y)⟫_ℝ
  let D := fun r y => -2 * tensorGradientSq (U r) y
  have hE (r : ℝ) (_ : 0 < r) : ContDiff ℝ ∞ (E r) :=
    (J.contDiff.comp (roundRoughHeat_contDiff hn _ hV)).norm_sq ℝ
  have hEC : ContinuousOn (Function.uncurry E) (Ioi (0:ℝ) ×ˢ {y | ‖y‖ = Real.sqrt (n : ℝ)}) :=
    ((J.continuous.comp (roundRoughHeat_joint_continuous hn hV)).norm.pow 2).continuousOn
  have hZC : ContinuousOn (Function.uncurry Z) (Ioi (0:ℝ) ×ˢ {y | ‖y‖ = Real.sqrt (n : ℝ)}) := by
    have hJ1 : ContinuousOn (fun p : ℝ × Amb n => J (U p.1 p.2))
        (Ioi (0:ℝ) ×ˢ {y | ‖y‖ = Real.sqrt (n : ℝ)}) :=
      (J.continuous.comp (roundRoughHeat_joint_continuous hn hV)).continuousOn
    have hJ2 : ContinuousOn (fun p : ℝ × Amb n => J (roughLapTensor (U p.1) p.2))
        (Ioi (0:ℝ) ×ˢ {y | ‖y‖ = Real.sqrt (n : ℝ)}) := (J.continuous.comp_continuousOn
      (roughLapTensor_roundRoughHeat_joint_continuous hn hV hTan hSym)).mono
      (Set.prod_mono_left (subset_univ (Ioi (0:ℝ))))
    exact (hJ1.inner hJ2).const_mul 2
  have hD (r : ℝ) (hr : 0 < r) (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) :
      HasDerivAt (fun a => E a y) (Z r y) r :=
    roundRoughHeat_hsSq_derivative hn hV hTan hSym hy hr
  have hGeom (r : ℝ) (_ : 0 < r) (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) :
      -lapS (E r) y + Z r y = D r y := by
    change -lapS (fun z => hsSq (U r z)) y + Z r y = _
    rw [lapS_hsSq hn (roundRoughHeat_contDiff hn _ hV) (roundRoughHeat_tangent hn _ hV hTan hSym) hy]
    change -(2 * ⟪J (U r y),J (roughLapTensor (U r) y)⟫_ℝ + 2*tensorGradientSq (U r) y) + Z r y = _
    dsimp only [Z,D]
    ring
  have h := round_moving_heat_derivative hn hE hEC hZC hD hGeom hx hs hsT
  apply h.congr_deriv
  change heatApply (Heat.kernel n) (T-s) (D s) x =
    -2 * heatApply (Heat.kernel n) (T-s) (tensorGradientSq (U s)) x
  simp only [heatApply,ite_eq_right (sub_pos.mpr hsT).ne', D,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by ring

end YauGap.Geometry
