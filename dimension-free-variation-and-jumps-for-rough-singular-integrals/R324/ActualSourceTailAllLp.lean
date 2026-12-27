module

public import R324.ActualRadiiGaugeGeometry
public import R324.ActualLongPathGauge
public import R324.ActualPredictablePowerMax
public import R324.ActualAdaptiveGreedy

/-! ## R324.ActualPlanarPhysicalAllLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N:ℕ}
def planarDyadicMomentC (kind:Fin 3)(p q:ℝ):ℝ≥0∞:=
  4^(p/2)*2^(p/2)*(longLlogLNormMomentC kind p q+shortMomentC p)
lemma planarDyadicMomentC_finite (kind:Fin 3){p q:ℝ}(hp:1<p)(hq:2<q):planarDyadicMomentC kind p q≠⊤:=by
  unfold planarDyadicMomentC
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)))
    (ENNReal.add_ne_top.mpr ⟨longLlogLNormMomentC_finite kind hp hq,shortMomentC_finite hp⟩)
theorem actual_planar_unit_dyadic_outer_Lp {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (kind:Fin 3)(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    {f:Plane→ℂ}(hf:BoundedData volume f){p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>euclideanPlaneAnnulus K f (r i) ((2:ℝ)^(dyadicFloor (r (Fin.last N))+1)) x))^p)≤
      planarDyadicMomentC kind p q*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK (by norm_num) (hMod.trans_lt ENNReal.one_lt_top)
  let k:=fun i=>dyadicFloor (r i)
  have hk:Monotone k:=fun i j hij=>dyadicFloor_mono (hr0 i) (hr hij)
  let a:=k 0
  let b:=k (Fin.last N)+1
  let S:=Finset.Ico a b
  have hS:∀i,k i∈S:=fun i=>Finset.mem_Ico.mpr ⟨hk (Fin.zero_le _),lt_of_le_of_lt (hk (Fin.le_last _)) (by unfold b;omega)⟩
  let B:ℝ:=(2:ℝ)^b
  have hB:∀i,r i≤B:=by
    intro i
    have hb:dyadicFloor (r i)+1≤b:=show k i+1≤k (Fin.last N)+1 from add_le_add_left (hk (Fin.le_last i)) 1
    exact (dyadicFloor_bounds (hr0 i)).2.le.trans (zpow_le_zpow_right₀ (by norm_num) hb)
  let L:=fun x i=>annularTail K S (k i) f x
  let F:=fun x i=>radialShortError K f (r i) x
  have hML:∀i,Measurable (fun x=>L x i):=fun i=>annularTail_measurable_actual hmK hK S (k i) hf.1
  have hMF:∀i,Measurable (fun x=>F x i):=fun i=>
    euclideanPlaneAnnulus_measurable hmK hK hf.1 hf.2.2.choose_spec.2 (by positivity)
  have he:∀x i,euclideanPlaneAnnulus K f (r i) B x=L x i-F x i:=by
    intro x i
    unfold L F radialShortError S
    change euclideanPlaneAnnulus K f (r i) B x=annularTail K (Finset.Ico a b) (k i) f x-
      euclideanPlaneAnnulus K f ((2:ℝ)^(k i)) (r i) x
    rw [actual_annularTail_Ico_eq hmK hK hf.1 hf.2.2.choose_spec.2 x (Finset.mem_Ico.mp (hS i)).1 (Finset.mem_Ico.mp (hS i)).2.le]
    unfold B
    rw [←actual_radial_annulus_add hmK hK hf.1 hf.2.2.choose_spec.2 x (show 0<(2:ℝ)^(k i) by positivity) (dyadicFloor_bounds (hr0 i)).1 (hB i)]
    ring
  change (∫⁻x,(pathNorm kind q lam (fun i=>euclideanPlaneAnnulus K f (r i) B x))^p)≤_
  simp_rw [he]
  refine (lintegral_mono (fun x=>pathNorm_split_power kind q lam p (L x) (F x) hq (by linarith))).trans ?_
  have hmL:Measurable (fun x=>(pathNorm kind q (lam/2) (L x))^p):=(pathNorm_measurable _ _ _ _ hML).pow_const _
  have hmF:Measurable (fun x=>(pathNorm kind q (lam/2) (F x))^p):=(pathNorm_measurable _ _ _ _ hMF).pow_const _
  rw [lintegral_const_mul _ (hmL.fun_add hmF),lintegral_add_left hmL]
  exact (mul_le_mul_right (add_le_add
    (actual_longLlogL_monotone_bounded_Lp hmK hZero hMod kind S k hk hf hp hq (by positivity:0<lam/2))
    (actual_shortGauge_Lp hmK hZero hMod kind r hr hr0 hf hp hq (by positivity:0<lam/2))) _).trans_eq (by unfold planarDyadicMomentC;ring)
lemma pathNorm_dropLast_sub (kind:Fin 3)(q lam:ℝ)(a:Time (N+1)→ℂ)(hq:2<q)(hlam:0<lam):
    pathNorm kind q lam (fun i:Time N=>a i.castSucc-a (Fin.last (N+1)))≤2*pathNorm kind q lam a:=by
  have he:Monotone (fun i:Time N=>i.castSucc):=fun _ _ hij=>Fin.castSucc_le_castSucc_iff.mpr hij
  fin_cases kind
  · change pathNorm 0 q lam (fun i:Time N=>a i.castSucc-a (Fin.last (N+1)))≤2*pathNorm 0 q lam a
    simp_rw [pathNorm_max]
    apply finiteMaxPower_le
    intro i
    rw [Real.rpow_one]
    refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact (add_le_add (by simpa [Real.rpow_one] using finiteMaxPower_ge a 1 i.castSucc)
      (by simpa [Real.rpow_one] using finiteMaxPower_ge a 1 (Fin.last (N+1)))).trans_eq (by ring)
  · change pathNorm 1 q lam (fun i:Time N=>a i.castSucc-a (Fin.last (N+1)))≤2*pathNorm 1 q lam a
    unfold pathNorm longGaugeSq
    simp only [if_neg (by decide:(1:Fin 3)≠0),if_pos rfl]
    rw [finiteVariationPower_congr_differences _ (fun i:Time N=>a i.castSucc) q (fun i j _=>by
      rw [show a j.castSucc-a (Fin.last (N+1))-(a i.castSucc-a (Fin.last (N+1)))=a j.castSucc-a i.castSucc by ring])]
    exact (ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow
      (finiteVariationPower_monotone_reindex a (fun i:Time N=>i.castSucc) he (by linarith:0<q))
      (by positivity)) (by norm_num:0≤(1/2:ℝ))).trans (le_mul_of_one_le_left' (by norm_num))
  · change pathNorm 2 q lam (fun i:Time N=>a i.castSucc-a (Fin.last (N+1)))≤2*pathNorm 2 q lam a
    simp_rw [pathNorm_jump]
    rw [finiteJumpCount_congr_differences _ (fun i:Time N=>a i.castSucc) lam (fun i j _=>by
      rw [show a j.castSucc-a (Fin.last (N+1))-(a i.castSucc-a (Fin.last (N+1)))=a j.castSucc-a i.castSucc by ring])]
    have hJ: (finiteJumpCount (fun i:Time N=>a i.castSucc) lam:ℝ≥0∞)≤(finiteJumpCount a lam:ℝ≥0∞):=by
      exact_mod_cast (finiteJumpCount_monotone_subsequence a (fun i:Time N=>i.castSucc) he hlam)
    exact (ENNReal.rpow_le_rpow (mul_le_mul_right hJ _) (by norm_num:0≤(1/2:ℝ))).trans (le_mul_of_one_le_left' (by norm_num))
def planarAllRadiiMomentC (kind:Fin 3)(p q:ℝ):ℝ≥0∞:=2^p*planarDyadicMomentC kind p q
lemma planarAllRadiiMomentC_finite (kind:Fin 3){p q:ℝ}(hp:1<p)(hq:2<q):planarAllRadiiMomentC kind p q≠⊤:=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)) (planarDyadicMomentC_finite kind hp hq)
/-- Actual every positive real sample radius, a common arbitrary outer
radius R, bounded integrable planar data, unit mean-zero LlogL kernel. -/
theorem actual_planar_unit_all_radii_Lp {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (kind:Fin 3)(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    {f:Plane→ℂ}(hf:BoundedData volume f){p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>euclideanPlaneAnnulus K f (r i) R x))^p)≤
      planarAllRadiiMomentC kind p q*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK (by norm_num) (hMod.trans_lt ENNReal.one_lt_top)
  let t:Time (N+1)→ℝ:=Fin.snoc r R
  have ht:Monotone t:=by
    intro i j hij
    revert hij
    refine Fin.lastCases ?_ (fun j=>?_) j
    · intro _
      refine Fin.lastCases ?_ (fun i=>?_) i
      · exact le_rfl
      · unfold t;rw [Fin.snoc_castSucc,Fin.snoc_last];exact hR i
    · intro hij
      revert hij
      refine Fin.lastCases ?_ (fun i=>?_) i
      · intro h;exact ((not_le_of_gt (Fin.castSucc_lt_last j)) h).elim
      · intro h;unfold t;rw [Fin.snoc_castSucc,Fin.snoc_castSucc];exact hr (Fin.castSucc_le_castSucc_iff.mp h)
  have ht0:∀i,0<t i:=by
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · unfold t;rw [Fin.snoc_last];exact (hr0 0).trans_le (hR 0)
    · unfold t;rw [Fin.snoc_castSucc];exact hr0 j
  let B:ℝ:=(2:ℝ)^(dyadicFloor (t (Fin.last (N+1)))+1)
  let a:=fun x i=>euclideanPlaneAnnulus K f (t i) B x
  have hB:R≤B:=by unfold B t;rw [Fin.snoc_last];exact (dyadicFloor_bounds ((hr0 0).trans_le (hR 0))).2.le
  have he:∀x i,euclideanPlaneAnnulus K f (r i) R x=a x i.castSucc-a x (Fin.last (N+1)):=by
    intro x i
    unfold a t
    rw [Fin.snoc_castSucc,Fin.snoc_last,←actual_radial_annulus_add hmK hK hf.1 hf.2.2.choose_spec.2 x (hr0 i) (hR i) hB]
    ring
  have hm:∀i,Measurable (fun x=>a x i):=fun i=>euclideanPlaneAnnulus_measurable hmK hK hf.1 hf.2.2.choose_spec.2 (ht0 i)
  have hmG:Measurable (fun x=>(pathNorm kind q lam (a x))^p):=(pathNorm_measurable _ _ _ _ $ hm).pow_const _
  simp_rw [he]
  refine (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (pathNorm_dropLast_sub kind q lam (a x) hq hlam) (by linarith:0≤p))).trans ?_
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p)]
  rw [lintegral_const_mul _ hmG]
  exact (mul_le_mul_right (actual_planar_unit_dyadic_outer_Lp hmK hZero hMod kind t ht ht0 hf hp hq hlam) _).trans_eq
    (by unfold planarAllRadiiMomentC;ring)
end
end R324

end

/-! ## R324.ActualPlanarRawAllLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N:ℕ}
lemma inputCutoff_pointwise_tendsto (f:Plane→ℂ)(x:Plane):
    Tendsto (fun n=>inputCutoff f n x) atTop (𝓝 (f x)):=by
  obtain ⟨k,hk⟩:=exists_nat_ge ‖x‖
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  have hx:x∈Metric.closedBall (0:Plane) ((n:ℝ)+1):=by
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith [show (k:ℝ)≤n by exact_mod_cast hn]
  simp [inputCutoff,hx]
lemma inputCutoff_power_le (f:Plane→ℂ)(n:ℕ){p:ℝ}(hp:0<p)(x:Plane):
    ‖inputCutoff f n x‖^p≤‖f x‖^p:=by
  unfold inputCutoff
  by_cases hx:x∈Metric.closedBall (0:Plane) ((n:ℝ)+1)
  · simp [hx]
  · simp [hx,Real.zero_rpow hp.ne',Real.rpow_nonneg]
lemma actual_inputCutoff_physical_ae_limit {K:Circle→ℂ}{f:Plane→ℂ}
    (hmK:Measurable K)(hK:Integrable K circleProb)(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    {u v:ℝ}(hu:0<u):
    ∀ᵐx:Plane∂volume,Tendsto (fun n=>euclideanPlaneAnnulus K (inputCutoff f n) u v x) atTop
      (𝓝 (euclideanPlaneAnnulus K f u v x)):=by
  let ν:=physicalAnnulusMeasure u v
  haveI:SigmaFinite ν:=by unfold ν physicalAnnulusMeasure;infer_instance
  have hg:∀n,Measurable (inputCutoff f n):=fun n=>inputCutoff_measurable hmf n
  have hBound:∀n x,‖inputCutoff f n x‖≤M:=fun n x=>inputCutoff_bound hM n x
  have h:=actual_shiftConvolution_ae_limit ν (annulusWeight_measurable hmK) (physicalAnnulusWeight_integrable hK hu)
    physicalAnnulusShift_measurable (inputCutoff f) f hg hmf hBound (Eventually.of_forall (inputCutoff_pointwise_tendsto f))
  filter_upwards [h] with x hx
  simp_rw [actual_physicalAnnulus_eq_shift hmK hK (hg _) (hBound _) hu x,actual_physicalAnnulus_eq_shift hmK hK hmf hM hu x]
  exact hx
theorem actual_planar_unit_bounded_all_radii_Lp {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (kind:Fin 3)(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M){p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>euclideanPlaneAnnulus K f (r i) R x))^p)≤
      planarAllRadiiMomentC kind p q*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK (by norm_num) (hMod.trans_lt ENNReal.one_lt_top)
  let g:=inputCutoff f
  have hB:∀n,BoundedData volume (g n):=fun n=>⟨inputCutoff_measurable hmf n,inputCutoff_integrable hmf hM n,
    M,le_trans (norm_nonneg _) (hM 0),inputCutoff_bound hM n⟩
  refine actual_gauge_path_ae_limit volume kind (fun n x i=>euclideanPlaneAnnulus K (g n) (r i) R x)
    (fun x i=>euclideanPlaneAnnulus K f (r i) R x)
    (fun n i=>euclideanPlaneAnnulus_measurable hmK hK (inputCutoff_measurable hmf n) (inputCutoff_bound hM n) (hr0 i))
    (ae_all_iff.mpr fun i=>actual_inputCutoff_physical_ae_limit hmK hK hmf hM (hr0 i))
    (by linarith) hq hlam _ (fun n=>?_)
  exact (actual_planar_unit_all_radii_Lp hmK hZero hMod kind r hr hr0 R hR (hB n) hp hq hlam).trans
    (mul_le_mul_right (lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (inputCutoff_power_le f n (by linarith) x)) _)
theorem actual_planar_unit_raw_all_Lp {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (kind:Fin 3)(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    {g:Vec 2→ℂ}(hmg:Measurable g){M:ℝ}(hM:∀x,‖g x‖≤M){p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>planeAnnulus K g (r i) R x))^p)≤
      planarAllRadiiMomentC kind p q*(∫⁻x,ENNReal.ofReal (‖g x‖^p)):=by
  let e:Plane≃Vec 2:=WithLp.equiv 2 (Fin 2→ℝ)
  have hMP:MeasurePreserving e (volume:Measure Plane) (volume:Measure (Vec 2)):=PiLp.volume_preserving_ofLp (Fin 2)
  let f:Plane→ℂ:=fun x=>g (e x)
  have hmf:Measurable f:=hmg.comp hMP.measurable
  have hfB:∀x,‖f x‖≤M:=fun x=>hM _
  have hK:=orlicz_g_integrable hmK (by norm_num:0<(1:ℝ)) (hMod.trans_lt ENNReal.one_lt_top)
  have he:∀i x,euclideanPlaneAnnulus K f (r i) R x=planeAnnulus K g (r i) R (e x):=by
    intro i x
    rw [actual_euclideanPlaneAnnulus_eq hmK hK hmf hfB (hr0 i) (hR i)]
    congr 1
  have h:=actual_planar_unit_bounded_all_radii_Lp hmK hZero hMod kind r hr hr0 R hR hmf hfB hp hq hlam
  simp_rw [he] at h
  let F:Vec 2→ℝ≥0∞:=fun x=>(pathNorm kind q lam (fun i=>planeAnnulus K g (r i) R x))^p
  let G:Vec 2→ℝ≥0∞:=fun x=>ENNReal.ofReal (‖g x‖^p)
  have hF:Measurable F:=(pathNorm_measurable _ _ _ _ (fun i=>planeAnnulus_measurable hmK hmg (r i) R)).pow_const p
  have hG:Measurable G:=hmg.norm.pow_const p |>.ennreal_ofReal
  change (∫⁻x:Plane,F (e x))≤planarAllRadiiMomentC kind p q*(∫⁻x:Plane,G (e x)) at h
  rw [←lintegral_map hF hMP.measurable,←lintegral_map hG hMP.measurable,hMP.map_eq] at h
  exact h

theorem actual_planar_raw_all_Lp {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0){A:ℝ}(hA:0<A)(hMod:orliczModular circleProb K A≤1)
    (kind:Fin 3)(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    {g:Vec 2→ℂ}(hmg:Measurable g){M:ℝ}(hM:∀x,‖g x‖≤M){p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>planeAnnulus K g (r i) R x))^p)≤
      planarAllRadiiMomentC kind p q*(ENNReal.ofReal A)^p*(∫⁻x,ENNReal.ofReal (‖g x‖^p)):=by
  let Q:Circle→ℂ:=fun z=>A⁻¹•K z
  have hmQ:Measurable Q:=by exact hmK.const_smul A⁻¹
  have hQ0:∫z,Q z ∂circleProb=0:=by unfold Q;rw [integral_smul,hZero,smul_zero]
  have hQM:orliczModular circleProb Q 1≤1:=by
    unfold orliczModular at *
    simpa only [Q,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hA),div_one,div_eq_mul_inv,inv_one,mul_one,mul_comm] using hMod
  have h:=actual_planar_unit_raw_all_Lp hmQ hQ0 hQM kind r hr hr0 R hR hmg hM hp hq (lam:=lam/A) (by positivity)
  have hKQ:K=fun z=>A•Q z:=by funext z;unfold Q;rw [smul_smul,mul_inv_cancel₀ hA.ne',one_smul]
  have he:∀x,pathNorm kind q lam (fun i=>planeAnnulus K g (r i) R x)=
      ENNReal.ofReal A*pathNorm kind q (lam/A) (fun i=>planeAnnulus Q g (r i) R x):=by
    intro x
    conv_lhs=>rw [show lam=A*(lam/A) by field_simp,hKQ]
    simp_rw [planeAnnulus_kernel_smul]
    exact pathNorm_scale kind q (lam/A) _ hA hq
  simp_rw [he,ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p)]
  rw [lintegral_const_mul _ ((pathNorm_measurable _ _ _ _ (fun i=>planeAnnulus_measurable hmQ hmg (r i) R)).pow_const p)]
  exact (mul_le_mul_right h _).trans_eq (by ring)
end
end R324

end

/-! ## R324.ActualPlanarTransferAllLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N:ℕ}
def planarAllC (kind:Fin 3)(p q:ℝ):ℝ:=(planarAllRadiiMomentC kind p q+1).toReal^(1/p)
lemma planarAllC_pos (kind:Fin 3){p q:ℝ}(hp:1<p)(hq:2<q):0<planarAllC kind p q:=by
  unfold planarAllC
  exact Real.rpow_pos_of_pos (ENNReal.toReal_pos (ne_of_gt ((by norm_num:0<(1:ℝ≥0∞)).trans_le le_add_self))
    (ENNReal.add_ne_top.mpr ⟨planarAllRadiiMomentC_finite kind hp hq,ENNReal.one_ne_top⟩)) _
lemma planarAllC_power (kind:Fin 3){p q:ℝ}(hp:1<p)(hq:2<q):
    ENNReal.ofReal ((planarAllC kind p q)^p)=planarAllRadiiMomentC kind p q+1:=by
  unfold planarAllC
  rw [←Real.rpow_mul ENNReal.toReal_nonneg,show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],
    Real.rpow_one,ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨planarAllRadiiMomentC_finite kind hp hq,ENNReal.one_ne_top⟩)]
theorem actual_PlanarFiniteVariationAt_all {p q:ℝ}(hp:1<p)(hq:2<q):
    PlanarFiniteVariationAt p q (planarAllC 1 p q):=by
  intro N r R hr hR K g hmK hmg hZero hB A hA hMod
  obtain ⟨M,hM⟩:=hB
  have h:=actual_planar_raw_all_Lp hmK hZero hA hMod 1 r hr (fun i=>(hR i).1) R (fun i=>(hR i).2.le)
    hmg hM hp hq (lam:=1) (by norm_num)
  simp_rw [pathNorm_pow_var] at h
  refine h.trans ?_
  rw [Real.mul_rpow (planarAllC_pos _ hp hq).le hA.le,ENNReal.ofReal_mul (Real.rpow_nonneg (planarAllC_pos _ hp hq).le _),
    planarAllC_power _ hp hq,←ENNReal.ofReal_rpow_of_nonneg hA.le (by linarith)]
  exact mul_le_mul_left (mul_le_mul_left le_self_add _) _
theorem actual_PlanarFiniteJumpAt_all {p q:ℝ}(hp:1<p)(hq:2<q):
    PlanarFiniteJumpAt (p/2) (planarAllC 2 p q):=by
  intro N r R hr hR K g hmK hmg hZero hB A u hA hu hMod
  obtain ⟨M,hM⟩:=hB
  have h:=actual_planar_raw_all_Lp hmK hZero hA hMod 2 r hr (fun i=>(hR i).1) R (fun i=>(hR i).2.le)
    hmg hM hp hq hu
  simp_rw [pathNorm_pow_jump,ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤p/2)] at h
  have hm:=jumpCount_ennreal_measurable (fun x i=>planeAnnulus K g (r i) R x) (fun i=>planeAnnulus_measurable hmK hmg (r i) R) u
  rw [lintegral_const_mul _ (hm.pow_const (p/2)),ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity:0≤p/2),
    ←Real.rpow_natCast,←Real.rpow_mul hu.le,show (2:ℕ)*(p/2)=p by push_cast;ring] at h
  rw [show 2*(p/2)=p by ring]
  apply (ENNReal.mul_le_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hu p))) ENNReal.ofReal_ne_top).1
  refine h.trans ?_
  rw [←mul_assoc,←ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _),←Real.mul_rpow hu.le (div_nonneg (mul_nonneg (planarAllC_pos _ hp hq).le hA.le) hu.le)]
  have he:u*(planarAllC 2 p q*A/u)=planarAllC 2 p q*A:=by field_simp [hu.ne'] <;> ring
  rw [he,Real.mul_rpow (planarAllC_pos _ hp hq).le hA.le,
    ENNReal.ofReal_mul (Real.rpow_nonneg (planarAllC_pos _ hp hq).le _),planarAllC_power _ hp hq,
    ←ENNReal.ofReal_rpow_of_nonneg hA.le (by linarith)]
  exact mul_le_mul_left (mul_le_mul_left le_self_add _) _
def planarAllPairsMomentC (p:ℝ):ℝ≥0∞:=2^p*planarAllRadiiMomentC 0 p 3
lemma planarAllPairsMomentC_finite {p:ℝ}(hp:1<p):planarAllPairsMomentC p≠⊤:=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)) (planarAllRadiiMomentC_finite _ hp (by norm_num))
lemma actual_planar_raw_allPairs_Lp {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0){A:ℝ}(hA:0<A)(hMod:orliczModular circleProb K A≤1)
    (r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    {g:Vec 2→ℂ}(hmg:Measurable g){M:ℝ}(hM:∀x,‖g x‖≤M){p:ℝ}(hp:1<p):
    (∫⁻x,(finiteRawAnnulusMaxSq K g r x)^(p/2))≤
      planarAllPairsMomentC p*(ENNReal.ofReal A)^p*(∫⁻x,ENNReal.ofReal (‖g x‖^p)):=by
  let e:Plane≃Vec 2:=WithLp.equiv 2 (Fin 2→ℝ)
  have hMP:MeasurePreserving e (volume:Measure Plane) (volume:Measure (Vec 2)):=PiLp.volume_preserving_ofLp (Fin 2)
  let f:Plane→ℂ:=fun x=>g (e x)
  have hmf:Measurable f:=hmg.comp hMP.measurable
  have hfB:∀x,‖f x‖≤M:=fun x=>hM _
  have hK:=orlicz_g_integrable hmK hA (hMod.trans_lt ENNReal.one_lt_top)
  let R:=r (Fin.last N)
  let z:=fun x i=>planeAnnulus K g (r i) R x
  have hR:∀i,r i≤R:=fun i=>hr (Fin.le_last _)
  have hPt:∀x,finiteRawAnnulusMaxSq K g r x≤4*finiteMaxSq (z x):=by
    intro x
    unfold finiteRawAnnulusMaxSq
    apply Finset.sup_le
    intro i hi
    by_cases hh:i.1 ≤ i.2
    · have hEq:planeAnnulus K g (r i.1) (r i.2) x=z x i.1-z x i.2:=by
        let y:=e.symm x
        have he:∀j k,euclideanPlaneAnnulus K f (r j) (r k) y=planeAnnulus K g (r j) (r k) x:=by
          intro j k
          rw [actual_euclideanPlaneAnnulus_eq_all hmK hK hmf hfB (hr0 j) y]
          simp [f,e,y]
        unfold z R
        rw [←he,←he,←he,←actual_radial_annulus_add hmK hK hmf hfB y (hr0 i.1) (hr hh) (hR i.2)]
        ring
      rw [hEq]
      have hB:‖z x i.1-z x i.2‖^2≤2*(‖z x i.1‖^2+‖z x i.2‖^2):=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by nlinarith [sq_nonneg (‖z x i.1‖-‖z x i.2‖)])
      refine (ENNReal.ofReal_le_ofReal hB).trans ?_
      rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      exact (mul_le_mul_right (add_le_add (finiteMaxSq_ge _ _) (finiteMaxSq_ge _ _)) _).trans_eq (by ring)
    · have he:Set.Ioc (r i.1) (r i.2)=∅:=Set.Ioc_eq_empty (not_lt_of_ge (hr (le_of_not_ge hh)))
      simp [planeAnnulus,radialResponse,he]
  have h:=actual_planar_raw_all_Lp hmK hZero hA hMod 0 r hr hr0 R hR hmg hM hp (q:=3) (lam:=1) (by norm_num) (by norm_num)
  unfold pathNorm longGaugeSq at h
  simp only [if_pos rfl,←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring] at h
  refine (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hPt x) (by positivity:0≤p/2))).trans ?_
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤p/2)]
  rw [lintegral_const_mul _ ((finiteMaxSq_measurable _ (fun i=>planeAnnulus_measurable hmK hmg (r i) R)).pow_const (p/2))]
  refine (mul_le_mul_right h _).trans_eq ?_
  unfold planarAllPairsMomentC
  rw [show (4:ℝ≥0∞)=(2:ℝ≥0∞)^2 by norm_num,←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (2:ℕ)*(p/2)=p by push_cast;ring]
  ring
end
end R324

end

/-! ## R324.ActualAngularFiniteAllLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {n N:ℕ}
theorem actual_Lp_finite_variation {p q:ℝ}(hp:1<p)(hq:2<q)(r:Time N→ℝ)(R:ℝ)(hr:Monotone r)(hR:∀i,0<r i∧r i<R)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)(hZero:(∫z,Ω z ∂sphereLaw n)=0)
    {A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal (L^p)):
    (∫⁻x,(finiteVariationPower (fun i=>angularTruncation Ω f (r i) R x) q)^(p/q))≤
      ENNReal.ofReal ((4*planarAllC 1 p q*A*L)^p):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  have hF:=hInput.trans_lt ENNReal.ofReal_lt_top
  have hAE:∀ᵐx:Vec (n+2)∂volume,∀i:Time N,Tendsto
      (fun m=>angularTruncation Ω (angularClip f m) (r i) R x) atTop
      (𝓝 (angularTruncation Ω f (r i) R x)):=by
    rw [Filter.eventually_all]
    exact fun i=>angularClip_annulus_ae_limit_Lp hmΩ hΩ hmf hp hF (hR i).1
  have h:=actual_gauge_path_ae_limit volume 1
    (fun m x i=>angularTruncation Ω (angularClip f m) (r i) R x)
    (fun x i=>angularTruncation Ω f (r i) R x)
    (fun m i=>angularTruncation_any_measurable hmΩ (angularClip_measurable hmf m) (r i) R)
    hAE (by linarith:0<p) hq (lam:=1) (by norm_num) (ENNReal.ofReal ((4*planarAllC 1 p q*A*L)^p)) (fun m=>by
      simp_rw [pathNorm_pow_var]
      exact actual_dim_free_finite_variation_transfer hp.le (by linarith:1≤q) (planarAllC_pos _ hp hq)
        (actual_PlanarFiniteVariationAt_all hp hq) r R hr hR hmΩ (angularClip_measurable hmf m)
        hZero (angularClip_bound f m) hA hL hMod ((angularClip_Lp_le f m (by linarith)).trans hInput))
  simpa only [pathNorm_pow_var] using h
theorem actual_Lp_finite_jump {p q:ℝ}(hp:1<p)(hq:2<q)(r:Time N→ℝ)(R:ℝ)(hr:Monotone r)(hR:∀i,0<r i∧r i<R)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)(hZero:(∫z,Ω z ∂sphereLaw n)=0)
    {A L lam:ℝ}(hA:0<A)(hL:0<L)(hlam:0<lam)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal (L^p)):
    (∫⁻x,(ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>angularTruncation Ω f (r i) R x) lam:ℝ≥0∞))^(p/2))≤
      jumpSumC p*ENNReal.ofReal ((4*planarAllC 2 p q*A*L)^p):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  have hF:=hInput.trans_lt ENNReal.ofReal_lt_top
  have hAE:∀ᵐx:Vec (n+2)∂volume,∀i:Time N,Tendsto
      (fun m=>angularTruncation Ω (angularClip f m) (r i) R x) atTop
      (𝓝 (angularTruncation Ω f (r i) R x)):=by
    rw [Filter.eventually_all]
    exact fun i=>angularClip_annulus_ae_limit_Lp hmΩ hΩ hmf hp hF (hR i).1
  have h:=actual_gauge_path_ae_limit volume 2
    (fun m x i=>angularTruncation Ω (angularClip f m) (r i) R x)
    (fun x i=>angularTruncation Ω f (r i) R x)
    (fun m i=>angularTruncation_any_measurable hmΩ (angularClip_measurable hmf m) (r i) R)
    hAE (by linarith:0<p) hq hlam (jumpSumC p*ENNReal.ofReal ((4*planarAllC 2 p q*A*L)^p)) (fun m=>by
      let W:=4*planarAllC 2 p q*A*L
      have hW:0<W:=by unfold W;have:=planarAllC_pos (2:Fin 3) hp hq;positivity
      have hJ:=actual_dim_free_finite_jump_transfer (r:=heatJumpR p) (s:=p/2) (by linarith) (heatJumpR_one_le p)
        (heatJumpR_lt_two hp) (heatJumpR_mul_half hp) (planarAllC_pos _ hp hq) (actual_PlanarFiniteJumpAt_all hp hq)
        r R hr hR hmΩ (angularClip_measurable hmf m) hZero (angularClip_bound f m) hA hL (lam:=lam/4) (by positivity)
        hMod (by rw [show 2*(p/2)=p by ring];exact (angularClip_Lp_le f m (by linarith)).trans hInput)
      rw [show 4*(lam/4)=lam by ring] at hJ
      change positiveMoment volume (p/2) _≤ENNReal.ofReal ((W/(lam/4))^(2*min 1 (p/2)))*geometricJumpFactor (heatJumpR p) (p/2) at hJ
      have hMo:=(positiveMoment_le_iff volume (show 0<p/2 by linarith) _ _).1 hJ
      simp_rw [pathNorm_pow_jump,ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤p/2)]
      have hm:=jumpCount_ennreal_measurable (fun x i=>angularTruncation Ω (angularClip f m) (r i) R x)
         (fun i=>angularTruncation_any_measurable hmΩ (angularClip_measurable hmf m) (r i) R) lam
      rw [lintegral_const_mul _ (hm.pow_const (p/2))]
      refine (mul_le_mul_right hMo _).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),show W/(lam/4)=4*W/lam by ring]
      rw [show ENNReal.ofReal (lam^2)^(p/2)*(ENNReal.ofReal ((4*W/lam)^(2*min 1 (p/2)))^(max 1 (p/2))*
        geometricJumpFactor (heatJumpR p) (p/2)^(max 1 (p/2)))=
        geometricJumpFactor (heatJumpR p) (p/2)^(max 1 (p/2))*(ENNReal.ofReal (lam^2)^(p/2)*ENNReal.ofReal ((4*W/lam)^(2*min 1 (p/2)))^(max 1 (p/2))) by ring]
      rw [normalized_jump_scale p (4*W) lam hp (by positivity) hlam,Real.mul_rpow (by norm_num) hW.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),←ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by linarith),ENNReal.ofReal_ofNat]
      unfold jumpSumC W
      ring)
  simpa only [pathNorm_pow_jump] using h
end
end R324

end

/-! ## R324.ActualAllPSourceBudgets -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {n:ℕ}
lemma power_bound_of_all_positive_budgets {p:ℝ}(hp:0<p){B E C:ℝ≥0∞}(hE:E≠⊤)(hC:C≠⊤)
    (h:∀L:ℝ,0<L→E≤ENNReal.ofReal (L^p)→B≤C*ENNReal.ofReal (L^p)):B≤C*E:=by
  let J:ℕ→ℝ:=fun m=>(E.toReal+1/((m:ℝ)+1))^(1/p)
  have hJ:∀m,0<J m:=fun m=>Real.rpow_pos_of_pos (by positivity) _
  have hEq:∀m,J m^p=E.toReal+1/((m:ℝ)+1):=by
    intro m
    unfold J
    rw [←Real.rpow_mul (by positivity),show 1/p*p=1 by field_simp [hp.ne'],Real.rpow_one]
  have hI:∀m,E≤ENNReal.ofReal (J m^p):=by
    intro m
    rw [hEq,←ENNReal.ofReal_toReal hE,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (show 0≤1/((m:ℝ)+1) by positivity))
  have hT:Tendsto (fun m=>C*ENNReal.ofReal (J m^p)) atTop (𝓝 (C*E)):=by
    simp_rw [hEq]
    have ht:Tendsto (fun m:ℕ=>E.toReal+1/((m:ℝ)+1)) atTop (𝓝 E.toReal):=by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add E.toReal
    have hh:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    rw [ENNReal.ofReal_toReal hE] at hh
    exact ENNReal.Tendsto.const_mul hh (Or.inr hC)
  exact ge_of_tendsto hT (Eventually.of_forall fun m=>h (J m) (hJ m) (hI m))
lemma power_bound_of_all_angular_scales {p:ℝ}(hp:0<p){Ω:Vec (n+2)→ℂ}(hΩ:(angularAdmissibleScale Ω).Nonempty)
    {B C:ℝ≥0∞}(hC:C≠⊤)(h:∀A∈angularAdmissibleScale Ω,B≤C*ENNReal.ofReal (A^p)):
    B≤C*ENNReal.ofReal ((angularLuxemburgNorm Ω)^p):=by
  let t:=angularLuxemburgNorm Ω
  have ht:0≤t:=angularLuxemburgNorm_nonneg hΩ
  have hAll:∀m:ℕ,B≤C*ENNReal.ofReal ((t+1/((m:ℝ)+1))^p):=by
    intro m
    obtain ⟨A,hA,hL⟩:=exists_lt_of_csInf_lt hΩ (show sInf (angularAdmissibleScale Ω)<t+1/((m:ℝ)+1) by
      change t<t+1/((m:ℝ)+1)
      exact lt_add_of_pos_right _ (by positivity))
    exact (h A hA).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hA.1.le hL.le hp.le)) _)
  have hT:Tendsto (fun m:ℕ=>t+1/((m:ℝ)+1)) atTop (𝓝 t):=by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add t
  exact ge_of_tendsto (ENNReal.Tendsto.const_mul
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp hT)) (Or.inr hC))
    (Eventually.of_forall hAll)
end
end R324

end

/-! ## R324.ActualContinuumAllLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {n:ℕ}
theorem actual_Lp_full_variation {p q:ℝ}(hp:1<p)(hq:2<q){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal (L^p)):
    (∫⁻x,(actualFullAngularVariationSq Ω f q x)^(p/2))≤ENNReal.ofReal ((4*planarAllC 1 p q*A*L)^p):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  let a:=fun (x:Vec (n+2)) r=>angularSignedTail Ω f r x
  let F:ℕ→Vec (n+2)→ℝ≥0∞:=fun m x=>gridVariationSq (a x) q m
  have hg:=actual_angularLocalGood_ae_Lp hmΩ hΩ hmf hp (hInput.trans_lt ENNReal.ofReal_lt_top)
  have he:∀ᵐx:Vec (n+2)∂volume,(actualFullAngularVariationSq Ω f q x)^(p/2)=⨆m,(F m x)^(p/2):=by
    filter_upwards [hg] with x hx
    change (allPositiveVariationSq (a x) q)^(p/2)=_
    rw [allPositiveVariationSq_eq_grid _ (actual_angularSignedTail_good_continuousOn hx) (by linarith:0<q),rpow_iSup_positive (by positivity:0<p/2)]
  rw [lintegral_congr_ae he]
  have hM:∀m,Measurable (F m):=fun m=>(finiteVariationPower_measurable _
    (fun i=>angularSignedTail_measurable hmΩ hmf (radialGrid m i)) _).pow_const _
  rw [lintegral_iSup (fun m=>(hM m).pow_const (p/2)) (fun m k hmk x=>ENNReal.rpow_le_rpow
    (gridVariationSq_mono (a x) (by linarith:0<q) hmk) (by positivity))]
  apply iSup_le
  intro m
  let R:=radialGrid m (Fin.last (radialGridN m))+1
  have hR:∀i:Time (radialGridN m),0<radialGrid m i∧radialGrid m i<R:=fun i=>⟨radialGrid_pos m i,
    lt_of_le_of_lt ((radialGrid_strictMono m).monotone (Fin.le_last i)) (lt_add_one _)⟩
  have hEq:∀ᵐx:Vec (n+2)∂volume,(F m x)^(p/2)=(finiteVariationPower (fun i=>angularTruncation Ω f (radialGrid m i) R x) q)^(p/q):=by
    filter_upwards [hg] with x hx
    unfold F gridVariationSq a
    rw [finiteVariationPower_congr_differences _ _ q (actual_signedTail_truncation_diff_norm hx (radialGrid m) (radialGrid_strictMono m).monotone R hR),
      ←ENNReal.rpow_mul,show 2/q*(p/2)=p/q by ring]
  rw [lintegral_congr_ae hEq]
  exact actual_Lp_finite_variation hp hq (radialGrid m) R (radialGrid_strictMono m).monotone hR hmΩ hmf hZero hA hL hMod hInput

theorem actual_Lp_full_jump {p q:ℝ}(hp:1<p)(hq:2<q){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L lam:ℝ}(hA:0<A)(hL:0<L)(hlam:0<lam)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal (L^p)):
    (∫⁻x,(ENNReal.ofReal (lam^2)*actualFullAngularJumpCount Ω f lam x)^(p/2))≤
      jumpSumC p*ENNReal.ofReal ((4*planarAllC 2 p q*A*L)^p):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  let a:=fun (x:Vec (n+2)) r=>angularSignedTail Ω f r x
  let F:ℕ→Vec (n+2)→ℝ≥0∞:=fun m x=>gridJumpCount (a x) lam m
  let c:=ENNReal.ofReal (lam^2)
  have hg:=actual_angularLocalGood_ae_Lp hmΩ hΩ hmf hp (hInput.trans_lt ENNReal.ofReal_lt_top)
  have he:∀ᵐx:Vec (n+2)∂volume,(c*actualFullAngularJumpCount Ω f lam x)^(p/2)=⨆m,(c*F m x)^(p/2):=by
    filter_upwards [hg] with x hx
    change (c*allPositiveJumpCount (a x) lam)^(p/2)=_
    rw [allPositiveJumpCount_eq_grid _ (actual_angularSignedTail_good_continuousOn hx) hlam,ENNReal.mul_iSup,
      rpow_iSup_positive (by positivity:0<p/2)]
  rw [lintegral_congr_ae he]
  have hM:∀m,Measurable (F m):=fun m=>jumpCount_ennreal_measurable _
    (fun i=>angularSignedTail_measurable hmΩ hmf (radialGrid m i)) _
  rw [lintegral_iSup (fun m=>(measurable_const.fun_mul (hM m)).pow_const (p/2)) (fun m k hmk x=>ENNReal.rpow_le_rpow
    (mul_le_mul_right (gridJumpCount_mono (a x) lam hmk) _) (by positivity))]
  apply iSup_le
  intro m
  let R:=radialGrid m (Fin.last (radialGridN m))+1
  have hR:∀i:Time (radialGridN m),0<radialGrid m i∧radialGrid m i<R:=fun i=>⟨radialGrid_pos m i,
    lt_of_le_of_lt ((radialGrid_strictMono m).monotone (Fin.le_last i)) (lt_add_one _)⟩
  have hEq:∀ᵐx:Vec (n+2)∂volume,(c*F m x)^(p/2)=(c*(finiteJumpCount (fun i=>angularTruncation Ω f (radialGrid m i) R x) lam:ℝ≥0∞))^(p/2):=by
    filter_upwards [hg] with x hx
    unfold F gridJumpCount a
    rw [finiteJumpCount_congr_differences _ _ _ (actual_signedTail_truncation_diff_norm hx (radialGrid m) (radialGrid_strictMono m).monotone R hR)]
  rw [lintegral_congr_ae hEq]
  exact actual_Lp_finite_jump hp hq (radialGrid m) R (radialGrid_strictMono m).monotone hR hmΩ hmf hZero hA hL hlam hMod hInput
end
end R324

end

/-! ## R324.ActualFullMaxFromVariation -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2800000
variable {n:ℕ}
lemma allPositiveMaxSq_le_variationSq {E:Type*}[NormedAddCommGroup E](a:ℝ→E){q:ℝ}(hq:0<q):
    allPositiveMaxSq a≤allPositiveVariationSq a q:=by
  have hPair:∀u v:ℝ,0<u→u≤v→ENNReal.ofReal (‖a u-a v‖^2)≤allPositiveVariationSq a q:=by
    intro u v hu huv
    let r:Time 1→ℝ:=fun i=>if i=0 then u else v
    have hr:Monotone r:=by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [r] at * <;> try exact huv
    have hr0:∀i,0<r i:=fun i=>by unfold r;split_ifs;exact hu;exact hu.trans_le huv
    let P:Finset (Interval 1):={(0,1)}
    have hP:DisjointFamily P:=by
      constructor
      · intro i hi
        simp only [P,Finset.mem_singleton] at hi
        rw [hi];decide
      · intro i hi j hj hn
        simp only [P,Finset.mem_singleton] at hi hj
        exact (hn (hi.trans hj.symm)).elim
    have hV:=finiteVariationPower_ge (a:=fun i=>a (r i)) (r:=q) hP
    have he:(∑i∈P,ENNReal.ofReal (‖a (r i.2)-a (r i.1)‖^q))=ENNReal.ofReal (‖a u-a v‖^q):=by
      simp [P,r,norm_sub_rev]
    rw [he] at hV
    have hB:=ENNReal.rpow_le_rpow hV (by positivity:0≤2/q)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
      ←Real.rpow_mul (norm_nonneg _),show q*(2/q)=2 by field_simp [hq.ne'],Real.rpow_two] at hB
    exact hB.trans (le_iSup_of_le 1 (le_iSup (fun s:PositiveSample 1=>(finiteVariationPower (fun i=>a (s.val i)) q)^(2/q)) ⟨r,hr,hr0⟩))
  unfold allPositiveMaxSq
  apply iSup_le
  intro u
  apply iSup_le
  intro v
  rcases le_total u.val v.val with h|h
  · exact hPair u v u.prop h
  · rw [norm_sub_rev];exact hPair v u v.prop h

def sourceMaxCp (p:ℝ):ℝ≥0∞:=ENNReal.ofReal ((4*planarAllC 1 p 3)^p)
lemma sourceMaxCp_finite (p:ℝ):sourceMaxCp p≠⊤:=ENNReal.ofReal_ne_top
theorem actual_Lp_full_max {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A p:ℝ}(hp:1<p)(hA:0<A)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^p))<⊤):
    (∫⁻x,(actualFullAngularMaxSq Ω f x)^(p/2))≤ sourceMaxCp p*ENNReal.ofReal (A^p)*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  have hg:=actual_angularLocalGood_ae_Lp hmΩ hΩ hmf hp hF
  have hPt:∀ᵐx:Vec (n+2)∂volume,(actualFullAngularMaxSq Ω f x)^(p/2)≤(actualFullAngularVariationSq Ω f 3 x)^(p/2):=by
    filter_upwards [hg] with x hx
    apply ENNReal.rpow_le_rpow _ (by positivity)
    rw [actualFullAngularMaxSq_eq_path hx]
    exact allPositiveMaxSq_le_variationSq _ (by norm_num:0<(3:ℝ))
  refine (lintegral_mono_ae hPt).trans ?_
  apply power_bound_of_all_positive_budgets (by linarith:0<p) hF.ne
    (ENNReal.mul_ne_top (sourceMaxCp_finite p) ENNReal.ofReal_ne_top)
  intro L hL hI
  refine (actual_Lp_full_variation hp (q:=3) (by norm_num) hmΩ hmf hZero hA hL hMod hI).trans_eq ?_
  have hG:0<planarAllC 1 p 3:=planarAllC_pos _ hp (by norm_num)
  unfold sourceMaxCp
  rw [Real.mul_rpow (by positivity) hL.le,Real.mul_rpow (by positivity) hA.le,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
end
end R324

end

/-! ## R324.ActualInfiniteTailLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {n:ℕ}
lemma actual_signedTail_limits_ae_Lp {p:ℝ}(hp:1<p){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal (L^p)):
    ∀ᵐx:Vec (n+2)∂volume,angularLocalGood Ω f x∧
      ∃L0 Linf:ℂ,Tendsto (fun r=>angularSignedTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 L0)∧
        Tendsto (fun r=>angularSignedTail Ω f r x) atTop (𝓝 Linf):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  have hg:=actual_angularLocalGood_ae_Lp hmΩ hΩ hmf hp (hInput.trans_lt ENNReal.ofReal_lt_top)
  let F:Vec (n+2)→ℝ≥0∞:=fun x=>⨆m,gridVariationSq (fun r=>angularSignedTail Ω f r x) 3 m
  have hMe:Measurable F:=Measurable.iSup (fun m=>(finiteVariationPower_measurable _
    (fun i=>angularSignedTail_measurable hmΩ hmf (radialGrid m i)) _).pow_const _)
  have hEq:∀ᵐx:Vec (n+2)∂volume,actualFullAngularVariationSq Ω f 3 x=F x:=hg.mono (fun x hx=>
    allPositiveVariationSq_eq_grid _ (actual_angularSignedTail_good_continuousOn hx) (by norm_num:0<(3:ℝ)))
  have hFin:(∫⁻x,(F x)^(p/2))<⊤:=by
    rw [←lintegral_congr_ae (hEq.mono fun x hx=>congrArg (fun z:ℝ≥0∞=>z^(p/2)) hx)]
    exact (actual_Lp_full_variation hp (q:=3) (by norm_num) hmΩ hmf hZero hA hL hMod hInput).trans_lt ENNReal.ofReal_lt_top
  filter_upwards [hg,hEq,ae_lt_top (hMe.pow_const (p/2)) hFin.ne] with x hx hX hF
  have hFt:F x≠⊤:=by
    intro h
    rw [h,ENNReal.top_rpow_of_pos (by positivity:0<p/2)] at hF
    exact (lt_irrefl _ hF)
  exact ⟨hx,actual_finite_jumps_limits _ (fullVariation_finite_implies_jump_finite _ (by norm_num:0<(3:ℝ)) (by change actualFullAngularVariationSq Ω f 3 x≠⊤;rw [hX];exact hFt))⟩
theorem actual_Lp_infinite_tail_path {p:ℝ}(hp:1<p){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal (L^p)):
    ∀ᵐx:Vec (n+2)∂volume,
      (∀r>0,Tendsto (fun R=>angularTruncation Ω f r R x) atTop (𝓝 (actualAngularTail Ω f r x)))∧
      (∀q:ℝ,allPositiveVariationSq (fun r=>actualAngularTail Ω f r x) q=actualFullAngularVariationSq Ω f q x)∧
      (∀lam:ℝ,allPositiveJumpCount (fun r=>actualAngularTail Ω f r x) lam=actualFullAngularJumpCount Ω f lam x)∧
      ∃P:ℂ,Tendsto (fun r=>actualAngularTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 P):=by
  filter_upwards [actual_signedTail_limits_ae_Lp hp hmΩ hmf hZero hA hL hMod hInput] with x hx
  obtain ⟨hg,L0,Linf,h0,hInf⟩:=hx
  refine ⟨?_,fun q=>actualAngularTail_fullVariation_eq hg hInf q,fun lam=>actualAngularTail_fullJump_eq hg hInf lam,L0-Linf,?_⟩
  · intro r hr
    rw [(actualAngularTail_limit_and_eq hg hInf hr).2]
    exact (actualAngularTail_limit_and_eq hg hInf hr).1
  · apply (h0.sub tendsto_const_nhds).congr'
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=0)] with r hr
    exact (actualAngularTail_limit_and_eq hg hInf hr).2.symm
theorem actual_Lp_tail_variation {p q:ℝ}(hp:1<p)(hq:2<q){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal (L^p)):
    (∫⁻x,(allPositiveVariationSq (fun r=>actualAngularTail Ω f r x) q)^(p/2))≤ENNReal.ofReal ((4*planarAllC 1 p q*A*L)^p):=by
  rw [lintegral_congr_ae ((actual_Lp_infinite_tail_path hp hmΩ hmf hZero hA hL hMod hInput).mono fun x hx=>
    congrArg (fun z:ℝ≥0∞=>z^(p/2)) (hx.2.1 q))]
  exact actual_Lp_full_variation hp hq hmΩ hmf hZero hA hL hMod hInput
theorem actual_Lp_tail_jump {p q:ℝ}(hp:1<p)(hq:2<q){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L lam:ℝ}(hA:0<A)(hL:0<L)(hlam:0<lam)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal (L^p)):
    (∫⁻x,(ENNReal.ofReal (lam^2)*allPositiveJumpCount (fun r=>actualAngularTail Ω f r x) lam)^(p/2))≤
      jumpSumC p*ENNReal.ofReal ((4*planarAllC 2 p q*A*L)^p):=by
  rw [lintegral_congr_ae ((actual_Lp_infinite_tail_path hp hmΩ hmf hZero hA hL hMod hInput).mono fun x hx=>
    congrArg (fun z:ℝ≥0∞=>(ENNReal.ofReal (lam^2)*z)^(p/2)) (hx.2.2.1 lam))]
  exact actual_Lp_full_jump hp hq hmΩ hmf hZero hA hL hlam hMod hInput

theorem actual_Lp_principal_measurable {p:ℝ}(hp:1<p){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal (L^p)):
    ∃P:Vec (n+2)→ℂ,Measurable P∧
      (∀ᵐx:Vec (n+2)∂volume,Tendsto (fun p:ℝ×ℝ=>angularTruncation Ω f p.1 p.2 x) principalRadiusFilter (𝓝 (P x)))∧
      (∀ᵐx:Vec (n+2)∂volume,Tendsto (fun r=>actualAngularTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 (P x))):=by
  have hAE:=actual_signedTail_limits_ae_Lp hp hmΩ hmf hZero hA hL hMod hInput
  let g:ℕ→Vec (n+2)→ℂ:=fun m x=>angularTruncation Ω f (principalRadiusSequence m).1 (principalRadiusSequence m).2 x
  let P':Vec (n+2)→ℂ:=fun x=>limUnder atTop (fun m=>g m x)
  have hT:∀ᵐx:Vec (n+2)∂volume,Tendsto (fun p:ℝ×ℝ=>angularTruncation Ω f p.1 p.2 x) principalRadiusFilter (𝓝 (P' x))∧
      Tendsto (fun r=>actualAngularTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 (P' x)):=by
    filter_upwards [hAE] with x hx
    obtain ⟨hg,L0,Linf,h0,hInf⟩:=hx
    have hDouble:Tendsto (fun p:ℝ×ℝ=>angularTruncation Ω f p.1 p.2 x) principalRadiusFilter (𝓝 (L0-Linf)):=by
      apply ((h0.comp tendsto_fst).sub (hInf.comp tendsto_snd)).congr'
      filter_upwards [principalRadiusFilter_good] with p hp'
      exact angularSignedTail_sub_good hg hp'.1 hp'.2
    have hL:Tendsto (fun m=>g m x) atTop (𝓝 (L0-Linf)):=hDouble.comp principalRadiusSequence_tendsto
    rw [show P' x=L0-Linf from hL.limUnder_eq]
    refine ⟨hDouble,?_⟩
    apply (h0.sub tendsto_const_nhds).congr'
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=0)] with r hr
    exact (actualAngularTail_limit_and_eq hg hInf hr).2.symm
  have hSeq:∀ᵐx:Vec (n+2)∂volume,Tendsto (fun m=>g m x) atTop (𝓝 (P' x)):=hT.mono (fun x hx=>hx.1.comp principalRadiusSequence_tendsto)
  have hP:AEMeasurable P' (volume:Measure (Vec (n+2))):=aemeasurable_of_tendsto_metrizable_ae'
    (fun m=>(angularTruncation_any_measurable hmΩ hmf _ _).aemeasurable) hSeq
  refine ⟨hP.mk P',hP.measurable_mk,?_,?_⟩
  · filter_upwards [hP.ae_eq_mk,hT] with x hx hy
    rw [←hx];exact hy.1
  · filter_upwards [hP.ae_eq_mk,hT] with x hx hy
    rw [←hx];exact hy.2
end
end R324

end

/-! ## R324.ActualAllPLuxemburg -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {n:ℕ}
def sourceVariationCp (p q:ℝ):ℝ≥0∞:=ENNReal.ofReal ((4*planarAllC 1 p q)^p)
def sourceJumpCp (p:ℝ):ℝ≥0∞:=jumpSumC p*ENNReal.ofReal ((4*planarAllC 2 p 3)^p)
lemma sourceVariationCp_finite (p q:ℝ):sourceVariationCp p q≠⊤:=ENNReal.ofReal_ne_top
lemma sourceJumpCp_finite {p:ℝ}(hp:1<p):sourceJumpCp p≠⊤:=ENNReal.mul_ne_top (jumpSumC_finite hp) ENNReal.ofReal_ne_top
theorem actual_Lp_max_Luxemburg {p:ℝ}(hp:1<p){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^p))<⊤):
    (∫⁻x,(actualFullAngularMaxSq Ω f x)^(p/2))≤ sourceMaxCp p*(∫⁻x,ENNReal.ofReal (‖f x‖^p))*ENNReal.ofReal ((angularLuxemburgNorm Ω)^p):=by
  apply power_bound_of_all_angular_scales (by linarith:0<p) hΩ (ENNReal.mul_ne_top (sourceMaxCp_finite p) hF.ne)
  intro A hA
  exact (actual_Lp_full_max hmΩ hmf hZero hp hA.1 hA.2 hF).trans_eq (by ring)
theorem actual_Lp_variation_Luxemburg {p:ℝ}(hp:1<p){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^p))<⊤){q:ℝ}(hq:2<q):
    (∫⁻x,(allPositiveVariationSq (fun r=>actualAngularTail Ω f r x) q)^(p/2))≤
      sourceVariationCp p q*(∫⁻x,ENNReal.ofReal (‖f x‖^p))*ENNReal.ofReal ((angularLuxemburgNorm Ω)^p):=by
  apply power_bound_of_all_angular_scales (by linarith:0<p) hΩ (ENNReal.mul_ne_top (sourceVariationCp_finite p q) hF.ne)
  intro A hA
  have h: (∫⁻x,(allPositiveVariationSq (fun r=>actualAngularTail Ω f r x) q)^(p/2))≤
      (sourceVariationCp p q*ENNReal.ofReal (A^p))*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
    apply power_bound_of_all_positive_budgets (by linarith:0<p) hF.ne (ENNReal.mul_ne_top (sourceVariationCp_finite p q) ENNReal.ofReal_ne_top)
    intro L hL hI
    refine (actual_Lp_tail_variation hp hq hmΩ hmf hZero hA.1 hL hA.2 hI).trans_eq ?_
    have hG:=planarAllC_pos (1:Fin 3) hp hq
    have hAs:A>0:=hA.1
    unfold sourceVariationCp
    rw [Real.mul_rpow (by positivity) hL.le,Real.mul_rpow (by positivity) hAs.le,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
  exact h.trans_eq (by ring)
theorem actual_Lp_jump_Luxemburg {p:ℝ}(hp:1<p){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^p))<⊤){lam:ℝ}(hlam:0<lam):
    (∫⁻x,(ENNReal.ofReal (lam^2)*allPositiveJumpCount (fun r=>actualAngularTail Ω f r x) lam)^(p/2))≤
      sourceJumpCp p*(∫⁻x,ENNReal.ofReal (‖f x‖^p))*ENNReal.ofReal ((angularLuxemburgNorm Ω)^p):=by
  apply power_bound_of_all_angular_scales (by linarith:0<p) hΩ (ENNReal.mul_ne_top (sourceJumpCp_finite hp) hF.ne)
  intro A hA
  have h: (∫⁻x,(ENNReal.ofReal (lam^2)*allPositiveJumpCount (fun r=>actualAngularTail Ω f r x) lam)^(p/2))≤
      (sourceJumpCp p*ENNReal.ofReal (A^p))*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
    apply power_bound_of_all_positive_budgets (by linarith:0<p) hF.ne (ENNReal.mul_ne_top (sourceJumpCp_finite hp) ENNReal.ofReal_ne_top)
    intro L hL hI
    refine (actual_Lp_tail_jump hp (q:=3) (by norm_num) hmΩ hmf hZero hA.1 hL hlam hA.2 hI).trans_eq ?_
    have hG:=planarAllC_pos (2:Fin 3) hp (q:=3) (by norm_num)
    have hAs:A>0:=hA.1
    unfold sourceJumpCp
    rw [Real.mul_rpow (by positivity) hL.le,Real.mul_rpow (by positivity) hAs.le,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
    ring
  exact h.trans_eq (by ring)
end
end R324

end

/-! ## R324.ActualPrincipalValueAllLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {n:ℕ}
theorem actual_Lp_source_principal_strong_tail {p:ℝ}(hp:1<p){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^p))<⊤):
    ∃P:Vec (n+2)→ℂ,Measurable P∧
      (∀ᵐx:Vec (n+2)∂volume,Tendsto (fun r=>actualAngularTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 (P x)))∧
      (∫⁻x,ENNReal.ofReal (‖P x‖^p))≤ sourceMaxCp p*(∫⁻x,ENNReal.ofReal (‖f x‖^p))*ENNReal.ofReal ((angularLuxemburgNorm Ω)^p)∧
      Tendsto (fun r:ℝ=>∫⁻x,ENNReal.ofReal (‖actualAngularTail Ω f r x-P x‖^p)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have hΩcopy:=hΩ
  obtain ⟨A,hA⟩:=hΩ
  let L:=((∫⁻x,ENNReal.ofReal (‖f x‖^p)).toReal+1)^(1/p)
  have hL:0<L:=Real.rpow_pos_of_pos (by positivity) _
  have hI:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal (L^p):=by
    unfold L
    rw [←Real.rpow_mul (by positivity),show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],
      Real.rpow_one,←ENNReal.ofReal_toReal hF.ne,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨P,hP,hPae,hPV⟩:=actual_Lp_principal_measurable hp hmΩ hmf hZero hA.1 hL hA.2 hI
  have hTail:=actual_Lp_infinite_tail_path hp hmΩ hmf hZero hA.1 hL hA.2 hI
  have hMax:=actual_Lp_max_Luxemburg hp hmΩ hmf hZero hΩcopy hF
  have hB:∀ᵐx:Vec (n+2)∂volume,ENNReal.ofReal (‖P x‖^p)≤(actualFullAngularMaxSq Ω f x)^(p/2):=by
    filter_upwards [hPae] with x hx
    have h:=ENNReal.rpow_le_rpow (principalValue_norm_le_max hx) (by positivity:0≤p/2)
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity:0≤p/2),←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _),
      show (2:ℕ)*(p/2)=p by push_cast;ring] at h
    exact h
  refine ⟨P,hP,hPV,(lintegral_mono_ae hB).trans hMax,?_⟩
  have hMfinite:(∫⁻x,(actualFullAngularMaxSq Ω f x)^(p/2))<⊤:=hMax.trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (sourceMaxCp_finite p)) hF) ENNReal.ofReal_lt_top)
  have hStrong:Tendsto (fun z:ℝ×ℝ=>∫⁻x,ENNReal.ofReal (‖angularTruncation Ω f z.1 z.2 x-P x‖^p)) principalRadiusFilter (𝓝 0):=by
    haveI:(𝓝[>] (0:ℝ)).IsCountablyGenerated:=by unfold nhdsWithin;infer_instance
    haveI:(atTop:Filter ℝ).IsCountablyGenerated:=atTop_isCountablyGenerated_of_archimedean
    haveI:principalRadiusFilter.IsCountablyGenerated:=Filter.prod.isCountablyGenerated _ _
    let E:ℝ×ℝ→Vec (n+2)→ℝ≥0∞:=fun z x=>ENNReal.ofReal (‖angularTruncation Ω f z.1 z.2 x-P x‖^p)
    have hE:∀z:ℝ×ℝ,Measurable (E z):=fun z=>((angularTruncation_any_measurable hmΩ hmf z.1 z.2).sub hP).norm.pow_const p |>.ennreal_ofReal
    have hDom:∀ᶠz:ℝ×ℝ in principalRadiusFilter,∀ᵐx:Vec (n+2)∂volume,E z x≤2^p*(actualFullAngularMaxSq Ω f x)^(p/2):=by
      filter_upwards [principalRadiusFilter_good] with z hz
      filter_upwards [hB] with x hx
      have h1:‖angularTruncation Ω f z.1 z.2 x-P x‖^2≤
        2*(‖angularTruncation Ω f z.1 z.2 x‖^2+‖P x‖^2):=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by nlinarith [sq_nonneg (‖angularTruncation Ω f z.1 z.2 x‖-‖P x‖)])
      have h2:ENNReal.ofReal ‖angularTruncation Ω f z.1 z.2 x-P x‖^2≤4*actualFullAngularMaxSq Ω f x:=by
        have hP':ENNReal.ofReal (‖P x‖^2)≤actualFullAngularMaxSq Ω f x:=by
          have hh:=ENNReal.rpow_le_rpow hx (by positivity:0≤2/p)
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by positivity),←Real.rpow_mul (norm_nonneg _),
            show p*(2/p)=2 by field_simp [ne_of_gt (by linarith:0<p)],Real.rpow_two,
            ←ENNReal.rpow_mul,show p/2*(2/p)=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one] at hh
          exact hh
        -- The real square bound, followed by the actual full maximal square.
        have hh:=ENNReal.ofReal_le_ofReal h1
        rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at hh
        have h3:ENNReal.ofReal (‖angularTruncation Ω f z.1 z.2 x-P x‖^2)≤4*actualFullAngularMaxSq Ω f x:=
          hh.trans ((mul_le_mul_right (add_le_add (actualFullAngularMaxSq_ge Ω f x hz.1 (hz.1.trans_le hz.2)) hP') 2).trans_eq (by ring))
        simpa [ENNReal.ofReal_pow (norm_nonneg _)] using h3
      have hh:=ENNReal.rpow_le_rpow h2 (by positivity:0≤p/2)
      rw [←ENNReal.ofReal_pow (norm_nonneg _),ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity:0≤p/2),
        ←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _),show (2:ℕ)*(p/2)=p by push_cast;ring,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤p/2),show (4:ℝ≥0∞)=(2:ℝ≥0∞)^2 by norm_num,
        ←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (2:ℕ)*(p/2)=p by push_cast;ring] at hh
      exact hh
    have hDomFin:(∫⁻x,2^p*(actualFullAngularMaxSq Ω f x)^(p/2))≠⊤:=by
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)) hMfinite.ne
    have hLim:∀ᵐx:Vec (n+2)∂volume,Tendsto (fun z=>E z x) principalRadiusFilter (𝓝 0):=by
      filter_upwards [hPae] with x hx
      have hC:Tendsto (fun _:ℝ×ℝ=>P x) principalRadiusFilter (𝓝 (P x)):=tendsto_const_nhds
      have ht:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((Real.continuous_rpow_const (by linarith:0≤p)).continuousAt.tendsto.comp ((hx.sub hC).norm))
      simpa [Function.comp_def,E,Real.zero_rpow (ne_of_gt (by linarith:0<p))] using ht
    simpa only [E,lintegral_zero] using tendsto_lintegral_filter_of_dominated_convergence
      (fun x=>2^p*(actualFullAngularMaxSq Ω f x)^(p/2)) (Eventually.of_forall hE) hDom hDomFin hLim
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  let η:ℝ≥0∞:=min ε 1/2
  have hMin:0 < min ε (1:ℝ≥0∞):=lt_min hε (by norm_num)
  have hε2:0<η:=ENNReal.div_pos hMin.ne' (by norm_num)
  have hε2le:η<ε:=(ENNReal.half_lt_self hMin.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))).trans_le (min_le_left _ _)
  have hSmall:∀ᶠz:ℝ×ℝ in principalRadiusFilter,(∫⁻x,ENNReal.ofReal (‖angularTruncation Ω f z.1 z.2 x-P x‖^p))≤η:=
    (ENNReal.tendsto_nhds_zero.mp hStrong) η hε2
  have hCur:=hSmall.curry
  filter_upwards [hCur,self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=0)] with r hr hr0
  let g:ℕ→Vec (n+2)→ℝ≥0∞:=fun m x=>ENNReal.ofReal (‖angularTruncation Ω f r (m:ℝ) x-P x‖^p)
  have hg:∀m,Measurable (g m):=fun m=>((angularTruncation_any_measurable hmΩ hmf r m).sub hP).norm.pow_const p |>.ennreal_ofReal
  have hAE:∀ᵐx:Vec (n+2)∂volume,Tendsto (fun m=>g m x) atTop
      (𝓝 (ENNReal.ofReal (‖actualAngularTail Ω f r x-P x‖^p))):=by
    filter_upwards [hTail] with x hx
    have hT:Tendsto (fun m:ℕ=>angularTruncation Ω f r (m:ℝ) x) atTop (𝓝 (actualAngularTail Ω f r x)):=
      (hx.1 r hr0).comp tendsto_natCast_atTop_atTop
    have hC:Tendsto (fun _ :ℕ=>P x) atTop (𝓝 (P x)):=tendsto_const_nhds
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuous_rpow_const (by linarith:0≤p)).continuousAt.tendsto.comp ((hT.sub hC).norm))
  have hFatou:(∫⁻x,ENNReal.ofReal (‖actualAngularTail Ω f r x-P x‖^p))≤liminf (fun m=>∫⁻x,g m x) atTop:=by
    rw [lintegral_congr_ae (hAE.mono fun x hx=>hx.liminf_eq.symm)]
    exact lintegral_liminf_le hg
  have hSmallSeq:∀ᶠm:ℕ in atTop,(∫⁻x,g m x)≤η:=tendsto_natCast_atTop_atTop.eventually hr
  exact (hFatou.trans ((liminf_le_liminf hSmallSeq).trans_eq (liminf_const _))).trans hε2le.le
end
end R324

end

/-! ## R324.ActualSourceDisjoint -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {E:Type*}[NormedAddCommGroup E]

/-- Exactly the source's nonempty lists 0<s₁<t₁≤...≤ sₘ<tₘ,
with m=k+1. -/
structure SourceDisjointRadii (k:ℕ) where
  s:Time k→ℝ
  t:Time k→ℝ
  pos:∀i,0<s i
  within:∀i,s i<t i
  separated:∀i j,i<j→t i≤ s j

def sourceDisjointVariationSq (a:ℝ→E)(q:ℝ):ℝ≥0∞:=
  ⨆k:ℕ,⨆R:SourceDisjointRadii k,(∑i:Time k,ENNReal.ofReal (‖a (R.t i)-a (R.s i)‖^q))^(2/q)
def sourceDisjointJumpCount (a:ℝ→E)(lam:ℝ):ℝ≥0∞:=
  ⨆k:ℕ,⨆R:SourceDisjointRadii k,if ∀i:Time k,lam<‖a (R.t i)-a (R.s i)‖ then (k+1:ℝ≥0∞) else 0

def radiiSlot {k:ℕ}(i:Time (2*k+1)):Time k:=⟨i.val/2,by have h:=i.isLt;omega⟩
def sourceRadiiSample {k:ℕ}(R:SourceDisjointRadii k)(i:Time (2*k+1)):ℝ:=
  if i.val%2=0 then R.s (radiiSlot i) else R.t (radiiSlot i)
def sourceRadiiPair {k:ℕ}(i:Time k):Interval (2*k+1):=
  (⟨2*i.val,by have h:=i.isLt;omega⟩,⟨2*i.val+1,by have h:=i.isLt;omega⟩)
lemma sourceRadiiSample_left {k:ℕ}(R:SourceDisjointRadii k)(i:Time k):
    sourceRadiiSample R (sourceRadiiPair i).1=R.s i:=by
  have he:radiiSlot (sourceRadiiPair i).1=i:=Fin.ext (by change (2*i.val)/2=i.val;omega)
  have hh:((sourceRadiiPair i).1.val)%2=0:=by change (2*i.val)%2=0;omega
  rw [sourceRadiiSample,if_pos hh,he]
lemma sourceRadiiSample_right {k:ℕ}(R:SourceDisjointRadii k)(i:Time k):
    sourceRadiiSample R (sourceRadiiPair i).2=R.t i:=by
  have he:radiiSlot (sourceRadiiPair i).2=i:=Fin.ext (by change (2*i.val+1)/2=i.val;omega)
  have hh:((sourceRadiiPair i).2.val)%2≠0:=by change (2*i.val+1)%2≠0;omega
  rw [sourceRadiiSample,if_neg hh,he]
lemma sourceRadiiSample_monotone {k:ℕ}(R:SourceDisjointRadii k):Monotone (sourceRadiiSample R):=by
  intro i j hij
  have hV:i.val≤j.val:=hij
  have hS:radiiSlot i≤radiiSlot j:=by change i.val/2≤j.val/2;omega
  rcases lt_or_eq_of_le hS with hlt|heq
  · have hSep:=R.separated _ _ hlt
    unfold sourceRadiiSample
    split_ifs <;> linarith [R.within (radiiSlot i),R.within (radiiSlot j)]
  · unfold sourceRadiiSample
    rw [heq]
    split_ifs with h1 h2
    · exact le_rfl
    · exact (R.within _).le
    · exfalso
      have hE:i.val/2=j.val/2:=congrArg Fin.val heq
      omega
    · exact le_rfl
lemma sourceRadiiSample_pos {k:ℕ}(R:SourceDisjointRadii k)(i:Time (2*k+1)):0<sourceRadiiSample R i:=by
  unfold sourceRadiiSample
  split_ifs
  · exact R.pos _
  · exact (R.pos _).trans (R.within _)
lemma sourceRadiiPair_injective (k:ℕ):Function.Injective (@sourceRadiiPair k):=by
  intro i j he
  have hh:=congrArg (fun p:Interval (2*k+1)=>p.1.val) he
  change 2*i.val=2*j.val at hh
  apply Fin.ext
  omega
lemma sourceRadiiPair_disjoint (k:ℕ):DisjointFamily (Finset.univ.image (@sourceRadiiPair k)):=by
  refine ⟨?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
    change 2*i.val<2*i.val+1
    omega
  · intro p hp q hq hne
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hq
    have hn:i≠j:=fun hh=>hne (congrArg (@sourceRadiiPair k) hh)
    have hV:i.val≠j.val:=fun hh=>hn (Fin.ext hh)
    change 2*i.val+1≤2*j.val∨2*j.val+1≤2*i.val
    omega

theorem sourceDisjointVariationSq_le_allPositive (a:ℝ→E){q:ℝ}(hq:0<q):
    sourceDisjointVariationSq a q≤allPositiveVariationSq a q:=by
  unfold sourceDisjointVariationSq
  apply iSup_le
  intro k
  apply iSup_le
  intro R
  let r:PositiveSample (2*k+1):=⟨sourceRadiiSample R,sourceRadiiSample_monotone R,sourceRadiiSample_pos R⟩
  have h:=finiteVariationPower_ge (a:=fun i=>a (r.val i)) (r:=q) (sourceRadiiPair_disjoint k)
  rw [Finset.sum_image (sourceRadiiPair_injective k).injOn] at h
  have hE:∀i:Time k,a (r.val (sourceRadiiPair i).2)=a (R.t i)∧a (r.val (sourceRadiiPair i).1)=a (R.s i):=
    fun i=>⟨congrArg a (sourceRadiiSample_right R i),congrArg a (sourceRadiiSample_left R i)⟩
  simp_rw [fun i=>(hE i).1,fun i=>(hE i).2] at h
  refine (ENNReal.rpow_le_rpow h (by positivity)).trans ?_
  unfold allPositiveVariationSq
  exact le_iSup_of_le (2*k+1) (le_iSup (fun r:PositiveSample (2*k+1)=>(finiteVariationPower (fun i=>a (r.val i)) q)^(2/q)) r)

theorem sourceDisjointJumpCount_le_allPositive (a:ℝ→E)(lam:ℝ):
    sourceDisjointJumpCount a lam≤allPositiveJumpCount a lam:=by
  unfold sourceDisjointJumpCount
  apply iSup_le
  intro k
  apply iSup_le
  intro R
  split_ifs with h
  · let r:PositiveSample (2*k+1):=⟨sourceRadiiSample R,sourceRadiiSample_monotone R,sourceRadiiSample_pos R⟩
    let S:=Finset.univ.image (@sourceRadiiPair k)
    have hJ:FiniteJumpFamily (fun i=>a (r.val i)) lam S:=by
      refine ⟨sourceRadiiPair_disjoint k,?_⟩
      intro p hp
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
      change lam<‖a (sourceRadiiSample R (sourceRadiiPair i).2)-a (sourceRadiiSample R (sourceRadiiPair i).1)‖
      rw [sourceRadiiSample_right,sourceRadiiSample_left]
      exact h i
    have hCard:S.card=k+1:=by unfold S;rw [Finset.card_image_of_injective _ (sourceRadiiPair_injective k),Finset.card_univ,Fintype.card_fin]
    have hc:=finiteJumpCount_ge hJ
    rw [hCard] at hc
    refine (show (k+1:ℝ≥0∞)≤(finiteJumpCount (fun i=>a (r.val i)) lam:ℝ≥0∞) by exact_mod_cast hc).trans ?_
    unfold allPositiveJumpCount
    exact le_iSup_of_le (2*k+1) (le_iSup (fun r:PositiveSample (2*k+1)=>(finiteJumpCount (fun i=>a (r.val i)) lam:ℝ≥0∞)) r)
  · exact bot_le

/-- The complete p=2 source branch with the literal disjoint-list
definition and actual Luxemburg norm; dimension-free constants and a
measurable principal limit, including strong L² of the true outer tail. -/
theorem R324_Theorem2_1_p2 {n:ℕ}{Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))<⊤){q:ℝ}(hq:2<q):
    let B:ℝ≥0∞:=(∫⁻x,ENNReal.ofReal (‖f x‖^2))*ENNReal.ofReal ((angularLuxemburgNorm Ω)^2)
    (∫⁻x,actualFullAngularMaxSq Ω f x)≤ sourceMaxC2*B∧
    (∫⁻x,sourceDisjointVariationSq (fun r=>actualAngularTail Ω f r x) q)≤ sourceVariationC2 q*B∧
    (∀lam>0,ENNReal.ofReal (lam^2)*(∫⁻x,sourceDisjointJumpCount (fun r=>actualAngularTail Ω f r x) lam)≤ sourceJumpC2*B)∧
    ∃P:Vec (n+2)→ℂ,Measurable P∧
      (∀ᵐx:Vec (n+2)∂volume,Tendsto (fun r=>actualAngularTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 (P x)))∧
      (∫⁻x,ENNReal.ofReal (‖P x‖^2))≤ sourceMaxC2*B∧
      Tendsto (fun r:ℝ=>∫⁻x,ENNReal.ofReal (‖actualAngularTail Ω f r x-P x‖^2)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  dsimp
  refine ⟨?_,?_,?_,?_⟩
  · rw [←mul_assoc]
    exact actual_L2_max_Luxemburg hmΩ hmf hZero hΩ hF
  · rw [←mul_assoc]
    exact (lintegral_mono fun x=>sourceDisjointVariationSq_le_allPositive _ (by linarith:0<q)).trans
      (actual_L2_variation_Luxemburg hmΩ hmf hZero hΩ hF hq)
  · intro lam hlam
    rw [←mul_assoc]
    exact (mul_le_mul_right (lintegral_mono fun x=>sourceDisjointJumpCount_le_allPositive _ lam) _).trans
      (actual_L2_jump_Luxemburg hmΩ hmf hZero hΩ hF hlam)
  · simpa only [mul_assoc] using actual_L2_source_principal_strong_tail hmΩ hmf hZero hΩ hF
end
end R324

end

/-! ## R324.ActualSourceDisjointAllLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {n:ℕ}
/-- Literal complete source theorem, for complex or real inputs, every
real 1<p<∞ and q>2, all d=n+2, actual mean-zero angular LlogL
Luxemburg norm and true arbitrarily separated real radius intervals.
The three p-th moment constants are finite and independent of d;
maximal, jump and principal constants depend on p alone. -/
theorem R324_Theorem2_1_all_p {p:ℝ}(hp:1<p){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^p))<⊤){q:ℝ}(hq:2<q):
    let B:ℝ≥0∞:=(∫⁻x,ENNReal.ofReal (‖f x‖^p))*ENNReal.ofReal ((angularLuxemburgNorm Ω)^p)
    (∫⁻x,(actualFullAngularMaxSq Ω f x)^(p/2))≤ sourceMaxCp p*B∧
    (∫⁻x,(sourceDisjointVariationSq (fun r=>actualAngularTail Ω f r x) q)^(p/2))≤ sourceVariationCp p q*B∧
    (∀lam>0,(∫⁻x,(ENNReal.ofReal (lam^2)*sourceDisjointJumpCount (fun r=>actualAngularTail Ω f r x) lam)^(p/2))≤ sourceJumpCp p*B)∧
    ∃P:Vec (n+2)→ℂ,Measurable P∧
      (∀ᵐx:Vec (n+2)∂volume,Tendsto (fun r=>actualAngularTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 (P x)))∧
      (∫⁻x,ENNReal.ofReal (‖P x‖^p))≤ sourceMaxCp p*B∧
      Tendsto (fun r:ℝ=>∫⁻x,ENNReal.ofReal (‖actualAngularTail Ω f r x-P x‖^p)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  dsimp
  refine ⟨?_,?_,?_,?_⟩
  · rw [←mul_assoc]
    exact actual_Lp_max_Luxemburg hp hmΩ hmf hZero hΩ hF
  · rw [←mul_assoc]
    exact (lintegral_mono fun x=>ENNReal.rpow_le_rpow
      (sourceDisjointVariationSq_le_allPositive (fun r=>actualAngularTail Ω f r x) (by linarith:0<q))
      (by positivity:0≤p/2)).trans (actual_Lp_variation_Luxemburg hp hmΩ hmf hZero hΩ hF hq)
  · intro lam hlam
    rw [←mul_assoc]
    exact (lintegral_mono fun x=>ENNReal.rpow_le_rpow
      (mul_le_mul_right (sourceDisjointJumpCount_le_allPositive (fun r=>actualAngularTail Ω f r x) lam) _)
      (by positivity:0≤p/2)).trans (actual_Lp_jump_Luxemburg hp hmΩ hmf hZero hΩ hF hlam)
  · simpa only [mul_assoc] using actual_Lp_source_principal_strong_tail hp hmΩ hmf hZero hΩ hF

def sourceNormCpq (p q:ℝ):ℝ≥0∞:=(sourceMaxCp p)^(1/p)+(sourceVariationCp p q)^(1/p)+(sourceJumpCp p)^(1/p)
lemma sourceNormCpq_finite {p q:ℝ}(hp:1<p):sourceNormCpq p q≠⊤:=by
  unfold sourceNormCpq
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity) (sourceMaxCp_finite p),
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (sourceVariationCp_finite p q)⟩,ENNReal.rpow_ne_top_of_nonneg (by positivity) (sourceJumpCp_finite hp)⟩
/-- Exact summed norms and supremum in λ in published equation (2). -/
theorem R324_Theorem2_1_eq2_all_p {p q:ℝ}(hp:1<p)(hq:2<q){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^p))<⊤):
    (∫⁻x,(actualFullAngularMaxSq Ω f x)^(p/2))^(1/p)+
      (∫⁻x,(sourceDisjointVariationSq (fun r=>actualAngularTail Ω f r x) q)^(p/2))^(1/p)+
      (⨆lam:{lam:ℝ // 0<lam},(∫⁻x,(ENNReal.ofReal (lam.val^2)*sourceDisjointJumpCount (fun r=>actualAngularTail Ω f r x) lam)^(p/2))^(1/p))
      ≤ sourceNormCpq p q*ENNReal.ofReal (angularLuxemburgNorm Ω)*(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
  have h:=R324_Theorem2_1_all_p hp hmΩ hmf hZero hΩ hF hq
  dsimp only at h
  obtain ⟨hM,hV,hJ,hPV⟩:=h
  let B:ℝ≥0∞:=(∫⁻x,ENNReal.ofReal (‖f x‖^p))*ENNReal.ofReal ((angularLuxemburgNorm Ω)^p)
  have hb:B^(1/p)=ENNReal.ofReal (angularLuxemburgNorm Ω)*(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
    unfold B
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.ofReal_rpow_of_nonneg (angularLuxemburgNorm_nonneg hΩ) (by linarith),
      ←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one,mul_comm]
  have hSum:∀C:ℝ≥0∞,(C*B)^(1/p)=C^(1/p)*B^(1/p):=fun C=>ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
  have hM':(∫⁻x,(actualFullAngularMaxSq Ω f x)^(p/2))^(1/p)≤(sourceMaxCp p)^(1/p)*B^(1/p):=
    (ENNReal.rpow_le_rpow hM (by positivity)).trans_eq (hSum _)
  have hV':(∫⁻x,(sourceDisjointVariationSq (fun r=>actualAngularTail Ω f r x) q)^(p/2))^(1/p)≤
      (sourceVariationCp p q)^(1/p)*B^(1/p):=(ENNReal.rpow_le_rpow hV (by positivity)).trans_eq (hSum _)
  have hJ':(⨆lam:{lam:ℝ // 0<lam},(∫⁻x,(ENNReal.ofReal (lam.val^2)*sourceDisjointJumpCount (fun r=>actualAngularTail Ω f r x) lam)^(p/2))^(1/p))≤
      (sourceJumpCp p)^(1/p)*B^(1/p):=by
    apply iSup_le
    intro lam
    exact (ENNReal.rpow_le_rpow (hJ lam lam.prop) (by positivity)).trans_eq (hSum _)
  exact (add_le_add (add_le_add hM' hV') hJ').trans_eq (by rw [hb];unfold sourceNormCpq;ring)
end
end R324

end

/-! ## R324.ActualSourceTailAllLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2900000
variable {n:ℕ}
/-- Actual outer radius limit for every real ε>0 on one common
full-measure set, together with exact path variation/jump identities.
No choice of a single countable set of ε is needed in the conclusion. -/
theorem R324_Theorem2_1_tail_all_p {p:ℝ}(hp:1<p){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^p))<⊤):
    ∀ᵐx:Vec (n+2)∂volume,
      (∀r>0,Tendsto (fun R=>angularTruncation Ω f r R x) atTop (𝓝 (actualAngularTail Ω f r x)))∧
      (∀q:ℝ,allPositiveVariationSq (fun r=>actualAngularTail Ω f r x) q=actualFullAngularVariationSq Ω f q x)∧
      (∀lam:ℝ,allPositiveJumpCount (fun r=>actualAngularTail Ω f r x) lam=actualFullAngularJumpCount Ω f lam x)∧
      ∃P:ℂ,Tendsto (fun r=>actualAngularTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 P):=by
  obtain ⟨A,hA⟩:=hΩ
  let L:=((∫⁻x,ENNReal.ofReal (‖f x‖^p)).toReal+1)^(1/p)
  have hL:0<L:=Real.rpow_pos_of_pos (by positivity) _
  have hI:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal (L^p):=by
    unfold L
    rw [←Real.rpow_mul (by positivity),show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],
      Real.rpow_one,←ENNReal.ofReal_toReal hF.ne,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact actual_Lp_infinite_tail_path hp hmΩ hmf hZero hA.1 hL hA.2 hI
end
end R324

end
