module

public import R17.AverageDerivative
public import R17.PotentialKernelBounds
public import R17.GridPacketWitness
public import R17.MarkovGradient

/-! ## R17.BallDensity -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Actual normalized open Euclidean ball density, not an abstract weight. -/
def ballDensity (d:ℕ) (r:ℝ) (y:X d):ℝ :=
  (ball (0:X d) r).indicator (fun _=>(volume (ball (0:X d) r)).toReal⁻¹) y

lemma ballDensity_measurable (d:ℕ) (r:ℝ) : Measurable (ballDensity d r) :=
  measurable_const.indicator measurableSet_ball

lemma ballDensity_bound (d:ℕ) (r:ℝ) (y:X d) :
    0≤ ballDensity d r y ∧ ‖ballDensity d r y‖≤(volume (ball (0:X d) r)).toReal⁻¹ := by
  unfold ballDensity
  by_cases hy:y∈ball (0:X d) r
  · rw [indicator_of_mem hy,Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
    exact ⟨inv_nonneg.mpr ENNReal.toReal_nonneg,le_rfl⟩
  · rw [indicator_of_notMem hy,norm_zero]
    exact ⟨le_rfl,inv_nonneg.mpr ENNReal.toReal_nonneg⟩

lemma ballDensity_equal_ballAvg (f:X d→ℝ) (c:X d) {r:ℝ} (hr:0< r) :
    (∫ y, f y*ballDensity d r (y-c) ∂volume)=R136.ballAvg f c r := by
  unfold R136.ballAvg
  have hv : volume (ball c r)=volume (ball (0:X d) r) := by
    have hm := measurePreserving_add_left (volume:Measure (X d)) c
    have hp : (fun z:X d=>c+z) ⁻¹' ball c r=ball 0 r := by ext z; simp [mem_ball,dist_eq_norm]
    rw [←hp]
    exact (hm.measure_preimage (show MeasurableSet (ball c r) from measurableSet_ball).nullMeasurableSet).symm
  have hEq :
      (fun y:X d=>f y*ballDensity d r (y-c)) =
      (ball c r).indicator (fun y=>f y*(volume (ball (0:X d) r)).toReal⁻¹) := by
    funext y
    by_cases hy:y∈ball c r
    · have hy':y-c∈ball (0:X d) r:=by simpa [mem_ball,dist_eq_norm] using hy
      simp only [ballDensity,indicator_of_mem hy,indicator_of_mem hy']
    · have hy':y-c∉ball (0:X d) r:=by simpa [mem_ball,dist_eq_norm] using hy
      rw [ballDensity,indicator_of_notMem hy,indicator_of_notMem hy',mul_zero]
  rw [hEq,integral_indicator measurableSet_ball,integral_mul_const,hv]
  ring

/-- Actual directional derivative of the normalized moving-ball average
is the pairing with its literal density, for every smooth compactly
supported real input and every direction. -/
theorem unitAvgDerivative_ballDensity {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (c v:X d) {r:ℝ} (hr:0< r) :
    unitAvgDerivative g c r v =
      ∫ y, fderiv ℝ g y v*ballDensity d r (y-c) ∂volume := by
  let f:X d→ℝ:=fun y=>fderiv ℝ g y v
  rw [ballDensity_equal_ballAvg f c hr,←unitAvg_eq_ballAvg f c hr,
    unitAvgDerivative_apply hg]
  unfold unitAvg R136.ballAvg f
  ring

end
end R17

end

/-! ## R17.MovingTerm -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

lemma unitAvgDerivative_bound {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    {B:ℝ} (hB:0≤ B) (hDb:∀y,‖fderiv ℝ g y‖≤ B)
    (c u:X d) (r:ℝ) :
    ‖unitAvgDerivative g c r u‖≤ B*‖u‖ := by
  rw [unitAvgDerivative_apply hg,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  have hI : IntegrableOn (fun z=>fderiv ℝ g (c+r • z) u) (ball 0 1) volume :=
    ((hg.continuous_fderiv (by norm_num)).comp
      (show Continuous (fun z:X d=>c+r • z) by fun_prop)).clm_apply continuous_const
      |>.continuousOn.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set ball_subset_closedBall
  have hm : (∫ z in ball (0:X d) 1,‖fderiv ℝ g (c+r • z) u‖ ∂volume)≤
      ∫ _z in ball (0:X d) 1,B*‖u‖ ∂volume :=
    setIntegral_mono_on hI.norm (integrableOn_const measure_ball_lt_top.ne)
      measurableSet_ball (fun z _=> ((fderiv ℝ g (c+r • z)).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (hDb _) (norm_nonneg _)))
  have hnorm := (norm_integral_le_integral_norm _).trans hm
  have H := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr
    (show 0≤(volume (ball (0:X d) 1)).toReal from ENNReal.toReal_nonneg))
  rw [setIntegral_const,Measure.real_def,smul_eq_mul,←mul_assoc,
    inv_mul_cancel₀ (unitVolume_real_pos d).ne',one_mul] at H
  exact H

/-- Kernel of one literal directional term in the moving-centre average. -/
def actualMovingTerm (f:X d→ℝ) (c w b:X d) (r ε t:ℝ) (y:X d):ℝ :=
  sweptKernel f (fun s=>ballDensity d r (s-c)) ε (-w-ε • b) y t

/-- This theorem exactly rewrites a true directional swept kernel paired
with a spatial gradient into the actual weighted moving-center derivative
integral, including both orders of integration and the ball normalization.
It is the Fubini bridge necessary for source §3. -/
theorem actualMovingTerm_pair {g f:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) (hf:Integrable f volume) (hfm:Measurable f)
    (c w b u:X d) {r t ε:ℝ} (hr:0< r) (ht:0≤ t) :
    (∫ y, fderiv ℝ g y u*actualMovingTerm f c w b r ε t y ∂volume) =
      ∫ z,f z*intervalIntegral (fun l:ℝ=>unitAvgDerivative g
        (c+l • velocity w b ε z) r u) 0 t volume ∂volume := by
  let H:X d→ℝ:=fun y=>fderiv ℝ g y u
  have hHc:Continuous H := (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hH:Integrable H volume:=hHc.integrable_of_hasCompactSupport (hS.fderiv_apply (𝕜:=ℝ) u)
  have hHm:=hHc.measurable
  let κ:X d→ℝ:=fun s=>ballDensity d r (s-c)
  let B:ℝ:=(volume (ball (0:X d) r)).toReal⁻¹
  have hκ:Measurable κ := (ballDensity_measurable d r).comp (by fun_prop : Measurable (fun s:X d=>s-c))
  have hB:0≤ B:=inv_nonneg.mpr ENNReal.toReal_nonneg
  have hKb:∀y,‖κ y‖≤ B := fun y=>(ballDensity_bound d r (y-c)).2
  change (∫ y,H y*sweptKernel f κ ε (-w-ε • b) y t ∂volume)=_
  rw [sweptKernel_pair_swap hf hfm hH hHm hκ hB hKb]
  have heq (l:ℝ) (z:X d):
      (∫ y,H y*κ (y+l • (-w-ε • b)+(ε*l) • z) ∂volume) =
      unitAvgDerivative g (c+l • velocity w b ε z) r u := by
    rw [unitAvgDerivative_ballDensity hg (c+l • velocity w b ε z) u hr]
    apply integral_congr_ae (Eventually.of_forall _)
    intro y
    change H y*ballDensity d r (y+l • (-w-ε • b)+(ε*l) • z-c)=_
    have htEq:y+l • (-w-ε • b)+(ε*l) • z-c=
        y-(c+l • velocity w b ε z):=by
      unfold velocity
      simp only [smul_sub,smul_neg,smul_add,smul_smul]
      rw [mul_comm ε l]
      abel
    rw [htEq]
  simp_rw [heq]
  let μ:Measure ℝ:=volume.restrict (Ioc 0 t)
  let D:ℝ×X d→ℝ:=fun p=>unitAvgDerivative g (c+p.1 • velocity w b ε p.2) r u
  have hD:Measurable D := by
    apply Continuous.measurable
    exact ((continuous_unitAvgDerivative hg r).comp
      (show Continuous (fun p:ℝ×X d=>c+p.1 • velocity w b ε p.2) by unfold velocity;fun_prop)).clm_apply continuous_const
  obtain ⟨C,hC,hCed⟩:=contDiff_derivative_bounded hg hS
  have hDb:∀p,‖D p‖≤ C*‖u‖:=fun p=>unitAvgDerivative_bound hg hC hCed _ u r
  have h1:Integrable (fun (_:ℝ)=>(1:ℝ)) μ:=integrableOn_const measure_Ioc_lt_top.ne
  have hi:=integrable_bounded_kernel_product (μ:=μ) (ν:=volume)
    h1 hf measurable_const hfm hD (mul_nonneg hC (norm_nonneg u)) hDb
  have hi' : Integrable (fun p:ℝ×X d=>f p.2*D p) (μ.prod volume) := by
    simpa only [one_mul] using hi
  change (∫ l,∫ z,f z*D (l,z) ∂volume ∂μ)=_
  rw [integral_integral_swap hi']
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  change (∫ l in Ioc 0 t, f z*unitAvgDerivative g (c+l • velocity w b ε z) r u ∂volume)=
      f z*intervalIntegral (fun l:ℝ=>unitAvgDerivative g (c+l • velocity w b ε z) r u) 0 t volume
  rw [intervalIntegral.integral_of_le ht,←integral_const_mul]

end
end R17

end

/-! ## R17.SweepMeasurability -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 800000
variable {d:ℕ}

theorem sweptKernel_measurable {f κ:X d→ℝ} (hf:Measurable f) (hκ:Measurable κ)
    (ε:ℝ) (v:X d) (t:ℝ) :
    Measurable (fun y:X d=>sweptKernel f κ ε v y t) := by
  let ν:Measure ℝ:=volume.restrict (Ioc 0 t)
  let F:X d×ℝ→ℝ:=fun p=>centerKernel f κ (ε*p.2) (p.1+p.2 • v)
  let M:X d×ℝ→ℝ×X d:=fun p=>(ε*p.2,p.1+p.2 • v)
  have hm : Continuous M := by dsimp [M];fun_prop
  have hF:Measurable F := (centerKernel_measurable_param hf hκ).comp hm.measurable
  have hsm : StronglyMeasurable F := hF.stronglyMeasurable
  have hInt : StronglyMeasurable (fun y:X d=>∫ l,F (y,l) ∂ν) :=
    hsm.integral_prod_right' (ν:=ν)
  exact hInt.measurable

variable [Nonempty (Fin d)]

theorem actualMovingTerm_measurable {f:X d→ℝ} (hf:Measurable f)
    (c w b:X d) (r ε t:ℝ) :
    Measurable (actualMovingTerm f c w b r ε t) := by
  unfold actualMovingTerm
  apply sweptKernel_measurable hf
  exact (ballDensity_measurable d r).comp (continuous_id.sub continuous_const).measurable

end
end R17

end

/-! ## R17.WeightedBump -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ}

def bumpNormConstant (d:ℕ) (ρ:ℝ):ℝ :=
  (∫ z:X d,rawBump ρ z ∂volume)⁻¹

lemma normalizedBump_uniform_lipschitz {ρ:ℝ} (hρ:0<ρ) :
    LipschitzWith ⟨bumpNormConstant d ρ,inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le⟩
      (normalizedBump (d:=d) ρ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |bumpNormConstant d ρ*rawBump ρ x-
    bumpNormConstant d ρ*rawBump ρ y|≤ bumpNormConstant d ρ*dist x y
  have hc : 0≤ bumpNormConstant d ρ := inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le
  rw [←mul_sub,abs_mul,abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.dist_eq] using (rawBump_lipschitz ρ).dist_le_mul x y)
    (inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le)

lemma normalizedBump_uniform_bound {ρ:ℝ} (hρ:0<ρ) (z:X d):
    ‖normalizedBump ρ z‖≤ bumpNormConstant d ρ*ρ := by
  change |bumpNormConstant d ρ*rawBump ρ z|≤_
  have hc : 0≤ bumpNormConstant d ρ:=inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le
  rw [abs_mul,abs_of_nonneg hc,abs_of_nonneg (show 0≤ rawBump ρ z from le_max_left _ _)]
  apply mul_le_mul_of_nonneg_left _ hc
  exact max_le hρ.le (by linarith [norm_nonneg z])

/-- Clipped velocity coefficient with an actual normalized tent density.
Clipping only outside the support preserves the exact product, while
proving true global compact support, boundedness, positivity and a
uniform Lipschitz constant. -/
def weightedBump (ρ M:ℝ) (A:X d→ℝ) (z:X d):ℝ :=
  normalizedBump ρ z*max 0 (min M (A z))

theorem weightedBump_properties {ρ:ℝ} (hρ:0<ρ) (M:ℝ≥0)
    {A:X d→ℝ} {K:ℝ≥0} (hA:LipschitzWith K A)
    (hAB:∀ z∈ball (0:X d) ρ,0≤ A z ∧ A z≤ M) :
    (∀ z,weightedBump ρ M A z=normalizedBump ρ z*A z) ∧
    HasCompactSupport (weightedBump ρ M A) ∧
    (Function.support (weightedBump ρ M A)⊆ball 0 ρ) ∧
    (∀ z,0≤ weightedBump ρ M A z) ∧
    Integrable (weightedBump ρ M A) volume ∧
    (∫ z,weightedBump ρ M A z ∂volume)≤ M ∧
    LipschitzWith
      (⟨bumpNormConstant d ρ*ρ,mul_nonneg (inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le) hρ.le⟩ *K+
        M*⟨bumpNormConstant d ρ,inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le⟩)
      (weightedBump ρ M A) := by
  let ψ:=normalizedBump (d:=d) ρ
  let B:X d→ℝ:=fun z=>max 0 (min (M:ℝ) (A z))
  have hp:=normalizedBump_properties (d:=d) hρ
  have hB0 (z:X d):0≤ B z:=le_max_left _ _
  have hB1 (z:X d):B z≤ M:=max_le M.coe_nonneg (min_le_left _ _)
  have hBlip : LipschitzWith K B := (hA.const_min _).const_max _
  have hN : ∀ z,0≤ weightedBump ρ M A z := fun z=>mul_nonneg (hp.1 z) (hB0 z)
  have hS : HasCompactSupport (weightedBump ρ M A) := hp.2.2.2.1.mul_right
  have hLip:=bounded_lipschitz_mul (F:=⟨bumpNormConstant d ρ*ρ,mul_nonneg (inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le) hρ.le⟩)
    (G:=M) (normalizedBump_uniform_lipschitz (d:=d) hρ)
    hBlip (normalizedBump_uniform_bound (d:=d) hρ)
    (fun z=>by rw [Real.norm_of_nonneg (hB0 z)];exact hB1 z)
  have hI:Integrable (weightedBump ρ M A) volume :=
    hLip.continuous.integrable_of_hasCompactSupport hS
  refine ⟨?_,hS,?_,hN,hI,?_,hLip⟩
  · intro z
    by_cases hz:z∈ball (0:X d) ρ
    · unfold weightedBump
      rw [min_eq_right (hAB z hz).2,max_eq_right (hAB z hz).1]
    · have hz':normalizedBump ρ z=0:=by
        by_contra hn
        exact hz (hp.2.2.2.2.1 hn)
      simp [weightedBump,hz']
  · intro z hz
    apply hp.2.2.2.2.1
    intro hz'
    exact hz (by simp [weightedBump,hz'])
  · have hmon := integral_mono hI (hp.2.1.mul_const (M:ℝ)) (fun z=>by
      change ψ z*B z≤ψ z*(M:ℝ)
      exact mul_le_mul_of_nonneg_left (hB1 z) (hp.1 z))
    rw [integral_mul_const,hp.2.2.1,one_mul] at hmon
    exact hmon

end
end R17

end

/-! ## R17.MovingTermBounds -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {d:ℕ} [Nonempty (Fin d)]

lemma ballDensity_bound_radius_one {r:ℝ} (hr:1≤ r)(y:X d):
    ‖ballDensity d r y‖≤(volume (ball (0:X d) 1)).toReal⁻¹ := by
  have H := (ballDensity_bound d r y).2
  refine H.trans ?_
  have hv : volume (ball (0:X d) 1)≤ volume (ball (0:X d) r) :=
    measure_mono (ball_subset_ball hr)
  exact inv_anti₀ (unitVolume_real_pos d) (ENNReal.toReal_mono measure_ball_lt_top.ne hv)

theorem actualMovingTerm_nonneg {f:X d→ℝ} (hf:∀z,0≤ f z)
    (c w b y:X d) (r ε t:ℝ):
    0≤ actualMovingTerm f c w b r ε t y := by
  unfold actualMovingTerm sweptKernel
  apply integral_nonneg
  intro l
  unfold centerKernel
  exact integral_nonneg (fun z=>mul_nonneg (hf z) (ballDensity_bound d r _).1)

/-- A single genuine spatial term has bounded size and a square-root
Hölder modulus with explicit, uniformly controllable constants. -/
theorem actualMovingTerm_uniform {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f)
    (R:ℝ) (hR:tsupport f⊆closedBall 0 R)
    (c w b:X d) {r ε t:ℝ} (hr:1≤ r) (he:0<ε) (ht:0≤ t) (ht1:t≤1)
    (hfn:∀z,0≤ f z) {M:ℝ} (hM:0≤ M) (hMass:(∫z,f z ∂volume)≤ M) :
    let B:ℝ:=(volume (ball (0:X d) 1)).toReal⁻¹
    (∀y:X d,0≤ actualMovingTerm f c w b r ε t y ∧
      actualMovingTerm f c w b r ε t y≤ B*M) ∧
    (∀y y':X d,|actualMovingTerm f c w b r ε t y-actualMovingTerm f c w b r ε t y'|≤
      B*translationConstant f K R*(1+ε⁻¹)*Real.sqrt (dist y y')) := by
  let B:ℝ:=(volume (ball (0:X d) 1)).toReal⁻¹
  let κ:X d→ℝ:=fun s=>ballDensity d r (s-c)
  have hB:0≤ B:=inv_nonneg.mpr ENNReal.toReal_nonneg
  have hκ:Measurable κ:=(ballDensity_measurable d r).comp (by fun_prop : Measurable (fun s:X d=>s-c))
  have hk:∀s,‖κ s‖≤ B:=fun s=>ballDensity_bound_radius_one hr (s-c)
  have hi:Integrable f volume:=hf.continuous.integrable_of_hasCompactSupport hS
  have hnorm : (∫z,‖f z‖ ∂volume)≤ M:=by
    simpa only [Real.norm_of_nonneg,hfn] using hMass
  change (∀y:X d,0≤ actualMovingTerm f c w b r ε t y ∧
      actualMovingTerm f c w b r ε t y≤ B*M) ∧ _
  constructor
  · intro y
    refine ⟨actualMovingTerm_nonneg hfn c w b y r ε t,?_⟩
    unfold actualMovingTerm sweptKernel
    have hI:=sweptKernel_integrable hi hf.continuous.measurable hκ hB hk ε (-w-ε • b) y t
    have hm := setIntegral_mono_on hI (integrableOn_const (C:=B*M) measure_Ioc_lt_top.ne)
      measurableSet_Ioc (fun l _ => (le_abs_self _).trans (
        (centerKernel_abs_le hi hκ hB hk (ε*l) _).trans (mul_le_mul_of_nonneg_left hnorm hB)))
    rw [setIntegral_const,Measure.real_def,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith:0≤ t-0),
      sub_zero,smul_eq_mul] at hm
    exact hm.trans (mul_le_of_le_one_left (mul_nonneg hB hM) ht1)
  · intro y y'
    have H:=sweptKernel_half_holder_explicit hf hS hκ hB hk he R hR
      (-w-ε • b) y' (y-y') ht ht1
    rw [show y'+(y-y')=y by abel,←dist_eq_norm] at H
    exact H

/-- The literal swept term lives in the bounded neighborhood of the
initial center. This is the support gate needed to use the local density
decompositions rather than a global signed input. -/
theorem actualMovingTerm_support {f:X d→ℝ}
    (c w b:X d) {ρ r t ε:ℝ} (hρ:0≤ρ) (hr:0≤ r) (ht:0≤ t) (he:0≤ε)
    (hS:Function.support f⊆closedBall (0:X d) ρ):
    Function.support (actualMovingTerm f c w b r ε t) ⊆
      closedBall c (r+t*(‖w‖+ε*(‖b‖+ρ))) := by
  intro y hy
  by_contra hy'
  have hfar : r+t*(‖w‖+ε*(‖b‖+ρ))<‖y-c‖ := by
    apply lt_of_not_ge
    intro H
    exact hy' (by simpa [mem_closedBall,dist_eq_norm] using H)
  have hz : (actualMovingTerm f c w b r ε t y)=0 := by
    unfold actualMovingTerm sweptKernel
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro l hl
    unfold centerKernel
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro z
    by_cases h:f z=0
    · simp [h]
    · have hnorm:‖z‖≤ρ:=by simpa using hS h
      have hl0:0≤ l:=hl.1.le
      have hv:‖velocity w b ε z‖≤‖w‖+ε*(‖b‖+ρ) := by
        unfold velocity
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul,Real.norm_of_nonneg he]
        have H:‖b-z‖≤‖b‖+ρ:=(norm_sub_le _ _).trans (add_le_add_right hnorm _)
        linarith [mul_le_mul_of_nonneg_left H he]
      have hEq:y+l • (-w-ε • b)+(ε*l) • z-c=y-(c+l • velocity w b ε z):=by
        unfold velocity
        simp only [smul_sub,smul_neg,smul_add,smul_smul]
        rw [mul_comm ε l]
        abel
      have hnot : (y+l • (-w-ε • b)+(ε*l) • z-c)∉ball (0:X d) r:=by
        rw [hEq,mem_ball,dist_zero_right]
        intro hh
        have htri : ‖y-c‖≤‖y-(c+l • velocity w b ε z)‖+‖l • velocity w b ε z‖ := by
          have H:=norm_add_le (y-(c+l • velocity w b ε z)) (l • velocity w b ε z)
          rw [show y-(c+l • velocity w b ε z)+l • velocity w b ε z=y-c by abel] at H
          exact H
        rw [norm_smul,Real.norm_of_nonneg hl0] at htri
        have hb1 := mul_le_mul_of_nonneg_left hv hl0
        have hb2 := mul_le_mul_of_nonneg_right hl.2
          (add_nonneg (norm_nonneg w) (mul_nonneg he (add_nonneg (norm_nonneg b) hρ)))
        linarith
      change f z*ballDensity d r (y+l • (-w-ε • b)+(ε*l) • z-c)=0
      rw [ballDensity,indicator_of_notMem hnot,mul_zero]
  exact hy hz

end
end R17

end

/-! ## R17.ConeFamily -/

@[expose] public section

namespace R17
open Finset Set Real
open scoped BigOperators ENNReal NNReal Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}

/-- A fixed finite index set carrying n and n±u_i. The two entries
with i=i0 have coefficient zero, so no change of dimension/cardinality
is hidden in the sum. -/
abbrev ConeIndex (d:ℕ):=Option (Fin d×Bool)

def coneVec (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d) :
    ConeIndex d→X d
  | none=>e i0
  | some (i,b)=>if b then e i0+e i else e i0-e i

def coneCoeff (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d) (v:X d):
    ConeIndex d→ℝ
  | none=>coeff0 e i0 v
  | some (i,b)=>if i=i0 then 0 else if b then coeffPlus e v i else coeffMinus e v i

theorem coneFamily_decomposition (e:OrthonormalBasis (Fin d) ℝ (X d))
    (i0:Fin d) (hd:2≤ d) (v:X d) :
    ∑ j:ConeIndex d,coneCoeff e i0 v j • coneVec e i0 j=v := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  have hzero :
      (coneCoeff e i0 v (some (i0,true)) • coneVec e i0 (some (i0,true))+
        coneCoeff e i0 v (some (i0,false)) • coneVec e i0 (some (i0,false)))=0 := by
    simp [coneCoeff,coneVec]
  rw [←sum_erase_add univ _ (mem_univ i0),hzero,add_zero]
  have hsum : (∑ i ∈ univ.erase i0,
      (coneCoeff e i0 v (some (i,true)) • coneVec e i0 (some (i,true))+
       coneCoeff e i0 v (some (i,false)) • coneVec e i0 (some (i,false)))) =
      ∑ i ∈ univ.erase i0,
        (coeffPlus e v i • (e i0+e i)+coeffMinus e v i • (e i0-e i)) := by
    apply sum_congr rfl
    intro i hi
    have hn:i≠i0:=(mem_erase.mp hi).1
    simp [coneCoeff,coneVec,hn]
  rw [hsum]
  exact direction_decomposition e i0 hd v

lemma unit_inner_affine_lipschitz (u:X d) (hu:‖u‖=1) (c s:ℝ) (hs:|s|≤1):
    LipschitzWith 1 (fun v:X d=>c+s*(@inner ℝ _ _ u v)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,NNReal.coe_one,one_mul,show c+s*(@inner ℝ _ _ u x) -
    (c+s*(@inner ℝ _ _ u y))=s*(@inner ℝ _ _ u (x-y)) by rw [inner_sub_right];ring,
    abs_mul]
  have h := abs_real_inner_le_norm u (x-y)
  rw [hu,one_mul] at h
  exact (mul_le_mul hs h (abs_nonneg _) zero_le_one).trans_eq
    (by rw [one_mul,dist_eq_norm])

theorem coneCoeff_lipschitz (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d)
    (j:ConeIndex d) : LipschitzWith 1 (fun v=>coneCoeff e i0 v j) := by
  rcases j with _|⟨i,b⟩
  · have h:=unit_inner_affine_lipschitz (e i0) (e.orthonormal.norm_eq_one i0) (-1/2) 1 (by norm_num)
    convert h using 1
    funext v
    simp only [coneCoeff,coeff0,one_mul];ring
  · by_cases hi:i=i0
    · apply LipschitzWith.of_dist_le_mul
      intro v v'
      simp [coneCoeff,hi,dist_nonneg]

    · cases b
      · have h:=unit_inner_affine_lipschitz (e i) (e.orthonormal.norm_eq_one i)
          (1/(4*((d:ℝ)-1))) (-1/2) (by rw [abs_of_nonpos (by norm_num : -(1:ℝ)/2≤0)];norm_num)
        convert h using 1
        funext v
        simp only [coneCoeff,hi,if_false,coeffMinus,Bool.false_eq_true]
        ring
      · have h:=unit_inner_affine_lipschitz (e i) (e.orthonormal.norm_eq_one i)
          (1/(4*((d:ℝ)-1))) (1/2) (by rw [abs_of_nonneg (by norm_num : 0≤(1:ℝ)/2)];norm_num)
        convert h using 1
        funext v
        simp only [coneCoeff,hi,if_false,coeffPlus,Bool.true_eq,ite_true]
        ring

/-- Uniform actual coefficient range for every direction in the finite
family, in the source cone. The upper bound 2 is convenient for the
fixed normalizing bump. -/
theorem coneCoeff_bound (e:OrthonormalBasis (Fin d) ℝ (X d))
    (i0:Fin d) (hd:2≤ d) {v:X d} (hclose:‖v-e i0‖≤3/(32*(d:ℝ)))
    (j:ConeIndex d):0≤ coneCoeff e i0 v j ∧ coneCoeff e i0 v j≤2 := by
  have hp:=direction_coefficients_nonneg e i0 hd hclose
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have h1:3/(32*(d:ℝ))≤1:=by
    apply (div_le_iff₀ (by positivity:0<32*(d:ℝ))).mpr
    linarith
  have hv:‖v‖≤2:=by
    have H:=norm_add_le (v-e i0) (e i0)
    rw [sub_add_cancel,e.orthonormal.norm_eq_one] at H
    linarith
  have hinner (i:Fin d):|@inner ℝ _ _ (e i) v|≤2:=by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [e.orthonormal.norm_eq_one,one_mul]
    exact hv
  have hc:1/(4*((d:ℝ)-1))≤1:=by
    apply (div_le_iff₀ (by linarith:0<4*((d:ℝ)-1)) ).mpr
    linarith
  rcases j with _|⟨i,b⟩
  · constructor
    · exact hp.1
    · change (@inner ℝ _ _ (e i0) v)-1/2≤2
      linarith only [(abs_le.mp (hinner i0)).2]
  · by_cases hi:i=i0
    · simp [coneCoeff,hi]
    · cases b
      · constructor
        · simpa only [coneCoeff,hi,if_false,Bool.false_eq_true] using (hp.2 i hi).2
        · change (if i=i0 then 0 else _)≤2
          rw [if_neg hi]
          change 1/(4*((d:ℝ)-1))-(@inner ℝ _ _ (e i) v)/2≤2
          linarith only [hc,(abs_le.mp (hinner i)).1]
      · constructor
        · simpa only [coneCoeff,hi,if_false,ite_true] using (hp.2 i hi).1
        · change (if i=i0 then 0 else _)≤2
          rw [if_neg hi]
          change 1/(4*((d:ℝ)-1))+(@inner ℝ _ _ (e i) v)/2≤2
          linarith only [hc,(abs_le.mp (hinner i)).2]

lemma velocity_lipschitz (w b:X d) (ε:ℝ≥0) :
    LipschitzWith ε (velocity w b ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm,show velocity w b ε x-velocity w b ε y=
      -(ε:ℝ) • (x-y) by unfold velocity;simp only [smul_sub,neg_smul];abel,
      norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg ε.coe_nonneg]

lemma velocity_cone_close (e:OrthonormalBasis (Fin d) ℝ (X d))
    (i0:Fin d) {w b z:X d} {ε A ρ:ℝ}
    (hw:‖w-e i0‖≤1/(16*(d:ℝ))) (hb:‖b‖≤ A) (hz:‖z‖≤ρ)
    (he:0≤ε) (hbudget:ε*(A+ρ)≤1/(32*(d:ℝ))) (hd:2≤ d):
    ‖velocity w b ε z-e i0‖≤3/(32*(d:ℝ)) := by
  rw [show velocity w b ε z-e i0=(w-e i0)+ε • (b-z) by unfold velocity;abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg he]
  have H:=mul_le_mul_of_nonneg_left
    ((norm_sub_le b z).trans (add_le_add hb hz)) he
  have hE:1/(16*(d:ℝ))+1/(32*(d:ℝ))=3/(32*(d:ℝ)):=by
    have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
    field_simp [show (d:ℝ)≠0 by linarith] <;> ring
  linarith

/-- For each unit normal there exists an actual orthonormal basis with
that vector first. The singleton orthonormal frame is extended in the
literal finite-dimensional Euclidean space. -/
theorem orthonormalBasis_first {d:ℕ} (i0:Fin d) (n:X d) (hn:‖n‖=1):
    ∃ e:OrthonormalBasis (Fin d) ℝ (X d),e i0=n := by
  let v:Fin d→X d := fun _=>n
  have h : Orthonormal ℝ (({i0}:Set (Fin d)).restrict v) := by
    refine ⟨fun i=>hn,?_⟩
    intro i j hij
    exfalso
    apply hij
    apply Subtype.ext
    exact (mem_singleton_iff.mp i.2).trans (mem_singleton_iff.mp j.2).symm
  obtain ⟨e,he⟩:=h.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin,Fintype.card_fin])
  exact ⟨e,he i0 (mem_singleton i0)⟩

end
end R17

end

/-! ## R17.BandSweepDecomposition -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ} [Nonempty (Fin d)]

lemma weighted_direction_interval_integrable {g f:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) (hf:Integrable f volume) (hfm:Measurable f)
    (c w b u:X d) (r ε:ℝ) {t:ℝ} (ht:0≤ t):
    Integrable (fun z=>f z*intervalIntegral (fun l:ℝ=>unitAvgDerivative g
      (c+l • velocity w b ε z) r u) 0 t volume) volume := by
  let μ:Measure ℝ:=volume.restrict (Ioc 0 t)
  let D:X d×ℝ→ℝ:=fun p=>unitAvgDerivative g
    (c+p.2 • velocity w b ε p.1) r u
  have hD:Measurable D := by
    apply Continuous.measurable
    exact ((continuous_unitAvgDerivative hg r).comp
      (show Continuous (fun p:X d×ℝ=>c+p.2 • velocity w b ε p.1) by unfold velocity;fun_prop)).clm_apply continuous_const
  obtain ⟨C,hC,hCed⟩:=contDiff_derivative_bounded hg hS
  have hDb:∀p,‖D p‖≤ C*‖u‖:=fun p=>unitAvgDerivative_bound hg hC hCed _ u r
  have h1:Integrable (fun (_:ℝ)=>(1:ℝ)) μ:=integrableOn_const measure_Ioc_lt_top.ne
  have hi:=integrable_bounded_kernel_product (μ:=volume) (ν:=μ)
    hf h1 hfm measurable_const hD (mul_nonneg hC (norm_nonneg u)) hDb
  have hi' : Integrable (fun p:X d×ℝ=>f p.1*D p) (volume.prod μ) := by
    simpa only [mul_one] using hi
  have H:=hi'.integral_prod_left
  have he : (fun z=>∫ l,f z*D (z,l) ∂μ) =
      fun z=>f z*intervalIntegral (fun l:ℝ=>unitAvgDerivative g (c+l • velocity w b ε z) r u) 0 t volume := by
    funext z
    rw [integral_const_mul,intervalIntegral.integral_of_le ht]
  rw [he] at H
  exact H

/-- Actual moving-center derivative expanded over a finite family of
directional terms, paired with their true swept kernels. The geometric
direction representation on the support is the only input, and no
estimate on the original maximal gradient is assumed. -/
theorem band_move_swept_decomposition {ι:Type*} [Fintype ι]
    {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hS:HasCompactSupport g)
    {J:Set ℝ} (hJ:IsCompact J) {α r ε t ρ:ℝ}
    (hr:0< r) (hrJ:r∈J) (ht:0≤ t) (he:0≤ε) (hle:t*ε≤ r)
    {x b w:X d} (hb:‖b‖≤α) (hρ:0<ρ) (hρα:ρ≤α)
    (hm:signedBand J α g x=unitAvg g (x-r • b) r)
    (u:ι→X d) (A f:ι→X d→ℝ)
    (hrep:∀ z∈ball (0:X d) ρ, velocity w b ε z=∑ i,A i z • u i)
    (hf:∀i,Integrable (f i) volume) (hfm:∀i,Measurable (f i))
    (hf_eq:∀i z,f i z=normalizedBump ρ z*A i z) :
    (∑ i,∫ y, fderiv ℝ g y (u i)*actualMovingTerm (f i) (x-r • b) w b r ε t y ∂volume)≤
      signedBand J α g (x+t • w)-signedBand J α g x := by
  let c:=x-r • b
  let μ:Measure ℝ:=volume.restrict (Ioc 0 t)
  let D:X d→ℝ→(X d→L[ℝ]ℝ):=fun z l=>unitAvgDerivative g (c+l • velocity w b ε z) r
  have hband:=band_move_bump hg hS hJ hr hrJ ht he hle hb hρ hρα (w:=w) hm
  have hψ:=normalizedBump_properties (d:=d) hρ
  have hFi (i:ι) : Integrable (fun z=>f i z*
      intervalIntegral (fun l:ℝ=>D z l (u i)) 0 t volume) volume :=
    weighted_direction_interval_integrable hg hS (hf i) (hfm i) c w b (u i) r ε ht
  have hEq : (fun z=>normalizedBump ρ z*intervalIntegral (fun l:ℝ=>D z l (velocity w b ε z)) 0 t volume)=
      (fun z=>∑ i,f i z*intervalIntegral (fun l:ℝ=>D z l (u i)) 0 t volume) := by
    funext z
    by_cases hz:normalizedBump ρ z=0
    · simp [hf_eq,hz]
    · have hz' := hψ.2.2.2.2.1 hz
      have hrp := hrep z hz'
      have hI (i:ι):Integrable (fun l:ℝ=>D z l (u i)) μ := by
        have hc : Continuous (fun l:ℝ=>D z l (u i)) :=
          ((continuous_unitAvgDerivative hg r).comp (show Continuous
            (fun l:ℝ=>c+l • velocity w b ε z) by fun_prop)).clm_apply continuous_const
        exact (hc.continuousOn.integrableOn_compact (isCompact_Icc (a:=(0:ℝ)) (b:=t))).mono_set Set.Ioc_subset_Icc_self
      have hDrep : (fun l:ℝ=>D z l (velocity w b ε z)) =
          (fun l:ℝ=>∑ i,A i z*D z l (u i)) := by
        funext l
        rw [hrp,map_sum]
        apply sum_congr rfl
        intro i hi
        rw [map_smul,smul_eq_mul]
      rw [hDrep,intervalIntegral.integral_of_le ht,integral_finsetSum _ (fun i _=>(hI i).const_mul (A i z)),
        mul_sum]
      simp_rw [integral_const_mul,hf_eq,intervalIntegral.integral_of_le ht,mul_assoc]
      rfl
  have hPair : (∑ i,∫ y, fderiv ℝ g y (u i)*actualMovingTerm (f i) (x-r • b) w b r ε t y ∂volume) =
      ∑ i,∫ z,f i z*intervalIntegral (fun l:ℝ=>D z l (u i)) 0 t volume ∂volume := by
    apply sum_congr rfl
    intro i hi
    exact actualMovingTerm_pair hg hS (hf i) (hfm i) c w b (u i) hr ht
  rw [hPair]
  have hsumSwap := integral_finsetSum (s:=(univ:Finset ι)) (fun i _=>hFi i)
  change (∑ i,∫ z,f i z*intervalIntegral (fun l:ℝ=>D z l (u i)) 0 t volume ∂volume)≤_
  rw [←hsumSwap,←hEq]
  exact hband

end
end R17

end

/-! ## R17.PointwiseDrop -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 4000000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Source §3 moving-center drop theorem for the genuine continuum-centre
Euclidean-ball band at scale one. All coefficients, probability weights,
swept kernels, support, uniformity and cancellation have actual definitions.
The supplied local directional signed-density decomposition is the explicit
mathematical hypothesis of the original single-scale lemma. The constant
is uniform in g, the chosen maximizing center/radius, x,w,t, and errors. -/
theorem actual_band_drop_uniform (hd:2≤ d) {α A ρ ε D:ℝ}
    (hα:0<α) (hαA:α≤ A) (hρ:0<ρ) (hρα:ρ≤α)
    (he:0<ε) (he1:ε≤1) (hbudget:ε*(A+ρ)≤1/(32*(d:ℝ)))
    (hD:0≤ D) :
    ∃ C:ℝ,0≤ C ∧ ∀ {ι:Type} [Fintype ι]
      (g:X d→ℝ) (hg:ContDiff ℝ 1 g) (hgS:HasCompactSupport g)
      (J:Set ℝ) (hJ:IsCompact J) (hJn:J.Nonempty) (hJsub:J⊆Set.Icc 1 2)
      (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d)
      (x w:X d) (hw:‖w‖=1) (hwclose:‖w-e i0‖≤1/(16*(d:ℝ)))
      (t:ℝ) (ht:0≤ t) (ht1:t≤1)
      (σ:ConeIndex d→X d→ℝ) (β:ConeIndex d→ι→X d→ℝ)
      (E:∀j i,DensityError (β j i) D)
      (hσn:∀j y,0≤σ j y) (hσI:∀j,Integrable (σ j) volume)
      (hdecomp:∀j,∀y∈closedBall x (2*A+4),
        fderiv ℝ g y (coneVec e i0 j)=σ j y+∑i,β j i y),
      signedBand J α g x-signedBand J α g (x+t • w)≤
        C*∑ j,∑ i,errorCost (E j i) := by
  let B:ℝ:=(volume (ball (0:X d) 1)).toReal⁻¹
  let Cp:ℝ:=bumpNormConstant d ρ
  have hCp : 0≤ Cp:=inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le
  let Kp:ℝ≥0:=⟨Cp,hCp⟩
  let Kb:ℝ≥0:=⟨Cp*ρ,mul_nonneg hCp hρ.le⟩
  let eN:ℝ≥0:=⟨ε,he.le⟩
  let K:ℝ≥0:=Kb*eN+2*Kp
  let C0:ℝ:=max ((volume (closedBall (0:X d) (ρ+1))).toReal*(K:ℝ)) 4
  let L:ℝ:= B*C0*(1+ε⁻¹)
  let C:ℝ:=max (B*2) (L*Real.sqrt D)
  have hB:0≤ B:=inv_nonneg.mpr ENNReal.toReal_nonneg
  have hC0:0≤ C0:=(show (0:ℝ)≤4 by norm_num).trans (le_max_right _ _)
  have hL:0≤ L:=mul_nonneg (mul_nonneg hB hC0) (by positivity)
  have hC:0≤ C:=(mul_nonneg hB (by norm_num)).trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro ι inst g hg hgS J hJ hJn hJsub e i0 x w hw hwclose t ht ht1 σ β E hσn hσI hdecomp
  have hA:0≤ A:=hα.le.trans hαA
  obtain ⟨par,hpar,hm⟩:=band_exists_maximizer g hg.continuous hJ hJn hα.le x
  let r:=par.1
  let b:=par.2
  let c:=x-r • b
  have hr1:1≤ r:=(hJsub hpar.1).1
  have hr2:r≤2:=(hJsub hpar.1).2
  have hr:0< r:=one_pos.trans_le hr1
  have hb:‖b‖≤α:=by simpa using hpar.2
  have hle:t*ε≤ r:=((mul_le_mul ht1 he1 he.le zero_le_one).trans_eq (by norm_num)).trans hr1
  let co:ConeIndex d→X d→ℝ:=fun j z=>coneCoeff e i0 (velocity w b ε z) j
  let f:ConeIndex d→X d→ℝ:=fun j=>weightedBump ρ 2 (co j)
  have hClip (j:ConeIndex d):LipschitzWith eN (co j):=by
    have H:=(coneCoeff_lipschitz e i0 j).comp (velocity_lipschitz w b eN)
    have hE : (eN : ℝ)=ε := rfl
    simpa only [one_mul, Function.comp_def, co, hE] using H
  have hCOb (j:ConeIndex d) (z:X d) (hz:z∈ball (0:X d) ρ):0≤ co j z ∧ co j z≤(2:ℝ≥0) := by
    have hzn:‖z‖≤ρ:=(show ‖z‖<ρ by simpa using hz).le
    exact coneCoeff_bound e i0 hd (velocity_cone_close e i0 hwclose (hb.trans hαA)
      hzn he.le hbudget hd) j
  have hp (j:ConeIndex d):=
    weightedBump_properties hρ (2:ℝ≥0) (hClip j) (hCOb j)
  let u:=coneVec e i0
  have hrep:∀z∈ball (0:X d) ρ,velocity w b ε z=∑ j,co j z • u j:=fun z _=>
    (coneFamily_decomposition e i0 hd (velocity w b ε z)).symm
  have hS (j:ConeIndex d):HasCompactSupport (f j):=(hp j).2.1
  have hfs (j:ConeIndex d):Function.support (f j)⊆ball (0:X d) ρ:=(hp j).2.2.1
  have hts (j:ConeIndex d):tsupport (f j)⊆closedBall (0:X d) ρ:=
    closure_minimal ((hfs j).trans ball_subset_closedBall) isClosed_closedBall
  have hfn (j:ConeIndex d):∀z,0≤ f j z:=(hp j).2.2.2.1
  have hfi (j:ConeIndex d):Integrable (f j) volume:=(hp j).2.2.2.2.1
  have hfmass (j:ConeIndex d):(∫z,f j z ∂volume)≤2:=(hp j).2.2.2.2.2.1
  have hfl (j:ConeIndex d):LipschitzWith K (f j):=(hp j).2.2.2.2.2.2
  have hfm (j:ConeIndex d):Measurable (f j):=(hfl j).continuous.measurable
  have hCT (j:ConeIndex d):translationConstant (f j) K ρ≤ C0:=by
    unfold translationConstant C0
    apply max_le (le_max_left _ _)
    have hEq : (∫z,|f j z| ∂volume)=∫z,f j z ∂volume :=
      integral_congr_ae (Eventually.of_forall fun z=>abs_of_nonneg (hfn j z))
    rw [hEq]
    exact (show 2*(∫ z,f j z ∂volume)≤4 by linarith [hfmass j]).trans (le_max_right _ _)
  let T:ConeIndex d→X d→ℝ:=fun j=>actualMovingTerm (f j) c w b r ε t
  have hTprops (j:ConeIndex d) :=
    actualMovingTerm_uniform (hfl j) (hS j) ρ (hts j) c w b hr1 he ht ht1
      (hfn j) (by norm_num :0≤(2:ℝ)) (hfmass j)
  have hTn (j:ConeIndex d):∀y,0≤ T j y:=fun y=>((hTprops j).1 y).1
  have hTb (j:ConeIndex d):∀y,|T j y|≤ B*2:=fun y=>by
    rw [abs_of_nonneg (hTn j y)]
    exact ((hTprops j).1 y).2
  have hTh (j:ConeIndex d):∀y y',|T j y-T j y'|≤ L*Real.sqrt (dist y y'):=by
    intro y y'
    refine ((hTprops j).2 y y').trans ?_
    dsimp [L]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCT j) hB) (by positivity))
      (Real.sqrt_nonneg _)
  have hTs (j:ConeIndex d):Function.support (T j)⊆closedBall x (2*A+4):=by
    have H:=actualMovingTerm_support c w b hρ.le hr.le ht he.le
      ((hfs j).trans ball_subset_closedBall)
    intro y hy
    have h1 := H hy
    have hdist:dist y c≤ r+t*(‖w‖+ε*(‖b‖+ρ)):=h1
    have hc:dist c x≤2*A:=by
      rw [dist_eq_norm,show c-x=-(r • b) by dsimp [c];abel,norm_neg,norm_smul,Real.norm_of_nonneg hr.le]
      exact mul_le_mul hr2 (hb.trans hαA) (norm_nonneg _) (by norm_num)
    have hbudget':ε*(‖b‖+ρ)≤1:=by
      have hh := (mul_le_mul_of_nonneg_left (add_le_add_left (hb.trans hαA) _) he.le).trans hbudget
      have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
      have hh' : 1/(32*(d:ℝ))≤1:=by apply (div_le_iff₀ (by positivity)).mpr;linarith
      exact hh.trans hh'
    have hvel:‖w‖+ε*(‖b‖+ρ)≤2:=by rw [hw];linarith
    have hmul := mul_le_mul ht1 hvel
      (add_nonneg (norm_nonneg _) (mul_nonneg he.le (add_nonneg (norm_nonneg _) hρ.le)))
      (by norm_num :0≤(1:ℝ))
    change dist y x≤2*A+4
    linarith [dist_triangle y c x]
  have hpair (j:ConeIndex d):
      -(C*∑ i,errorCost (E j i))≤∫ y,fderiv ℝ g y (u j)*T j y ∂volume :=
    local_density_error_lower (β j) (E j) hD hL (mul_nonneg hB (by norm_num))
      (actualMovingTerm_measurable (hfm j) c w b r ε t)
      (hTb j) (hTh j) (hTn j) (hσn j) (hσI j) (hTs j) (hdecomp j)
  have hSum:=sum_le_sum (s:=(univ:Finset (ConeIndex d))) (fun j _=>hpair j)
  rw [sum_neg_distrib,←mul_sum] at hSum
  have hm' : signedBand J α g x=unitAvg g c r:=hm
  have hMove:=band_move_swept_decomposition hg hgS hJ hr hpar.1 ht he.le hle hb hρ hρα
    (w:=w) hm' u co f hrep hfi hfm (fun j z=>(hp j).1 z)
  linarith

end
end R17

end

/-! ## R17.UniformDrop -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 4000000
variable {d:ℕ} [Nonempty (Fin d)]
/-- Uniform version of the actual moving-center pointwise drop, across
all apertures in a fixed compact positive interval [a,A]. The explicit
kernel support and normalization constant depend only on a,A,ρ,ε,D,d. -/
theorem actual_band_drop_uniform_aperture (hd:2≤ d) {a A ρ ε D:ℝ}
    (ha:0< a) (haA:a≤ A) (hρ:0<ρ) (hρa:ρ≤ a)
    (he:0<ε) (he1:ε≤1) (hbudget:ε*(A+ρ)≤1/(32*(d:ℝ)))
    (hD:0≤ D) :
    ∃ C:ℝ,0≤ C ∧ ∀ {ι:Type} [Fintype ι]
      (α:ℝ) (hαl:a≤α) (hαA:α≤ A) (g:X d→ℝ) (hg:ContDiff ℝ 1 g) (hgS:HasCompactSupport g)
      (J:Set ℝ) (hJ:IsCompact J) (hJn:J.Nonempty) (hJsub:J⊆Set.Icc 1 2)
      (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d)
      (x w:X d) (hw:‖w‖=1) (hwclose:‖w-e i0‖≤1/(16*(d:ℝ)))
      (t:ℝ) (ht:0≤ t) (ht1:t≤1)
      (σ:ConeIndex d→X d→ℝ) (β:ConeIndex d→ι→X d→ℝ)
      (E:∀j i,DensityError (β j i) D)
      (hσn:∀j y,0≤σ j y) (hσI:∀j,Integrable (σ j) volume)
      (hdecomp:∀j,∀y∈closedBall x (2*A+4),
        fderiv ℝ g y (coneVec e i0 j)=σ j y+∑i,β j i y),
      signedBand J α g x-signedBand J α g (x+t • w)≤
        C*∑ j,∑ i,errorCost (E j i) := by
  let B:ℝ:=(volume (ball (0:X d) 1)).toReal⁻¹
  let Cp:ℝ:=bumpNormConstant d ρ
  have hCp : 0≤ Cp:=inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le
  let Kp:ℝ≥0:=⟨Cp,hCp⟩
  let Kb:ℝ≥0:=⟨Cp*ρ,mul_nonneg hCp hρ.le⟩
  let eN:ℝ≥0:=⟨ε,he.le⟩
  let K:ℝ≥0:=Kb*eN+2*Kp
  let C0:ℝ:=max ((volume (closedBall (0:X d) (ρ+1))).toReal*(K:ℝ)) 4
  let L:ℝ:= B*C0*(1+ε⁻¹)
  let C:ℝ:=max (B*2) (L*Real.sqrt D)
  have hB:0≤ B:=inv_nonneg.mpr ENNReal.toReal_nonneg
  have hC0:0≤ C0:=(show (0:ℝ)≤4 by norm_num).trans (le_max_right _ _)
  have hL:0≤ L:=mul_nonneg (mul_nonneg hB hC0) (by positivity)
  have hC:0≤ C:=(mul_nonneg hB (by norm_num)).trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro ι inst α hαl hαA g hg hgS J hJ hJn hJsub e i0 x w hw hwclose t ht ht1 σ β E hσn hσI hdecomp
  have hα:0<α:=ha.trans_le hαl
  have hρα:ρ≤α:=hρa.trans hαl
  have hA:0≤ A:=ha.le.trans haA
  obtain ⟨par,hpar,hm⟩:=band_exists_maximizer g hg.continuous hJ hJn hα.le x
  let r:=par.1
  let b:=par.2
  let c:=x-r • b
  have hr1:1≤ r:=(hJsub hpar.1).1
  have hr2:r≤2:=(hJsub hpar.1).2
  have hr:0< r:=one_pos.trans_le hr1
  have hb:‖b‖≤α:=by simpa using hpar.2
  have hle:t*ε≤ r:=((mul_le_mul ht1 he1 he.le zero_le_one).trans_eq (by norm_num)).trans hr1
  let co:ConeIndex d→X d→ℝ:=fun j z=>coneCoeff e i0 (velocity w b ε z) j
  let f:ConeIndex d→X d→ℝ:=fun j=>weightedBump ρ 2 (co j)
  have hClip (j:ConeIndex d):LipschitzWith eN (co j):=by
    have H:=(coneCoeff_lipschitz e i0 j).comp (velocity_lipschitz w b eN)
    have hE : (eN : ℝ)=ε := rfl
    simpa only [one_mul, Function.comp_def, co, hE] using H
  have hCOb (j:ConeIndex d) (z:X d) (hz:z∈ball (0:X d) ρ):0≤ co j z ∧ co j z≤(2:ℝ≥0) := by
    have hzn:‖z‖≤ρ:=(show ‖z‖<ρ by simpa using hz).le
    exact coneCoeff_bound e i0 hd (velocity_cone_close e i0 hwclose (hb.trans hαA)
      hzn he.le hbudget hd) j
  have hp (j:ConeIndex d):=
    weightedBump_properties hρ (2:ℝ≥0) (hClip j) (hCOb j)
  let u:=coneVec e i0
  have hrep:∀z∈ball (0:X d) ρ,velocity w b ε z=∑ j,co j z • u j:=fun z _=>
    (coneFamily_decomposition e i0 hd (velocity w b ε z)).symm
  have hS (j:ConeIndex d):HasCompactSupport (f j):=(hp j).2.1
  have hfs (j:ConeIndex d):Function.support (f j)⊆ball (0:X d) ρ:=(hp j).2.2.1
  have hts (j:ConeIndex d):tsupport (f j)⊆closedBall (0:X d) ρ:=
    closure_minimal ((hfs j).trans ball_subset_closedBall) isClosed_closedBall
  have hfn (j:ConeIndex d):∀z,0≤ f j z:=(hp j).2.2.2.1
  have hfi (j:ConeIndex d):Integrable (f j) volume:=(hp j).2.2.2.2.1
  have hfmass (j:ConeIndex d):(∫z,f j z ∂volume)≤2:=(hp j).2.2.2.2.2.1
  have hfl (j:ConeIndex d):LipschitzWith K (f j):=(hp j).2.2.2.2.2.2
  have hfm (j:ConeIndex d):Measurable (f j):=(hfl j).continuous.measurable
  have hCT (j:ConeIndex d):translationConstant (f j) K ρ≤ C0:=by
    unfold translationConstant C0
    apply max_le (le_max_left _ _)
    have hEq : (∫z,|f j z| ∂volume)=∫z,f j z ∂volume :=
      integral_congr_ae (Eventually.of_forall fun z=>abs_of_nonneg (hfn j z))
    rw [hEq]
    exact (show 2*(∫ z,f j z ∂volume)≤4 by linarith [hfmass j]).trans (le_max_right _ _)
  let T:ConeIndex d→X d→ℝ:=fun j=>actualMovingTerm (f j) c w b r ε t
  have hTprops (j:ConeIndex d) :=
    actualMovingTerm_uniform (hfl j) (hS j) ρ (hts j) c w b hr1 he ht ht1
      (hfn j) (by norm_num :0≤(2:ℝ)) (hfmass j)
  have hTn (j:ConeIndex d):∀y,0≤ T j y:=fun y=>((hTprops j).1 y).1
  have hTb (j:ConeIndex d):∀y,|T j y|≤ B*2:=fun y=>by
    rw [abs_of_nonneg (hTn j y)]
    exact ((hTprops j).1 y).2
  have hTh (j:ConeIndex d):∀y y',|T j y-T j y'|≤ L*Real.sqrt (dist y y'):=by
    intro y y'
    refine ((hTprops j).2 y y').trans ?_
    dsimp [L]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCT j) hB) (by positivity))
      (Real.sqrt_nonneg _)
  have hTs (j:ConeIndex d):Function.support (T j)⊆closedBall x (2*A+4):=by
    have H:=actualMovingTerm_support c w b hρ.le hr.le ht he.le
      ((hfs j).trans ball_subset_closedBall)
    intro y hy
    have h1 := H hy
    have hdist:dist y c≤ r+t*(‖w‖+ε*(‖b‖+ρ)):=h1
    have hc:dist c x≤2*A:=by
      rw [dist_eq_norm,show c-x=-(r • b) by dsimp [c];abel,norm_neg,norm_smul,Real.norm_of_nonneg hr.le]
      exact mul_le_mul hr2 (hb.trans hαA) (norm_nonneg _) (by norm_num)
    have hbudget':ε*(‖b‖+ρ)≤1:=by
      have hh := (mul_le_mul_of_nonneg_left (add_le_add_left (hb.trans hαA) _) he.le).trans hbudget
      have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
      have hh' : 1/(32*(d:ℝ))≤1:=by apply (div_le_iff₀ (by positivity)).mpr;linarith
      exact hh.trans hh'
    have hvel:‖w‖+ε*(‖b‖+ρ)≤2:=by rw [hw];linarith
    have hmul := mul_le_mul ht1 hvel
      (add_nonneg (norm_nonneg _) (mul_nonneg he.le (add_nonneg (norm_nonneg _) hρ.le)))
      (by norm_num :0≤(1:ℝ))
    change dist y x≤2*A+4
    linarith [dist_triangle y c x]
  have hpair (j:ConeIndex d):
      -(C*∑ i,errorCost (E j i))≤∫ y,fderiv ℝ g y (u j)*T j y ∂volume :=
    local_density_error_lower (β j) (E j) hD hL (mul_nonneg hB (by norm_num))
      (actualMovingTerm_measurable (hfm j) c w b r ε t)
      (hTb j) (hTh j) (hTn j) (hσn j) (hσI j) (hTs j) (hdecomp j)
  have hSum:=sum_le_sum (s:=(univ:Finset (ConeIndex d))) (fun j _=>hpair j)
  rw [sum_neg_distrib,←mul_sum] at hSum
  have hm' : signedBand J α g x=unitAvg g c r:=hm
  have hMove:=band_move_swept_decomposition hg hgS hJ hr hpar.1 ht he.le hle hb hρ hρα
    (w:=w) hm' u co f hrep hfi hfm (fun j z=>(hp j).1 z)
  linarith

end
end R17

end

