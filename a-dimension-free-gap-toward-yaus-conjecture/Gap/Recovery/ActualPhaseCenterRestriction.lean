module
public import Gap.Recovery.ActualPhaseCenterVariance
public import Gap.Recovery.ActualPhaseMarkerRoot
public import Gap.Geometry.CommonAngleTail

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison Transfer
open scoped ENNReal ContDiff NNReal InnerProductSpace Topology
set_option maxHeartbeats 3000000

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}
  {hn : 0<n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A}
  {s T : ℝ} {ι : Type*}

/-- The actual square band bump in P25, exactly one on all of P14,
zero outside the actual larger common scale band. -/
def actualPhaseCenterBump (X : CommonPhysicalSources hn p h s ι) (t : ℝ) (x : Amb n) : ℝ :=
  (phasePlateauRoot (1/256) (1/8) 16 64 (X.scale t x/s))^2

theorem actualPhaseCenterBump_bounds (X : CommonPhysicalSources hn p h s ι) (t : ℝ) (x : Amb n) :
    actualPhaseCenterBump X t x ∈ Icc (0:ℝ) 1 := by
  have ha := phasePlateauRoot_between (1/256) (1/8) 16 64 (X.scale t x/s)
  unfold actualPhaseCenterBump
  exact ⟨sq_nonneg _, (pow_le_pow_left₀ ha.1 ha.2 2).trans_eq (by norm_num)⟩

theorem actualPhaseCenterBump_measurable (X : CommonPhysicalSources hn p h s ι) (hs : 0≤s) :
    Measurable (Function.uncurry (actualPhaseCenterBump X)) :=
  ((phasePlateauRoot_smooth (1/256) (1/8) 16 64).continuous.measurable.comp
    ((X.scale_joint_measurable hs).div_const s)).pow_const 2

theorem actualPhaseCenterBump_one (X : CommonPhysicalSources hn p h s ι) (hs : 0<s)
    (t : ℝ) {x : Amb n} (hx : x∈centralBand (1/8) 16 s X.scale t) :
    actualPhaseCenterBump X t x=1 := by
  have hlo : (1/8:ℝ)≤X.scale t x/s := (le_div_iff₀ hs).mpr hx.1
  have hhi : X.scale t x/s≤16 := (div_le_iff₀ hs).mpr hx.2
  unfold actualPhaseCenterBump phasePlateauRoot
  rw [risingCutoff_one (by norm_num : (1/256:ℝ)<1/8) hlo,
    risingCutoff_zero (by norm_num : (16:ℝ)<64) hhi]
  norm_num

theorem actualPhaseCenterBump_vanish (X : CommonPhysicalSources hn p h s ι)
    (hs : 0<s) (t : ℝ) {x : Amb n} (hnot : x ∉ centralBand (1/256) 64 s X.scale t) :
    actualPhaseCenterBump X t x=0 := by
  change ¬((1/256:ℝ)*s≤X.scale t x ∧ X.scale t x≤64*s) at hnot
  rw [not_and_or,not_le,not_le] at hnot
  rcases hnot with hnot|hnot
  · have hx₀ := (div_lt_iff₀ hs).2 hnot
    unfold actualPhaseCenterBump phasePlateauRoot
    rw [risingCutoff_zero (by norm_num : (1/256:ℝ)<1/8) hx₀.le,zero_mul,zero_pow (by decide)]
  · have hx₀ := (lt_div_iff₀ hs).2 hnot
    unfold actualPhaseCenterBump phasePlateauRoot
    rw [risingCutoff_one (by norm_num : (16:ℝ)<64) hx₀.le,sub_self,mul_zero,zero_pow (by decide)]

set_option diagnostics true in
set_option maxHeartbeats 500000 in
theorem actualPhaseCenterBump_mask_at (X : CommonPhysicalSources hn p h s ι)
    (hs : 0<s) (t : ℝ) :
    MaskAt (centralBand (1/256) 64 s X.scale t) 1 (actualPhaseCenterBump X t) := by
  have hm : Measurable (actualPhaseCenterBump X t) :=
    slice_measurable (actualPhaseCenterBump_measurable X hs.le) t
  refine ⟨zero_le_one,hm,fun x _=>(actualPhaseCenterBump_bounds X t x).1,
    fun x _=>(actualPhaseCenterBump_bounds X t x).2,?_⟩
  intro x hx hnot
  exact actualPhaseCenterBump_vanish X hs t hnot

theorem actualPhaseCenterBump_mask (X : CommonPhysicalSources hn p h s ι)
    (B : Transport.Range X (1/256) 64 T) :
    CommonMask X (1/256) 64 T 1 (actualPhaseCenterBump X) where
  hs := B.hs
  hc := B.hc
  hcc := B.hcc
  hT := B.hT
  hTU := B.hU
  small := B.small
  meas := actualPhaseCenterBump_measurable X B.hs.le
  mask t _ := actualPhaseCenterBump_mask_at X B.hs t

def actualPhaseRestrictedWeight (X : CommonPhysicalSources hn p h s ι) (W : Amb n→ℝ) :
    ℝ→Amb n→ℝ := fun t=>W*actualPhaseCenterBump X t

theorem actualPhaseRestrictedWeight_measurable (X : CommonPhysicalSources hn p h s ι)
    (hs : 0≤s) {W : Amb n→ℝ} (hW : Charge W) :
    Measurable (Function.uncurry (actualPhaseRestrictedWeight X W)) :=
  (hW.meas.comp measurable_snd).mul (actualPhaseCenterBump_measurable X hs)

/-- The true restricted self-angle is no larger than the mixed angle
against its original common density, without any comparison of signed
kernels. -/
theorem actual_center_self_angle_le_mixed
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {W G : Amb n→ℝ} (hW : Charge W) (hG : Charge G)
    (hGW : ∀ x,‖x‖=Real.sqrt n→G x≤W x) (l : ℝ) :
    ENNReal.ofReal (RoundNormal.angularI n hn ρ A l (G∘radial n) (G∘radial n))≤
      ENNReal.ofReal (RoundNormal.angularI n hn ρ A l (G∘radial n) (W∘radial n)) := by
  have hr := rho_charge p h
  have hR := hr.mul hG
  have hV := hr.mul hW
  have hObs := tangent_obs hn h
  rw [← (actual_pair hn p h l hG hG).1,← (actual_pair hn p h l hG hW).1,
    pair_comm hn l hR hV hObs]
  unfold Comparison.pair
  apply lintegral_mono_ae
  filter_upwards [round_support n] with x hx
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (hGW x hx) (hr.pos x hx)

end YauGap.Recovery
