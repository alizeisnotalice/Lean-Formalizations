module
public import Gap.Recovery.ActualM22ScaledJet
public import Gap.Recovery.ActualPhaseP31FixedAngleComparison

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ContDiff ENNReal Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {ι:Type*}{X:CommonPhysicalSources hn p pair s ι}{f:ℝ→ℝ}

/-- Scale the cutoff amplitude, not the nonlinear moving scale, so that the
exact original common source and central bands are retained. -/
def M22CapProfile (P:ℝ) (f:ℝ→ℝ):ℝ→ℝ:=fun a=>Real.sqrt P⁻¹*f a

theorem M22CapProfile_square (P:ℝ) (hP:0≤P) (a:ℝ):
    (M22CapProfile P f a)^2=P⁻¹*(f a)^2:=by
  unfold M22CapProfile
  rw [mul_pow,Real.sq_sqrt (inv_nonneg.mpr hP)]

theorem M22CapProfile_smooth {P:ℝ}(hf:ContDiff ℝ ∞ f):
    ContDiff ℝ ∞ (M22CapProfile P f):=contDiff_const.mul hf

theorem M22CapProfile_compact {P:ℝ}(hfC:HasCompactSupport f):
    HasCompactSupport (M22CapProfile P f):=by
  exact HasCompactSupport.mul_left (f:=fun _ : ℝ=>Real.sqrt P⁻¹) hfC

theorem M22CapProfile_bound {P:ℝ}(hP:1≤P)(hF:∀x,|f x|≤1):
    ∀x,|M22CapProfile P f x|≤1:=by
  intro a
  unfold M22CapProfile
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  have h:Real.sqrt P⁻¹≤1:=by
    rw [←Real.sqrt_one]
    exact Real.sqrt_le_sqrt (inv_le_one_of_one_le₀ hP)
  exact (mul_le_mul h (hF _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem M22CapProfile_support {P:ℝ}(hSupp:∀x∉Icc c C,f x=0):
    ∀x∉Icc c C,M22CapProfile P f x=0:=by
  intro x hx; simp [M22CapProfile,hSupp x hx]

theorem exists_actual_M22_cap_profile_jet (B:Transport.Range X c C T)
    {P:ℝ}(hP:1≤P)(hUpper:∀ᵐx∂round n,X.weight x≤P)
    (hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hSupp:∀x∉Icc c C,f x=0):
    Nonempty (ActualP31CommonJet B (M22CapProfile P f)):=by
  have hP':0<P:=lt_of_lt_of_le zero_lt_one hP
  apply exists_actual_M22_bounded_product_jet B (M22CapProfile_smooth hf)
    (M22CapProfile_compact hfC) (M22CapProfile_bound hP hF) (M22CapProfile_support hSupp)
  intro t ht
  filter_upwards [hUpper] with x hx
  change X.weight x*(M22CapProfile P f (X.scale t x/s))^2≤2
  rw [M22CapProfile_square P hP'.le,←mul_assoc]
  have hWt:0≤X.weight x:=(X.weight_bounded B.hs.le).1 x
  have hB:(f (X.scale t x/s))^2≤1:=by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hF _) 2
  have hM:X.weight x*P⁻¹≤1:=by
    simpa only [mul_inv_cancel₀ hP'.ne'] using mul_le_mul_of_nonneg_right hx (inv_nonneg.mpr hP'.le)
  exact ((mul_le_mul hM hB (sq_nonneg _) zero_le_one).trans_eq (one_mul _)).trans (by norm_num)

theorem M22_cap_profile_mask_eq (P:ℝ)(hP:0≤P)(t:ℝ)(W:Amb n→ℝ):
    W*commonScaleFactor X ((M22CapProfile P f)^2) t =
    P⁻¹ • (W*commonScaleFactor X (f^2) t):=by
  funext x
  change W x*(M22CapProfile P f (X.scale t x/s))^2=P⁻¹*(W x*(f (X.scale t x/s))^2)
  rw [M22CapProfile_square P hP]
  ring

theorem directionCost_smul (hn:0<n)(l:ℝ)(ρ:Amb n→ℝ)(A:Amb n→End n)
    (w:Amb n→ℝ)(a:ℝ)(x z:Amb n):
    directionCost hn l ρ A (a • w) x z=a*directionCost hn l ρ A w x z:=by
  unfold directionCost tensorRotationHeat
  have h: (fun g:TensorRotationGroup n=>rotateTensor g (stressSource ρ A (a • w)) x)=
      fun g=>a • rotateTensor g (stressSource ρ A w) x:=by
    funext g
    ext1 v
    rw [rotateTensor_apply]
    change _ = a • rotateTensor g (stressSource ρ A w) x v
    rw [rotateTensor_apply]
    unfold stressSource
    change (star g : End n) ((ρ ((g:End n) x)*(a*w ((g:End n) x))) •
      (A ((g:End n) x)) ((g:End n) v)) =
      a • (star g:End n) ((ρ ((g:End n) x)*w ((g:End n) x)) • (A ((g:End n) x)) ((g:End n) v))
    rw [map_smul,map_smul,smul_smul]
    congr 1
    ring
  rw [h,integral_smul]
  change ⟪a • _,z⟫_ℝ = _
  rw [real_inner_smul_left]
  rfl

theorem angularI_smul_second (hn:0<n)(t:ℝ)(ρ:Amb n→ℝ)(A:Amb n→End n)
    (F G:Metric.sphere (0:Amb n) 1→ℝ)(a:ℝ):
    RoundNormal.angularI n hn ρ A t F (a • G)=a*RoundNormal.angularI n hn ρ A t F G:=by
  unfold RoundNormal.angularI
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun _=>by simp only [Pi.smul_apply,smul_eq_mul];ring

theorem angularIHat_smul_second (hn:0<n)(t:ℝ)(ρ:Amb n→ℝ)(A:Amb n→End n)
    (F G:Metric.sphere (0:Amb n) 1→ℝ)(a:ℝ):
    RoundNormal.angularIHat n hn ρ A t F (a • G)=a*RoundNormal.angularIHat n hn ρ A t F G:=by
  unfold RoundNormal.angularIHat
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun _=>by simp only [Pi.smul_apply,smul_eq_mul];ring

theorem M22_cap_profile_lintegral (P:ℝ)(hP:0≤P)(h:ℝ)(W:Amb n→ℝ)(q:Amb n→Amb n):
    (∫⁻t,∫⁻x,ENNReal.ofReal (directionCost hn (h*t) ρ A
      (W*commonScaleFactor X ((M22CapProfile P f)^2) t) x (q x))∂round n∂logTime T)=
    ENNReal.ofReal P⁻¹*(∫⁻t,∫⁻x,ENNReal.ofReal (directionCost hn (h*t) ρ A
      (W*commonScaleFactor X (f^2) t) x (q x))∂round n∂logTime T):=by
  simp_rw [M22_cap_profile_mask_eq P hP,directionCost_smul,ENNReal.ofReal_mul (inv_nonneg.mpr hP),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem M22_cap_profile_mixed (P:ℝ)(hP:0≤P)(h:ℝ)(W F:Amb n→ℝ):
    mixedTime T h (RoundNormal.angularI n hn ρ A) F W (commonScaleFactor X ((M22CapProfile P f)^2)) =
      ENNReal.ofReal P⁻¹*mixedTime T h (RoundNormal.angularI n hn ρ A) F W (commonScaleFactor X (f^2)) ∧
    mixedTime T h (RoundNormal.angularIHat n hn ρ A) F W (commonScaleFactor X ((M22CapProfile P f)^2)) =
      ENNReal.ofReal P⁻¹*mixedTime T h (RoundNormal.angularIHat n hn ρ A) F W (commonScaleFactor X (f^2)):=by
  constructor
  all_goals
    unfold mixedTime
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro t
    rw [M22_cap_profile_mask_eq P hP]
    rw [show (P⁻¹ • (W*commonScaleFactor X (f^2) t)) ∘ radial n =
       P⁻¹ • ((W*commonScaleFactor X (f^2) t) ∘ radial n) from rfl]
    first | rw [angularI_smul_second] | rw [angularIHat_smul_second]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hP)]
end YauGap.Recovery
