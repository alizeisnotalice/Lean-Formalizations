module

public import Gap.Endpoint.WeakMarkerResidual

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Set Geometry Moving Selection InnerProductSpace
open scoped InnerProductSpace Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def roundContinuousFiber {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : Amb n → F →L[ℝ] G)
    (hT : Continuous T) : Lp F 2 (round n) →L[ℝ] Lp G 2 (round n) :=
  let hC := norm_ae_bounded_round (round_support n) hT.continuousOn
  lpFiber T hT.aestronglyMeasurable hC.choose hC.choose_spec

theorem roundContinuousFiber_ae {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : Amb n → F →L[ℝ] G)
    (hT : Continuous T) (f : Lp F 2 (round n)) :
    roundContinuousFiber T hT f =ᵐ[round n] fun x => T x (f x) :=
  let hC := norm_ae_bounded_round (round_support n) hT.continuousOn
  lpFiber_ae T hT.aestronglyMeasurable hC.choose hC.choose_spec f

def tensorCoordinatesCLM (n : ℕ) : End n →L[ℝ] TensorCoordinates n :=
  (Geometry.tensorCoordinates (n := n)).toContinuousLinearMap

def roundComplementColumn (A : Amb n → End n) (x : Amb n) :
    ℝ →L[ℝ] TensorCoordinates n :=
  ContinuousLinearMap.toSpanSingleton ℝ (Geometry.tensorCoordinates (complement A x))

theorem roundComplementColumn_continuous (hA : Continuous A) :
    Continuous (roundComplementColumn A) :=
  (ContinuousLinearMap.toSpanSingletonLIE (𝕜 := ℝ) (E := TensorCoordinates n)).continuous.comp
    ((tensorCoordinatesCLM n).continuous.comp (continuous_proj.sub hA))

def roundNormalDefectColumn (A : Amb n → End n) (x : Amb n) : ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.toSpanSingleton ℝ (Real.sqrt (1 - hsSq (complement A x)))

theorem roundNormalDefectColumn_continuous (hA : Continuous A) :
    Continuous (roundNormalDefectColumn A) := by
  have hB : Continuous (complement A) := continuous_proj.sub hA
  have hSq : Continuous (fun x => hsSq (complement A x)) :=
    (((tensorCoordinatesCLM n).continuous.comp hB).norm.pow 2)
  exact (ContinuousLinearMap.toSpanSingletonLIE (𝕜 := ℝ) (E := ℝ)).continuous.comp
    (Real.continuous_sqrt.comp (continuous_const.sub hSq))

/-- The full Hilbert–Schmidt tensor of the corrected equation on the
physical H² graph. The charge is (s D u) in volume and (X u) in mass. -/
def roundGraphCorrectedTensor (A : Amb n → End n) (hA : Continuous A) (s : ℝ) :
    RoundDomain n →L[ℝ] Lp (TensorCoordinates n) 2 (round n) :=
  s • (((roundContinuousFiber (fun _ => tensorCoordinatesCLM n) continuous_const).comp roundH2Hess) +
    ((roundContinuousFiber (roundComplementColumn A) (roundComplementColumn_continuous hA)).comp
      (roundH2D n)))

/-- Multiplication by the square root of the complementary normal
defect makes the second term a literal L² norm on weak jets. -/
def roundGraphNormalDefect (A : Amb n → End n) (hA : Continuous A) (s : ℝ) :
    RoundDomain n →L[ℝ] Lp ℝ 2 (round n) :=
  s • (roundContinuousFiber (roundNormalDefectColumn A)
    (roundNormalDefectColumn_continuous hA)).comp (roundH2D n)

theorem roundGraphCorrectedTensor_ae (hA : Continuous A) (s : ℝ) (u : RoundDomain n) :
    roundGraphCorrectedTensor A hA s u =ᵐ[round n] fun x =>
      Geometry.tensorCoordinates
        (s • roundH2Hess u x + (s * roundH2D n u x) • complement A x) := by
  let H := roundContinuousFiber (fun _ : Amb n => tensorCoordinatesCLM n) continuous_const
  let B := roundContinuousFiber (roundComplementColumn A) (roundComplementColumn_continuous hA)
  change s • (H (roundH2Hess u) + B (roundH2D n u)) =ᵐ[round n] _
  filter_upwards [Lp.coeFn_smul s (H (roundH2Hess u) + B (roundH2D n u)),
    Lp.coeFn_add (H (roundH2Hess u)) (B (roundH2D n u)),
    roundContinuousFiber_ae (fun _ : Amb n => tensorCoordinatesCLM n) continuous_const (roundH2Hess u),
    roundContinuousFiber_ae _ (roundComplementColumn_continuous hA) (roundH2D n u)]
    with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.smul_apply, h₂, Pi.add_apply, h₃,h₄, map_add,map_smul,map_smul,smul_add]
  change s • Geometry.tensorCoordinates (roundH2Hess u x) +
    s • (roundH2D n u x • Geometry.tensorCoordinates (complement A x)) = _
  rw [smul_smul]

theorem roundGraphNormalDefect_ae (hA : Continuous A) (s : ℝ) (u : RoundDomain n) :
    roundGraphNormalDefect A hA s u =ᵐ[round n] fun x =>
      (s * roundH2D n u x) * Real.sqrt (1 - hsSq (complement A x)) := by
  let B := roundContinuousFiber (roundNormalDefectColumn A) (roundNormalDefectColumn_continuous hA)
  change s • B (roundH2D n u) =ᵐ[round n] _
  filter_upwards [Lp.coeFn_smul s (B (roundH2D n u)),
    roundContinuousFiber_ae _ (roundNormalDefectColumn_continuous hA) (roundH2D n u)]
    with x h₁ h₂
  rw [h₁,Pi.smul_apply,h₂]
  change s * (roundH2D n u x * _) = _
  ring

/-- The corrected Hessian identity on the closed physical H² graph.
The actual tensor and normal-line defect retain volume Hilbert norms. -/
theorem round_graph_corrected_identity (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s) (u : RoundDomain n) :
    let V := weightedH2Value p
    let X := weightedH2X p h.1.continuous s
    let L := weightedH2L p A h.2.1.continuous
    ‖roundGraphCorrectedTensor A h.2.1.continuous s u‖^2 +
      ‖roundGraphNormalDefect A h.2.1.continuous s u‖^2 =
        2*s*(⟪L u, X u⟫_ℝ - ⟪V u, X u⟫_ℝ/2) := by
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let X := weightedH2X p h.1.continuous s
  let Z := roundGraphCorrectedTensor A h.2.1.continuous s
  let N := roundGraphNormalDefect A h.2.1.continuous s
  let K : Set (RoundDomain n) := {v |
    ‖Z v‖^2 + ‖N v‖^2 = 2*s*(⟪L v, X v⟫_ℝ - ⟪V v, X v⟫_ℝ/2)}
  have hClosed : IsClosed K := isClosed_eq
    ((Z.continuous.norm.pow 2).add (N.continuous.norm.pow 2))
    (((L.continuous.inner X.continuous).sub ((V.continuous.inner X.continuous).div_const 2)).const_mul (2*s))
  change u ∈ K
  apply closure_minimal _ hClosed (smoothRoundH2_denseRange (round_support n) u)
  rintro _ ⟨f, rfl⟩
  have hf := Limit.SmoothSphereTests.smooth f
  obtain ⟨g,hg,hG⟩ := exists_smooth_charge h s hf
  let z := smoothRoundH2 (round n) (round_support n) f.val hf
  have hH : roundH2Hess z =ᵐ[round n] hessS f.val :=
    (memLp_roundSupport (round_support n) (contDiff_roundHess hf).continuous).coeFn_toLp
  have hD : roundH2D n z =ᵐ[round n] fun x => -lapS f.val x := roundH2D_smooth_ae hf
  have hQ : ∀ᵐ x ∂round n, s * roundH2D n z x = ρ x * g x := by
    filter_upwards [hD,round_support n] with x hd hx
    rw [hd,hG x hx]
    ring
  have hTensor : Z z =ᵐ[round n] fun x =>
      Geometry.tensorCoordinates (correctedTensor ρ A s f.val g x) := by
    filter_upwards [roundGraphCorrectedTensor_ae h.2.1.continuous s z,hH,hQ] with x hz hh hq
    rw [hz,hh,hq]
    rfl
  have hNormZ : ‖Z z‖^2 = ∫ x, hsSq (correctedTensor ρ A s f.val g x) ∂round n :=
    lp_norm_sq_eq_of_ae _ _ hTensor
  have hNormal : N z =ᵐ[round n] fun x => (ρ x*g x)*Real.sqrt (1 - hsSq (complement A x)) := by
    filter_upwards [roundGraphNormalDefect_ae h.2.1.continuous s z, hQ] with x hn hq
    rw [hn,hq]
  have hNormN : ‖N z‖^2 = normalDefect ρ A g := by
    rw [lp_norm_sq_eq_of_ae _ _ hNormal, normalDefect]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    have hdef : 0 ≤ 1 - hsSq (complement A x) :=
      sub_nonneg.mpr (complement_hsSq_le_one hn hx (h.2.2.2 x hx).2.1)
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hdef]
  have hMix : ⟪L z, X z⟫_ℝ = mixedEnergy (weighted ρ) A f.val g := by
    rw [mixedEnergy_eq_integral_Lop_of_continuous hn h.2.2.1 h.2.1.continuous hf hg, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [weightedH2L_smooth_ae p h.2.1.continuous hf,
      weightedH2X_smooth_ae p h.1.continuous s hf, h.2.2.1.2.1] with x hx hy hr
    change X z x * L z x = _
    rw [show L z x = Lop A f.val x from hx, show X z x = Xop s ρ f.val x from hy]
    rw [Xop, ← neg_mul, ← hG x hr, mul_comm (ρ x), mul_div_cancel_right₀ _ (h.2.2.2 x hr).1.ne']
  have hCov : ⟪V z, X z⟫_ℝ = stressCovariance (weighted ρ) f.val g := by
    rw [chargeCovariance_eq_gradient hn h hf hg hG, weighted_value_X_eq hn p h s z]
    change s * ‖(memLp_roundSupport (round_support n) (contDiff_roundGrad hf).continuous).toLp
      (gradS f.val)‖^2 = _
    rw [norm_sq_toLp]
  change ‖Z z‖^2 + ‖N z‖^2 = _
  rw [hNormZ,hNormN,hMix,hCov]
  exact corrected_square hn h hs hf hg hG

/-- The final line of (P:18) for the actual weak second marker. -/
theorem secondMarkerGraph_corrected_cost (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (w : RoundDomain n) :
    let F := secondMarkerGraph hn p h hs hδ w
    let W := (-δ) • F
    let V := weightedH2Value p
    let L := weightedH2L p A h.2.1.continuous
    ‖V (F-w)‖^2 + s⁻¹ *
      (‖roundGraphCorrectedTensor A h.2.1.continuous s W‖^2 +
        ‖roundGraphNormalDefect A h.2.1.continuous s W‖^2) ≤
      δ * (s/4 * ‖roundH2Gradient w‖^2 + ⟪L w, V w⟫_ℝ) := by
  let F := secondMarkerGraph hn p h hs hδ w
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let X := weightedH2X p h.1.continuous s
  let W := (-δ) • F
  let q := 2*s*(⟪L W,X W⟫_ℝ - ⟪V W,X W⟫_ℝ/2)
  obtain ⟨_,_,_,_,hE,hC⟩ := secondMarkerGraph_bounds hn p h hs hδ w
  have hIdentity := round_graph_corrected_identity hn p h hs W
  change ‖V (F-w)‖^2 + s⁻¹ * _ ≤ δ * (s/4 * ‖roundH2Gradient w‖^2 + ⟪L w,V w⟫_ℝ)
  rw [hIdentity]
  change ‖V (F-w)‖^2 + s⁻¹*q ≤ _
  have hCv : s⁻¹*q ≤ δ * ⟪L w,V w⟫_ℝ := by
    refine (mul_le_mul_of_nonneg_left hC (inv_nonneg.mpr hs.le)).trans_eq ?_
    change s⁻¹ * (δ*s*⟪L w,V w⟫_ℝ) = _
    field_simp [hs.ne']
  exact (add_le_add hE hCv).trans_eq (by ring)

end YauGap.Endpoint
