module
public import Gap.Recovery.ActualPhaseP31HessianGeometry

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit Mixed InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {n : ℕ} {ρ b : Amb n→ℝ} {A : Amb n→End n} {db : Amb n→Amb n}

set_option maxHeartbeats 1800000 in
/-- The skew part of the actual antisymmetric weak derivative has zero
contraction against the genuine symmetric corrected Hessian. -/
theorem weak_round_antisymmetric_corrected_pair (hn : 0<n) (pair : SmoothPair ρ A)
    (u v : RoundDomain n) {s B C : ℝ} (hB : 0≤B) (hC : 0≤C)
    (hu : ∀ᵐ x ∂round n,|roundH2Value u x|≤B)
    (hv : ∀ᵐ x ∂round n,|roundH2Value v x|≤C) (hb : VolumeHOne b db)
    (hCharge : ∀ᵐ x ∂round n,s*roundH2D n u x=ρ x*b x) :
    let F := roundH2Value u
    let L := roundH2Value v
    let G := roundH2Gradient u
    let H := roundH2Gradient v
    let Z := roundGraphCorrectedTensor A pair.2.1.continuous s u
    let Y x := F x • H x-L x • G x
    (∫ x,⟪ρ x • A x (db x),Y x⟫_ℝ∂round n)=
      (∫ x,⟪Z x,F x • Geometry.tensorCoordinates (roundH2Hess v x)-L x • Geometry.tensorCoordinates (roundH2Hess u x)⟫_ℝ∂round n)+
      s*(∫ x,⟪G x,Y x⟫_ℝ∂round n) := by
  let μ:=round n
  let F:=roundH2Value u
  let L:=roundH2Value v
  let G:=roundH2Gradient u
  let H:=roundH2Gradient v
  let Z:=roundGraphCorrectedTensor A pair.2.1.continuous s u
  let Y x:=F x • H x-L x • G x
  obtain ⟨hdu,hdv,hCrt⟩:=weak_round_antisymmetric_current hn pair u v (s:=s) hB hC hu hv
  let J:=antisymmetricRoundJet u v hu hv hdu hdv
  let R:=roundContinuousFiber (fun x=>ρ x • A x) (pair.1.continuous.smul pair.2.1.continuous) (hb.2.1.toLp db)
  have hE : ⟪R,J.value⟫_ℝ=⟪Z,J.hessian+J.wedge⟫_ℝ+s*⟪G,J.value⟫_ℝ := hCrt u hb hCharge
  have hR : R=ᵐ[μ] fun x=>ρ x • A x (db x) := by
    filter_upwards [roundContinuousFiber_ae _ (pair.1.continuous.smul pair.2.1.continuous) (hb.2.1.toLp db),
      hb.2.1.coeFn_toLp] with x hx hy
    rw [show R x=(ρ x • A x) ((hb.2.1.toLp db) x) from hx,show (hb.2.1.toLp db) x=db x from hy]
    rfl
  have hY := antisymmetricRoundJet_value_ae u v hu hv hdu hdv
  have hJh := antisymmetricRoundJet_hessian_ae u v hu hv hdu hdv
  have hJw := antisymmetricRoundJet_wedge_ae u v hu hv hdu hdv
  have hZero : ⟪Z,J.wedge⟫_ℝ=0 := by
    rw [L2.inner_def]
    trans ∫ x,(0:ℝ)∂μ
    · apply integral_congr_ae
      filter_upwards [hJw,roundGraphCorrectedTensor_ae pair.2.1.continuous s u,
        weak_round_hessian_geometry hn u,round_support n] with x hw hz hH hx
      rw [hw,hz,←antisymmetricGradientTensor_coord]
      let T:=s • roundH2Hess u x+(s*roundH2D n u x) • complement A x
      have hT : ∀ a b,⟪T a,b⟫_ℝ=⟪a,T b⟫_ℝ := by
        intro a b
        change ⟪s • roundH2Hess u x a+(s*roundH2D n u x) • complement A x a,b⟫_ℝ=
          ⟪a,s • roundH2Hess u x b+(s*roundH2D n u x) • complement A x b⟫_ℝ
        rw [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_left,
          real_inner_smul_right,real_inner_smul_right,hH.1,complement_symmetric (pair.2.2.2 x hx).2.1]
      change ⟪Geometry.tensorCoordinates T,Geometry.tensorCoordinates (antisymmetricGradientTensor (G x) (H x))⟫_ℝ=0
      rw [real_inner_comm (Geometry.tensorCoordinates (antisymmetricGradientTensor (G x) (H x))) (Geometry.tensorCoordinates T)]
      unfold antisymmetricGradientTensor
      rw [map_sub,inner_sub_left,pair_round_rankOne _ _ _ hT,pair_round_rankOne _ _ _ hT,
        ←hT (H x) (G x),real_inner_comm (G x) (T (H x)),sub_self]
    · simp
  rw [inner_add_right,hZero,add_zero] at hE
  rw [L2.inner_def (f:=R),L2.inner_def (f:=Z),L2.inner_def (f:=G)] at hE
  have hA : (∫ x,⟪R x,J.value x⟫_ℝ∂μ)=∫ x,⟪ρ x • A x (db x),Y x⟫_ℝ∂μ := by
    apply integral_congr_ae;filter_upwards [hR,hY] with x hx hy
    rw [hx,hy]
  have hB' : (∫ x,⟪Z x,J.hessian x⟫_ℝ∂μ)=
    ∫ x,⟪Z x,F x • Geometry.tensorCoordinates (roundH2Hess v x)-L x • Geometry.tensorCoordinates (roundH2Hess u x)⟫_ℝ∂μ := by
    apply integral_congr_ae;filter_upwards [hJh] with x hx
    rw [hx,map_sub,map_smul,map_smul]
  have hC' : (∫ x,⟪G x,J.value x⟫_ℝ∂μ)=∫ x,⟪G x,Y x⟫_ℝ∂μ :=
    integral_congr_ae (hY.mono fun x hx=>by change ⟪G x,J.value x⟫_ℝ=⟪G x,Y x⟫_ℝ; rw [show J.value x=Y x from hx])
  rw [hA,hB',hC'] at hE
  exact hE

end YauGap.Recovery
