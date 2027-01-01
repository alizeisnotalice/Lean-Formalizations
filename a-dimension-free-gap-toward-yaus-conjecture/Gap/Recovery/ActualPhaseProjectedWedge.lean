module
public import Gap.Recovery.ActualPhaseP25SharedTail
public import Gap.Geometry.RankThreeA14

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 2000000
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

/-- Swapping the first two genuine physical tensor slots preserves the
Hilbert norm, and commutes with the covariant tangent projection. -/
theorem phase_swap12_norm (V : RankThree n) : ‖rankThreeSwap12 V‖=‖V‖ := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [rankThreeSq_eq_basis _ e e e,rankThreeSq_eq_basis _ e e e]
  simp only [rankThreeSwap12_pair]
  exact Finset.sum_comm

theorem phase_swap12_pullback (B : End n) (V : RankThree n) :
    rankThreePullback B (rankThreeSwap12 V)=rankThreeSwap12 (rankThreePullback B V) := by
  apply rankThree_ext
  intro a b c
  simp only [rankThreePair_pullback,rankThreeSwap12_pair]

theorem phase_swap12_involutive (V : RankThree n) : rankThreeSwap12 (rankThreeSwap12 V)=V := by
  apply rankThree_ext
  intro a b c
  simp only [rankThreeSwap12_pair]

theorem phase_swap12_inner (U V : RankThree n) :
    ⟪rankThreeSwap12 U,V⟫_ℝ=⟪U,rankThreeSwap12 V⟫_ℝ := by
  let L : RankThree n→ₗᵢ[ℝ] RankThree n := ⟨rankThreeSwap12.toLinearMap,phase_swap12_norm⟩
  have h := L.inner_map_map U (rankThreeSwap12 V)
  change ⟪rankThreeSwap12 U,rankThreeSwap12 (rankThreeSwap12 V)⟫_ℝ=_ at h
  rwa [phase_swap12_involutive] at h

def phaseSwap12Test (Y : SmoothTangentRankThree n) : SmoothTangentRankThree n :=
  ⟨rankThreeSwap12∘Y.val,rankThreeSwap12.contDiff.comp (smoothTangentRankThree Y).1,by
    intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := (smoothTangentRankThree Y).2 x hx
    exact ⟨fun b c=>by simp only [Function.comp_apply,rankThreeSwap12_pair,h₂],
      fun a c=>by simp only [Function.comp_apply,rankThreeSwap12_pair,h₁],
      fun a b=>by simp only [Function.comp_apply,rankThreeSwap12_pair,h₃]⟩⟩

theorem phase_swap12_test_cost (t : ℝ) (Y : SmoothTangentRankThree n) :
    rankThreeCovariantHOne t (phaseSwap12Test Y).val=rankThreeCovariantHOne t Y.val := by
  have hD (x u : Amb n) : covDRankThree (phaseSwap12Test Y).val x u=rankThreeSwap12 (covDRankThree Y.val x u) := by
    have hd : DifferentiableAt ℝ Y.val x := (smoothTangentRankThree Y).1.differentiable (by simp) x
    unfold covDRankThree
    change rankThreePullback (proj x) (fderiv ℝ (rankThreeSwap12∘Y.val) x (proj x u))=_
    rw [(rankThreeSwap12.hasFDerivAt.comp x hd.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,phase_swap12_pullback]
  unfold rankThreeCovariantHOne
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro x
  unfold rankThreeGradientSq
  change _+t⁻¹*‖rankThreeSwap12 (Y.val x)‖^2=_
  simp only [hD,phase_swap12_norm]

/-- The projected three-tensor antisymmetrizes to the actual normal-line
wedge without losing the sampling's geometry or replacing it by a norm. -/
theorem phase_projected_antisymmetrize (N : PhaseNormalSampling A) (d : Amb n→Amb n)
    {x : Amb n} (hx : ‖x‖=Real.sqrt n) :
    phasePhysicalProjectedField N d x-rankThreeSwap12 (phasePhysicalProjectedField N d x)=
      Geometry.wedgeRankThree (d x) (complement A x) := by
  let a : PhaseSphere n := ⟨x,hx⟩
  let q := N.prob a
  let ν := N.normal a
  let J (i : Fin (n+2)) := rankOne ℝ (ν i) (ν i)
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  rw [phasePhysicalProjectedField,dif_pos hx]
  apply PiLp.ext
  rintro ⟨i,j,k⟩
  have hSwap (V : RankThree n) : (rankThreeSwap12 V).ofLp (i,j,k)=V.ofLp (j,i,k) := by
    change (rankThreeSwap12 V).ofLp (i,j,k)=_
    rw [← rankThreePair_e (rankThreeSwap12 V) i j k,rankThreeSwap12_pair,rankThreePair_e]
  have hVal (V : RankThree n) (i j k : Fin (n+2)) : 
      (phaseTensorProduct (lineComplement (ν i) (d x)) (Geometry.tensorCoordinates (J i))).ofLp (j,k,i)=
      (lineComplement (ν i) (d x)).ofLp j * (Geometry.tensorCoordinates (J i)).ofLp (k,i) := rfl
  change (phaseProjectedTensor q ν (d x)).ofLp (i,j,k)-
    (rankThreeSwap12 (phaseProjectedTensor q ν (d x))).ofLp (i,j,k)=
      wedgeTensor (d x) (complement A x) (e i) (e j) (e k)
  rw [hSwap]
  have hCoord (i j k : Fin (n+2)) :
      (phaseProjectedTensor q ν (d x)).ofLp (i,j,k)=∑ l,q l * 
        (⟪d x-J l (d x),e i⟫_ℝ * ⟪e j,J l (e k)⟫_ℝ) := by
    unfold phaseProjectedTensor
    let E : RankThree n→L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (n+2)×Fin (n+2)×Fin (n+2)=>ℝ) (i,j,k)
    change E (∑ l,q l • phaseTensorProduct (lineComplement (ν l) (d x))
      (Geometry.tensorCoordinates (J l)))=_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [map_smul]
    change q l * ((lineComplement (ν l) (d x)).ofLp i*(Geometry.tensorCoordinates (J l)).ofLp (j,k))=_
    have h₁ : (lineComplement (ν l) (d x)).ofLp i=⟪d x-J l (d x),e i⟫_ℝ := by
      rw [lineComplement_apply]
      unfold J
      rw [rankOne_apply]
      exact (EuclideanSpace.inner_basisFun_real (Fin (n+2)) (d x-⟪ν l,d x⟫_ℝ • ν l) i).symm
    have h₂ : (Geometry.tensorCoordinates (J l)).ofLp (j,k)=⟪e j,J l (e k)⟫_ℝ := by
      change ⟪e k,J l (e j)⟫_ℝ=_
      unfold J
      simp only [rankOne_apply,real_inner_smul_right]
      rw [real_inner_comm (ν l) (e j),real_inner_comm (ν l) (e k),mul_comm]
    rw [h₁,h₂]
  rw [hCoord i j k,hCoord j i k,← Finset.sum_sub_distrib]
  have h := wedgeTensor_sampled_complement q ν (d x) (e i) (e j) (e k)
  change (∑ l,q l*wedgeTensor (d x-J l (d x)) (J l) (e i) (e j) (e k))=
    wedgeTensor (d x) (∑ l,q l • J l) (e i) (e j) (e k) at h
  rw [show (∑ l,q l • J l)=complement A x from (N.rep a).2.2.2] at h
  exact (Finset.sum_congr rfl fun l _=>by unfold wedgeTensor;ring).trans h

end YauGap.Recovery
