module

public import Gap.Geometry.RankThreeLieAverage
public import Gap.Geometry.TensorLieEnergyBound

/-! # Physical covariant derivative and horizontal rank-three energy -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem rankThreeLieDerivative_add_generator (K J : End n) (V : Amb n → RankThree n) (x : Amb n) :
    rankThreeLieDerivative (K+J) V x = rankThreeLieDerivative K V x+rankThreeLieDerivative J V x := by
  apply rankThree_ext
  intro a b c
  rw [rankThreePair_add]
  simp only [rankThreeLieDerivative_pair]
  change rankThreePair (fderiv ℝ V x (K x+J x)) a b c +
      (rankThreePair (V x) (K a+J a) b c + rankThreePair (V x) a (K b+J b) c +
        rankThreePair (V x) a b (K c+J c)) = _
  let T := rankThreeForm (V x)
  change rankThreePair (fderiv ℝ V x (K x+J x)) a b c +
      (T (K a+J a) b c + T a (K b+J b) c + T a b (K c+J c)) =
    rankThreePair (fderiv ℝ V x (K x)) a b c + (T (K a) b c + T a (K b) c + T a b (K c)) +
      (rankThreePair (fderiv ℝ V x (J x)) a b c + (T (J a) b c + T a (J b) c + T a b (J c)))
  simp only [map_add,rankThreePair_add,LinearMap.add_apply]
  ring

theorem rankThreeLieDerivative_smul_generator (r : ℝ) (K : End n) (V : Amb n → RankThree n)
    (x : Amb n) : rankThreeLieDerivative (r • K) V x = r • rankThreeLieDerivative K V x := by
  apply rankThree_ext
  intro a b c
  rw [rankThreePair_smul]
  simp only [rankThreeLieDerivative_pair]
  let T := rankThreeForm (V x)
  change rankThreePair (fderiv ℝ V x (r • K x)) a b c +
      (T (r • K a) b c + T a (r • K b) c + T a b (r • K c)) =
    r • (rankThreePair (fderiv ℝ V x (K x)) a b c + (T (K a) b c + T a (K b) c + T a b (K c)))
  simp only [map_smul,rankThreePair_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem rankThreeLieEnergy_eq_basis (V : Amb n → RankThree n) (x : Amb n)
    (b : OrthonormalBasis (Fin (n+2)) ℝ (Amb n)) :
    rankThreeLieEnergy V x =
      (1/(2*(n : ℝ))) * ∑ i, ∑ j, ‖rankThreeLieDerivative (planeKilling (b i) (b j)) V x‖^2 := by
  let A : End n →ₗ[ℝ] RankThree n :=
    { toFun := fun K => rankThreeLieDerivative K V x
      map_add' := fun K J => rankThreeLieDerivative_add_generator K J V x
      map_smul' := fun r K => rankThreeLieDerivative_smul_generator r K V x }
  let L : RankThree n →ₗ[ℝ] RankThree n →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun U T => ⟪U,T⟫_ℝ)
      (by intro u v w; rw [inner_add_left])
      (by intro a u v; rw [real_inner_smul_left,smul_eq_mul])
      (by intro u v w; rw [inner_add_right])
      (by intro a u v; rw [real_inner_smul_right,smul_eq_mul])
  have he (K : End n) : L (A K) (A K) = ‖rankThreeLieDerivative K V x‖^2 := by
    change ⟪A K,A K⟫_ℝ = ‖A K‖^2
    exact real_inner_self_eq_norm_sq _
  have h := plane_generator_bilinear_basis_eq A L (EuclideanSpace.basisFun (Fin (n+2)) ℝ) b
  simp only [he] at h
  exact congrArg (fun r : ℝ => (1/(2*(n : ℝ)))*r) h

/-- Round covariant differentiation projects the differential to the true
tangent bundle in all the input slots. -/
def covDRankThree (V : Amb n → RankThree n) (x u : Amb n) : RankThree n :=
  rankThreePullback (proj x) (fderiv ℝ V x (proj x u))

def rankThreeGradientSq (V : Amb n → RankThree n) (x : Amb n) : ℝ :=
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  ∑ i, ‖covDRankThree V x (e i)‖^2

theorem rankThreeGradientSq_eq_basis (V : Amb n → RankThree n) (x : Amb n)
    (b : OrthonormalBasis (Fin (n+2)) ℝ (Amb n)) :
    rankThreeGradientSq V x = ∑ i, ‖covDRankThree V x (b i)‖^2 := by
  let D := (rankThreePullback (proj x)).comp ((fderiv ℝ V x).comp (proj x))
  let F : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun a b => ⟪D a,D b⟫_ℝ)
    (by intro u v w; simp only [map_add,inner_add_left])
    (by intro a u v; simp only [map_smul,real_inner_smul_left,smul_eq_mul])
    (by intro u v w; simp only [map_add,inner_add_right])
    (by intro a u v; simp only [map_smul,real_inner_smul_right,smul_eq_mul])
  have he (u : Amb n) : F u u = ‖covDRankThree V x u‖^2 := by
    change ⟪D u,D u⟫_ℝ = ‖D u‖^2
    exact real_inner_self_eq_norm_sq _
  simpa only [rankThreeGradientSq,he] using
    sum_bilinear_diagonal_basis_eq (EuclideanSpace.basisFun (Fin (n+2)) ℝ) b F

theorem rankThreeLieDerivative_tangent_planar (a b : Amb n) {V : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) (hT : TangentRankThree V) :
    TangentRankThree (rankThreeLieDerivative (planeKilling a b) V) := by
  intro x hx
  let g := coordinateRotation a b
  have ht (t : ℝ) := hT ((g t : End n) x) ((Unitary.norm_map (g t) x).trans hx)
  refine ⟨?_,?_,?_⟩
  · intro u v
    have h := coordinateRotation_rankThree_pair_derivative_zero a b x x u v hV
    have he : (fun t => rankThreePair (rotateRankThree (g t) V x) x u v) = fun _ => (0 : ℝ) := by
      funext t
      rw [rankThreePair_rotate]
      exact (ht t).1 ((g t : End n) u) ((g t : End n) v)
    rw [he] at h
    exact h.unique (hasDerivAt_const _ _)
  · intro u v
    have h := coordinateRotation_rankThree_pair_derivative_zero a b x u x v hV
    have he : (fun t => rankThreePair (rotateRankThree (g t) V x) u x v) = fun _ => (0 : ℝ) := by
      funext t
      rw [rankThreePair_rotate]
      exact (ht t).2.1 ((g t : End n) u) ((g t : End n) v)
    rw [he] at h
    exact h.unique (hasDerivAt_const _ _)
  · intro u v
    have h := coordinateRotation_rankThree_pair_derivative_zero a b x u v x hV
    have he : (fun t => rankThreePair (rotateRankThree (g t) V x) u v x) = fun _ => (0 : ℝ) := by
      funext t
      rw [rankThreePair_rotate]
      exact (ht t).2.2 ((g t : End n) u) ((g t : End n) v)
    rw [he] at h
    exact h.unique (hasDerivAt_const _ _)

theorem rankThreePair_proj_slots {T : RankThree n} (x : Amb n)
    (h₁ : ∀ b c, rankThreePair T x b c = 0) (h₂ : ∀ a c, rankThreePair T a x c = 0)
    (h₃ : ∀ a b, rankThreePair T a b x = 0) (a b c : Amb n) :
    rankThreePair T (proj x a) (proj x b) (proj x c) = rankThreePair T a b c := by
  let F := rankThreeForm T
  have he₁ (b c : Amb n) : F x b c = 0 := h₁ b c
  have he₂ (a c : Amb n) : F a x c = 0 := h₂ a c
  have he₃ (a b : Amb n) : F a b x = 0 := h₃ a b
  change F (proj x a) (proj x b) (proj x c) = F a b c
  simp only [proj_apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    he₁,he₂,he₃,smul_zero,sub_zero]

theorem rankThreeLieDerivative_of_horizontal_planar (hn : 0 < n) (a b : Amb n)
    {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) (hT : TangentRankThree V)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hHor : ∀ u, proj x (planeKilling a b (proj x u)) = 0) :
    rankThreeLieDerivative (planeKilling a b) V x = covDRankThree V x (planeKilling a b x) := by
  let K := planeKilling a b
  let P := proj x
  have hP : P (K x) = K x := by
    change proj x (K x) = _
    have hk : ⟪x,K x⟫_ℝ = 0 := (real_inner_comm _ _).trans (planeKilling_tangent a b x)
    rw [proj_apply,hk,zero_smul,smul_zero,sub_zero]
  rcases hT x hx with ⟨h₁,h₂,h₃⟩
  rcases rankThreeLieDerivative_tangent_planar a b hV hT x hx with ⟨ht₁,ht₂,ht₃⟩
  have hP₂ (u : Amb n) : P (P u) = P u := proj_idempotent hn hx u
  apply rankThree_ext
  intro u v w
  rw [← rankThreePair_proj_slots x ht₁ ht₂ ht₃ u v w,rankThreeLieDerivative_pair]
  change rankThreePair (fderiv ℝ V x (K x)) (P u) (P v) (P w) +
    (rankThreePair (V x) (K (P u)) (P v) (P w) + rankThreePair (V x) (P u) (K (P v)) (P w) +
      rankThreePair (V x) (P u) (P v) (K (P w))) = rankThreePair (covDRankThree V x (K x)) u v w
  have hV₁ : rankThreePair (V x) (K (P u)) (P v) (P w) = 0 := by
    rw [← rankThreePair_proj_slots x h₁ h₂ h₃ (K (P u)) (P v) (P w),hHor,hP₂,hP₂]
    change rankThreeForm (V x) 0 (P v) (P w) = 0
    simp only [map_zero,LinearMap.zero_apply]
  have hV₂ : rankThreePair (V x) (P u) (K (P v)) (P w) = 0 := by
    rw [← rankThreePair_proj_slots x h₁ h₂ h₃ (P u) (K (P v)) (P w),hP₂,hHor,hP₂]
    change rankThreeForm (V x) (P u) 0 (P w) = 0
    simp only [map_zero,LinearMap.zero_apply]
  have hV₃ : rankThreePair (V x) (P u) (P v) (K (P w)) = 0 := by
    rw [← rankThreePair_proj_slots x h₁ h₂ h₃ (P u) (P v) (K (P w)),hP₂,hP₂,hHor]
    exact (rankThreeForm (V x) (P u) (P v)).map_zero
  rw [hV₁,hV₂,hV₃,zero_add,zero_add,add_zero,covDRankThree,rankThreePair_pullback]
  change _ = rankThreePair (fderiv ℝ V x (P (K x))) (P u) (P v) (P w)
  rw [hP]

end YauGap.Geometry
