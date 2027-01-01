module

public import Gap.Geometry.RankThreeLieGreen

/-! # The heat generator of the genuine covariant three-tensor semigroup -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem coordinateRotation_rankThree_derivative (a b x : Amb n)
    {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) (s : ℝ) :
    HasDerivAt (fun t => rotateRankThree (coordinateRotation a b t) V x)
      (rotateRankThree (coordinateRotation a b s) (rankThreeLieDerivative (planeKilling a b) V) x) s := by
  let g := coordinateRotation a b s
  let L := rankThreePullback (g : End n)
  let y := (g : End n) x
  have hD := L.hasFDerivAt.comp_hasDerivAt 0 (coordinateRotation_rankThree_derivative_zero a b y hV)
  have hInner : HasDerivAt (fun t : ℝ => t-s) (1-0) s :=
    (hasDerivAt_id s).sub (hasDerivAt_const s s)
  have hd := hD.scomp_of_eq s hInner (sub_self s).symm
  have hE : (fun t => rotateRankThree (coordinateRotation a b t) V x) =
      fun t => L (rotateRankThree (coordinateRotation a b (t-s)) V y) := by
    funext t
    change rotateRankThree (coordinateRotation a b t) V x =
      rotateRankThree g (rotateRankThree (coordinateRotation a b (t-s)) V) x
    rw [rotateRankThree_comp, ← coordinateRotation_add, sub_add_cancel]
  rw [hE]
  change HasDerivAt (fun t => L (rotateRankThree (coordinateRotation a b (t-s)) V y))
    (L (rankThreeLieDerivative (planeKilling a b) V y)) s
  simp only [sub_zero,one_smul] at hd
  exact hd

theorem coordinateRotation_rankThreeProbe_deriv2 (a b x u v w : Amb n)
    {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) :
    deriv (deriv (fun t => rankThreePair (rotateRankThree (coordinateRotation a b t) V x) u v w)) 0 =
      rankThreePair (rankThreeLieDerivative (planeKilling a b)
        (rankThreeLieDerivative (planeKilling a b) V) x) u v w := by
  obtain ⟨L,hL⟩ := rankThreePair_linear_const u v w
  let K := planeKilling a b
  have hEq : deriv (fun t => L (rotateRankThree (coordinateRotation a b t) V x)) =
      fun t => L (rotateRankThree (coordinateRotation a b t) (rankThreeLieDerivative K V) x) := by
    funext t
    exact (L.hasFDerivAt.comp_hasDerivAt t (coordinateRotation_rankThree_derivative a b x hV t)).deriv
  simp_rw [← hL]
  rw [hEq]
  have hD := coordinateRotation_rankThree_derivative_zero a b x (rankThreeLieDerivative_contDiff K hV)
  exact (L.hasFDerivAt.comp_hasDerivAt 0 hD).deriv

theorem rankThreeProbe_Casimir_at_identity {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V)
    (x a b c : Amb n) :
    let F := fun g : TensorRotationGroup n => rankThreePair (rotateRankThree g V x) a b c
    rotationLaplacian (EuclideanSpace.basisFun (Fin (n+2)) ℝ) n F (1 : TensorRotationGroup n) =
      rankThreePair (rankThreeCasimir V x) a b c := by
  obtain ⟨L,hL⟩ := rankThreePair_linear_const a b c
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let K := fun i j => planeKilling (e i) (e j)
  let F := fun g : TensorRotationGroup n => rankThreePair (rotateRankThree g V x) a b c
  let H := fun i j => rankThreeLieDerivative (K i j) (rankThreeLieDerivative (K i j) V) x
  have he (p : Fin (n+2) × Fin (n+2)) :
      deriv (deriv (F ∘ rotationPath e p (1 : TensorRotationGroup n))) 0 = L (H p.1 p.2) := by
    unfold rotationPath
    simp only [mul_one,hL]
    exact coordinateRotation_rankThreeProbe_deriv2 (e p.1) (e p.2) x a b c hV
  change rotationLaplacian e n F (1 : TensorRotationGroup n) = _
  unfold rotationLaplacian
  simp_rw [he]
  rw [Fintype.sum_prod_type,← hL]
  have hSum : (∑ i, ∑ j, L (H i j)) = L (∑ i, ∑ j, H i j) := by simp only [map_sum]
  change (1/(2*(n : ℝ))) * (∑ i, ∑ j, L (H i j)) = L ((1/(2*(n : ℝ))) • ∑ i, ∑ j, H i j)
  rw [hSum,map_smul,smul_eq_mul]

set_option maxHeartbeats 500000 in
theorem rankThreeHeat_pair_derivative_zero (hn : 0 < n) {V : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) (x a b c : Amb n) :
    HasDerivWithinAt
      (fun t : ℝ => rankThreePair (rankThreeRotationHeat hn (Real.toNNReal t) V x) a b c)
      (rankThreePair (rankThreeCasimir V x) a b c) (Ici 0) 0 := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  obtain ⟨L,hL⟩ := rankThreePair_linear_const a b c
  let C : End n → RankThree n := fun T => rankThreePullback T (V (T x))
  let f : End n → ℝ := fun T => L (C T)
  let F : TensorRotationGroup n → ℝ := fun g => rankThreePair (rotateRankThree g V x) a b c
  let i : End n → Amb n × End n := fun T => (x,T)
  have hi : ContDiff ℝ ∞ i := contDiff_const.prodMk contDiff_id
  have hC : ContDiff ℝ ∞ C := ContDiff.comp
    (g := fun p : Amb n × End n => rankThreePullback p.2 (V (p.2 p.1))) (f := i)
    (rankThreePullback_contDiff_param hV) hi
  have hf : ContDiff ℝ 2 f := (L.contDiff.comp hC).of_le (by simp)
  have h := rotationHeat_derivative_smooth_probe_at_zero hn hf
  have hF : (fun g : TensorRotationGroup n => f (g : End n)) = F := by
    funext g
    exact hL _
  change HasDerivWithinAt (fun t => ∫ g, f (g : End n) ∂tensorHeatLaw n hn (Real.toNNReal t))
    (rotationLaplacian e n (fun g : TensorRotationGroup n => f (g : End n)) 1) (Ici 0) 0 at h
  rw [hF,rankThreeProbe_Casimir_at_identity hV x a b c] at h
  have hEq : (fun t : ℝ => rankThreePair (rankThreeRotationHeat hn (Real.toNNReal t) V x) a b c) =
      fun t => ∫ g, F g ∂tensorHeatLaw n hn (Real.toNNReal t) := by
    funext t
    let μ := tensorHeatLaw n hn (Real.toNNReal t)
    let : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
    have hj : Integrable (fun g : TensorRotationGroup n => rotateRankThree g V x) μ :=
      (rotateRankThree_continuous hV x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change rankThreePair (∫ g, rotateRankThree g V x ∂μ) a b c =
      ∫ g, rankThreePair (rotateRankThree g V x) a b c ∂μ
    simp_rw [← hL]
    exact (L.integral_comp_comm hj).symm
  rwa [hEq]

theorem rankThreeHeat_derivative_zero (hn : 0 < n) {V : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    HasDerivWithinAt (fun t : ℝ => rankThreeRotationHeat hn (Real.toNNReal t) V x)
      (rankThreeCasimir V x) (Ici 0) 0 := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  apply hasFDerivWithinAt_euclidean.mpr
  rintro ⟨i,j,k⟩
  have h := rankThreeHeat_pair_derivative_zero hn hV x (e i) (e j) (e k)
  have he (T : RankThree n) : rankThreePair T (e i) (e j) (e k) = T.ofLp (i,j,k) :=
    rankThreePair_e T i j k
  simp_rw [he] at h
  exact h.hasFDerivWithinAt

theorem rankThreeHeat_derivative_right (hn : 0 < n) {V : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) (x : Amb n) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t : ℝ => rankThreeRotationHeat hn (Real.toNNReal t) V x)
      (rankThreeCasimir (rankThreeRotationHeat hn (Real.toNNReal s) V) x) (Ici s) s := by
  let W := rankThreeRotationHeat hn (Real.toNNReal s) V
  have hW : ContDiff ℝ ∞ W := rankThreeRotationHeat_contDiff hn _ hV
  have hD := rankThreeHeat_derivative_zero hn hW x
  have hInner : HasDerivAt (fun t : ℝ => t-s) (1-0) s :=
    (hasDerivAt_id s).sub (hasDerivAt_const s s)
  have hMap : MapsTo (fun t => t-s) (Ici s) (Ici 0) := fun t ht => sub_nonneg.mpr ht
  have hC := hD.scomp_of_eq s hInner.hasDerivWithinAt hMap (sub_self s).symm
  simp only [sub_zero, one_smul] at hC
  have he : EqOn
      ((fun t : ℝ => rankThreeRotationHeat hn (Real.toNNReal t) W x) ∘ (fun t => t-s))
      (fun t : ℝ => rankThreeRotationHeat hn (Real.toNNReal t) V x) (Ici s) := by
    intro t ht
    have ht' : 0 ≤ t-s := sub_nonneg.mpr ht
    have h := rankThreeRotationHeat_semigroup hn (Real.toNNReal s) (Real.toNNReal (t-s)) hV x
    rw [← Real.toNNReal_add hs ht', show s+(t-s)=t by ring] at h
    exact h.symm
  exact hC.congr he.symm (he self_mem_Ici).symm

end YauGap.Geometry
