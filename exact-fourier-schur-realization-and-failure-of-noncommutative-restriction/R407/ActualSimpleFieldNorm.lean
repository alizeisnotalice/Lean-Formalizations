module

public import R407.ActualFiniteAverageApprox
public import R407.ActualBlockCoefficient
public import Mathlib.Analysis.Normed.Module.Completion
public import R407.GPPWActualFourier
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section
namespace R407
section ActualCLMStar
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma actualCLMStarSub (A B:H→L[ℂ]H) : star (A-B) = star A-star B := star_sub A B
lemma actualCLMStarOne : star (1:H→L[ℂ]H) = 1 := star_one _
lemma actualCLMStarZero : star (0:H→L[ℂ]H) = 0 := star_zero _
end ActualCLMStar
lemma actualSubExpand {R:Type*} [Ring R] (Q P:R) : (Q-P)*(Q-P)=Q*Q-Q*P-P*Q+P*P := by noncomm_ring
lemma actualOneSubExpand {R:Type*} [Ring R] (P:R) : (1-P)*(1-P)=1-P-P+P*P := by noncomm_ring
lemma actualOneSubPowExpand {R:Type*} [Ring R] (P:R) : (1-P)^2=1-P-P+P^2 := by noncomm_ring
end R407
end

/-! ## R407.ActualTraceMomentStrong -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

def actualTraceMoment (p:ℝ)(T:OrbitOp (Γ:=Γ) D):ℝ≥0∞ :=
  localizedTraceWeight D hD (cfc (fun t:ℝ=>t^(p/2)) (star T*T))

/-- Actual trace power is lower semicontinuous under bounded strong-star
convergence, all p>0 and including infinite values. -/
theorem actualTraceMoment_le_iSup_strongStar {J:Type*}(l:Filter J)[l.NeBot]
    (A:J→OrbitOp (Γ:=Γ) D)(A0:OrbitOp (Γ:=Γ) D)
    {C p:ℝ}(hC:0≤C)(hp:0<p)(hA:∀ᶠ j in l,‖A j‖≤C)(hA0:‖A0‖≤C)
    (ha:∀v,Tendsto (fun j=>A j v) l (𝓝 (A0 v)))
    (hs:∀v,Tendsto (fun j=>star (A j) v) l (𝓝 (star A0 v))):
    actualTraceMoment D hD p A0≤⨆j,actualTraceMoment D hD p (A j) := by
  let B(j:J):=star (A j)*A j
  let B0:=star A0*A0
  have hstar:∀ᶠ j in l,‖star (A j)‖≤C:=hA.mono (fun j hj=>by rw [show ‖star (A j)‖=‖A j‖ from ContinuousLinearMap.adjoint.norm_map _];exact hj)
  have hb:∀v,Tendsto (fun j=>B j v) l (𝓝 (B0 v)):=actual_strong_mul l _ _ _ _ hC hstar hs ha
  have hB:∀ᶠ j in l,‖B j‖≤C^2:=hA.mono (fun j hj=>by
    unfold B
    calc
      _≤‖star (A j)‖*‖A j‖:=norm_mul_le _ _
      _≤C^2:=by rw [show ‖star (A j)‖=‖A j‖ from ContinuousLinearMap.adjoint.norm_map _,pow_two];exact mul_le_mul hj hj (norm_nonneg _) hC)
  have hB0:‖B0‖≤C^2:=by
    unfold B0
    calc
      _≤‖star A0‖*‖A0‖:=norm_mul_le _ _
      _≤C^2:=by rw [show ‖star A0‖=‖A0‖ from ContinuousLinearMap.adjoint.norm_map _,pow_two];exact mul_le_mul hA0 hA0 (norm_nonneg _) hC
  exact localizedTraceWeight_le_iSup_strong l D hD _ _
    (actual_strong_real_cfc l B B0 (C^2) (sq_nonneg _) hB hB0
      (fun j=>IsSelfAdjoint.star_mul_self _) (IsSelfAdjoint.star_mul_self _) hb
      (fun t:ℝ=>t^(p/2)) (Real.continuous_rpow_const (by positivity)))

lemma orbitFiniteP_norm_le (n:ℕ):‖orbitFiniteP (Γ:=Γ) D hD n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact actual_projection_norm _ (orbitFiniteP_proj (Γ:=Γ) D hD n).1 (orbitFiniteP_proj (Γ:=Γ) D hD n).2 v

lemma finiteCorner_strong (T:OrbitOp (Γ:=Γ) D)(v:orbitHilbert (Γ:=Γ) D):
    Tendsto (fun n:ℕ=>(orbitFiniteP (Γ:=Γ) D hD n*T*orbitFiniteP (Γ:=Γ) D hD n) v) atTop (𝓝 (T v)) := by
  let P(n:ℕ):=orbitFiniteP (Γ:=Γ) D hD n
  have hP:∀ᶠ n in atTop,‖P n‖≤(1:ℝ):=Eventually.of_forall (orbitFiniteP_norm_le D hD)
  have hp:∀w,Tendsto (fun n=>P n w) atTop (𝓝 ((1:OrbitOp (Γ:=Γ) D) w)):=by
    intro w
    simpa only [_root_.one_apply_eq_self] using orbitFiniteP_strong D hD w
  have hnormT:∀ᶠ n:ℕ in atTop,‖T‖≤‖T‖:=Eventually.of_forall (fun _=>le_rfl)
  have ht:∀w,Tendsto (fun n:ℕ=>(T*P n) w) atTop (𝓝 ((T*1) w)):=
    actual_strong_mul atTop (fun _=>T) P T 1 (norm_nonneg T) hnormT (fun _=>tendsto_const_nhds) hp
  have hh:=actual_strong_mul atTop P (fun n=>T*P n) 1 (T*1) zero_le_one hP hp ht v
  simpa only [←mul_assoc,one_mul,mul_one,P] using hh

lemma finiteCorner_strong_star (T:OrbitOp (Γ:=Γ) D)(v:orbitHilbert (Γ:=Γ) D):
    Tendsto (fun n:ℕ=>star (orbitFiniteP (Γ:=Γ) D hD n*T*orbitFiniteP (Γ:=Γ) D hD n) v) atTop (𝓝 (star T v)) := by
  simpa only [StarMul.star_mul,(fun n=> (orbitFiniteP_proj (Γ:=Γ) D hD n).2.star_eq),←mul_assoc]
    using finiteCorner_strong D hD (star T) v

lemma finiteCorner_norm_le (T:OrbitOp (Γ:=Γ) D)(n:ℕ):
    ‖orbitFiniteP (Γ:=Γ) D hD n*T*orbitFiniteP (Γ:=Γ) D hD n‖≤‖T‖ := by
  calc
    _≤‖orbitFiniteP (Γ:=Γ) D hD n*T‖*‖orbitFiniteP (Γ:=Γ) D hD n‖:=norm_mul_le _ _
    _≤(‖orbitFiniteP (Γ:=Γ) D hD n‖*‖T‖)*‖orbitFiniteP (Γ:=Γ) D hD n‖:=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _≤(1*‖T‖)*1:=mul_le_mul (mul_le_mul_of_nonneg_right (orbitFiniteP_norm_le D hD n) (norm_nonneg _))
      (orbitFiniteP_norm_le D hD n) (norm_nonneg _) (by positivity)
    _=_:=by simp

/-- A sequence of actual finite simple averaging fields converging
boundedly in the strong-star topology to a genuine arbitrary VN
operator. Every term is simultaneously trace-p controlled, all p≥1. -/
theorem actual_strongStar_average_sequence (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))):
    ∃ A:ℕ→OrbitOp (Γ:=Γ) D,
      (∀n,‖A n‖≤‖T‖+1) ∧
      (∀v,Tendsto (fun n=>A n v) atTop (𝓝 (T v))) ∧
      (∀v,Tendsto (fun n=>star (A n) v) atTop (𝓝 (star T v))) ∧
      (∀n,∃q:SimpleFunc D (orbitExhaustionLabels (Γ:=Γ) n × orbitExhaustionLabels (Γ:=Γ) n→ℂ),
        A n=simpleBlockOp D hD (Function.Embedding.subtype (fun x=>x∈orbitExhaustionLabels (Γ:=Γ) n))
          (simpleCornerCell D (orbitExhaustionSet D n) q)
          (simpleCornerCell_measurable D hD (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n) q)
          (averagingMatrixField D hD (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n)
            (orbitExhaustionSet_finite D n) (Function.Embedding.subtype (fun x=>x∈orbitExhaustionLabels (Γ:=Γ) n)) T q)) ∧
      ∀n p,1≤p→actualTraceMoment D hD p (A n)≤actualTraceMoment D hD p T := by
  let P(n:ℕ):=orbitFiniteP (Γ:=Γ) D hD n
  let F(n:ℕ):=orbitExhaustionLabels (Γ:=Γ) n
  let E(n:ℕ):=orbitExhaustionSet D n
  let hm(n:ℕ):=orbitExhaustionSet_measurable D hD n
  let hf(n:ℕ):=orbitExhaustionSet_finite D n
  let δ(n:ℕ):ℝ:=1/((n:ℝ)+1)
  have hδ(n:ℕ):0<δ n:=by unfold δ;positivity
  have hq(n:ℕ):=actual_finiteCorner_average_approx D hD (E n) (hm n) (hf n) T hT (F n) (hδ n)
  choose q hq using hq
  let A(n:ℕ):OrbitOp (Γ:=Γ) D:=
    simpleBlockOp D hD (Function.Embedding.subtype (fun x=>x∈F n)) (simpleCornerCell D (E n) (q n))
      (simpleCornerCell_measurable D hD (E n) (hm n) (q n))
      (averagingMatrixField D hD (E n) (hm n) (hf n) (Function.Embedding.subtype (fun x=>x∈F n)) T (q n))
  have hdiff(n:ℕ):‖P n*T*P n-A n‖≤δ n:=(hq n).1
  have hnorm(n:ℕ):‖A n‖≤‖T‖+1:=by
    have he:A n=(P n*T*P n)-(P n*T*P n-A n):=by abel
    nth_rw 1 [he]
    apply (norm_sub_le _ _).trans
    have hd:δ n≤1:=by unfold δ;exact (div_le_iff₀ (by positivity)).mpr (by norm_num)
    exact add_le_add (finiteCorner_norm_le D hD T n) ((hdiff n).trans hd)
  have hδlim:Tendsto δ atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hconv (v:orbitHilbert (Γ:=Γ) D):
      Tendsto (fun n=>(A n-P n*T*P n) v) atTop (𝓝 0):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply squeeze_zero (fun _=>norm_nonneg _) (fun n=>?_ ) (by simpa only [zero_mul] using hδlim.mul_const ‖v‖)
    have h:=((A n-P n*T*P n).le_opNorm v)
    rw [norm_sub_rev] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hdiff n) (norm_nonneg v))
  have hstarconv (v:orbitHilbert (Γ:=Γ) D):
      Tendsto (fun n=>(star (A n)-star (P n*T*P n)) v) atTop (𝓝 0):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply squeeze_zero (fun _=>norm_nonneg _) (fun n=>?_ ) (by simpa only [zero_mul] using hδlim.mul_const ‖v‖)
    have h:=((star (A n)-star (P n*T*P n)).le_opNorm v)
    rw [←actualCLMStarSub,norm_star (A n-P n*T*P n),norm_sub_rev] at h
    simpa only [actualCLMStarSub] using h.trans (mul_le_mul_of_nonneg_right (hdiff n) (norm_nonneg v))
  refine ⟨A,hnorm,fun v=>?_ ,fun v=>?_ ,fun n=>⟨q n,rfl⟩,fun n p hp=>(hq n).2 p hp⟩
  · have hh:=(hconv v).add (finiteCorner_strong D hD T v)
    simp only [_root_.sub_apply,sub_add_cancel,zero_add,P] at hh
    exact hh
  · have hh:=(hstarconv v).add (finiteCorner_strong_star D hD T v)
    simp only [_root_.sub_apply,sub_add_cancel,zero_add,P] at hh
    exact hh

theorem actualTraceMoment_average_sup (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) {p:ℝ}(hp:1≤p):
    ∃ A:ℕ→OrbitOp (Γ:=Γ) D,
      (∀n,‖A n‖≤‖T‖+1)∧(∀v,Tendsto (fun n=>A n v) atTop (𝓝 (T v)))∧
      (∀v,Tendsto (fun n=>star (A n) v) atTop (𝓝 (star T v)))∧
      actualTraceMoment D hD p T=⨆n,actualTraceMoment D hD p (A n) := by
  obtain ⟨A,hA,ha,hs,hAQ,hpA⟩:=actual_strongStar_average_sequence D hD T hT
  refine ⟨A,hA,ha,hs,le_antisymm ?_ (iSup_le (fun n=>hpA n p hp))⟩
  exact actualTraceMoment_le_iSup_strongStar D hD atTop A T
    (by positivity:0≤‖T‖+1) (zero_lt_one.trans_le hp) (Eventually.of_forall hA)
    (by linarith) ha hs
end
end R407

end

/-! ## R407.ActualWeightedTriangle -/

@[expose] public section
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
variable {K I:Type*}[Fintype K][Fintype I]

def weightedSchattenNorm (p:ℝ)(w:K→ℝ)(A:K→Matrix I I ℂ):ℝ :=
  (∑k:K,w k*(finiteSchatten p (A k))^p)^(1/p)

lemma weightedSchattenNorm_nonneg (p:ℝ)(w:K→ℝ)(hw:∀k,0≤w k)(A:K→Matrix I I ℂ):
    0≤weightedSchattenNorm p w A :=
  Real.rpow_nonneg (Finset.sum_nonneg (fun k _=>mul_nonneg (hw k) (Real.rpow_nonneg (finiteSchatten_nonneg p _) _))) _

lemma weightedSchattenNorm_pow {p:ℝ}(hp:0<p)(w:K→ℝ)(hw:∀k,0≤w k)(A:K→Matrix I I ℂ):
    (weightedSchattenNorm p w A)^p=∑k:K,w k*(finiteSchatten p (A k))^p := by
  unfold weightedSchattenNorm
  rw [←Real.rpow_mul (Finset.sum_nonneg (fun k _=>mul_nonneg (hw k) (Real.rpow_nonneg (finiteSchatten_nonneg p _) _))),
    show (1/p)*p=1 by field_simp,Real.rpow_one]

lemma weightedSchattenNorm_eq_real {p:ℝ}(hp:0<p)(w:K→ℝ)(hw:∀k,0≤w k)(A:K→Matrix I I ℂ):
    weightedSchattenNorm p w A=finiteRealPNorm p (fun k=>w k^(1/p)*finiteSchatten p (A k)) := by
  unfold weightedSchattenNorm finiteRealPNorm
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hw k) _) (finiteSchatten_nonneg _ _)),
    Real.mul_rpow (Real.rpow_nonneg (hw k) _) (finiteSchatten_nonneg _ _),←Real.rpow_mul (hw k),
    show (1/p)*p=1 by field_simp,Real.rpow_one]

/-- Genuine weighted finite-cell Schatten Minkowski for arbitrary input
matrices, including zero-measure cells. -/
theorem weightedSchattenNorm_triangle {p:ℝ}(hp:1≤p)(w:K→ℝ)(hw:∀k,0≤w k)
    (A B:K→Matrix I I ℂ):
    weightedSchattenNorm p w (A+B)≤weightedSchattenNorm p w A+weightedSchattenNorm p w B := by
  have hp0:0<p:=zero_lt_one.trans_le hp
  let x:K→ℝ:=fun k=>w k^(1/p)*finiteSchatten p (A k)
  let y:K→ℝ:=fun k=>w k^(1/p)*finiteSchatten p (B k)
  rw [weightedSchattenNorm_eq_real hp0 w hw (A+B),weightedSchattenNorm_eq_real hp0 w hw A,
    weightedSchattenNorm_eq_real hp0 w hw B]
  change _≤finiteRealPNorm p x+finiteRealPNorm p y
  apply le_trans _ (finiteRealPNorm_triangle hp x y)
  unfold finiteRealPNorm
  apply Real.rpow_le_rpow (Finset.sum_nonneg (fun _ _=>Real.rpow_nonneg (abs_nonneg _) _)) _
    (by positivity:0≤1/p)
  apply Finset.sum_le_sum
  intro k hk
  have hx:0≤x k:=mul_nonneg (Real.rpow_nonneg (hw k) _) (finiteSchatten_nonneg _ _)
  have hy:0≤y k:=mul_nonneg (Real.rpow_nonneg (hw k) _) (finiteSchatten_nonneg _ _)
  change |w k^(1/p)*finiteSchatten p ((A+B) k)|^p≤|x k+y k|^p
  rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hw k) _) (finiteSchatten_nonneg _ _)),
    abs_of_nonneg (add_nonneg hx hy)]
  apply Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (hw k) _) (finiteSchatten_nonneg _ _)) _
    hp0.le
  change w k^(1/p)*finiteSchatten p (A k+B k)≤x k+y k
  unfold x y
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (finiteSchatten_triangle _ _ hp) (Real.rpow_nonneg (hw k) _)

end
end R407

end

/-! ## R407.ActualTraceNormTriangle -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
local instance (F:Finset Γ) : DecidableEq F := Classical.decEq _

def actualTracePNorm (p:ℝ)(T:OrbitOp (Γ:=Γ) D):ℝ :=
  (actualTraceMoment D hD p T).toReal^(1/p)

lemma actualTracePNorm_nonneg (p:ℝ)(T:OrbitOp (Γ:=Γ) D):0≤actualTracePNorm D hD p T:=
  Real.rpow_nonneg ENNReal.toReal_nonneg _

lemma actualTracePNorm_pow {p:ℝ}(hp:0<p)(T:OrbitOp (Γ:=Γ) D):
    (actualTracePNorm D hD p T)^p=(actualTraceMoment D hD p T).toReal := by
  unfold actualTracePNorm
  rw [←Real.rpow_mul ENNReal.toReal_nonneg,show (1/p)*p=1 by field_simp,Real.rpow_one]

lemma matrixCompression_add' {I:Type*}(v:I → orbitHilbert (Γ:=Γ) D)(T U:OrbitOp (Γ:=Γ) D):
    matrixCompression v (T+U)=matrixCompression v T+matrixCompression v U:=by
  ext i j
  simp [matrixCompression,inner_add_right]

lemma localAverageCompression_add' {I:Type*}(ι:I↪Γ)(S:localizedE d)(T U:OrbitOp (Γ:=Γ) D):
    localAverageCompression D hD S.val S.property.1 S.property.2 ι (T+U)=
      localAverageCompression D hD S.val S.property.1 S.property.2 ι T+
      localAverageCompression D hD S.val S.property.1 S.property.2 ι U :=
  matrixCompression_add' D _ _ _

section Weighted
variable {I K:Type*}[Fintype I][Fintype K]
lemma weightedMoment_eq {p:ℝ}(hp:0<p)(w:K→ℝ≥0∞)(hw:∀k,w k≠∞)(A:K→Matrix I I ℂ):
    (∑k:K,w k*ENNReal.ofReal ((finiteSchatten p (A k))^p))=
      ENNReal.ofReal ((weightedSchattenNorm p (fun k=>(w k).toReal) A)^p) := by
  rw [weightedSchattenNorm_pow hp _ (fun _=>ENNReal.toReal_nonneg),ENNReal.ofReal_sum_of_nonneg (fun k _=>mul_nonneg ENNReal.toReal_nonneg
    (Real.rpow_nonneg (finiteSchatten_nonneg p _) _))]
  apply Finset.sum_congr rfl
  intro k hk
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (hw k)]

lemma weightedNorm_le_of_moment_le {p:ℝ}(hp:0<p)(w:K→ℝ≥0∞)(hw:∀k,w k≠∞)(A:K→Matrix I I ℂ)
    {R:ℝ≥0∞}(hR:R≠∞)(h:∑k:K,w k*ENNReal.ofReal ((finiteSchatten p (A k))^p)≤R):
    weightedSchattenNorm p (fun k=>(w k).toReal) A≤R.toReal^(1/p) := by
  rw [weightedMoment_eq hp w hw A] at h
  have hh:=ENNReal.toReal_mono hR h
  have hn:=weightedSchattenNorm_nonneg p (fun k=>(w k).toReal) (fun _=>ENNReal.toReal_nonneg) A
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hn _)] at hh
  have he:=Real.rpow_le_rpow (Real.rpow_nonneg hn _) hh (by positivity:0≤1/p)
  rwa [←Real.rpow_mul hn,show p*(1/p)=1 by field_simp,Real.rpow_one] at he
end Weighted

section Global
theorem actualTraceMoment_add_finite_bound (T U:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (hU:U∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    {p:ℝ}(hp:1≤p)(ht:actualTraceMoment D hD p T≠∞)(hu:actualTraceMoment D hD p U≠∞):
    actualTraceMoment D hD p (T+U)≤ENNReal.ofReal ((actualTracePNorm D hD p T+actualTracePNorm D hD p U)^p) := by
  have hp0:0<p:=zero_lt_one.trans_le hp
  have hTU:T+U∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=by
    apply Set.mem_centralizer_iff.mpr
    intro B hB
    rw [mul_add,add_mul,Set.mem_centralizer_iff.mp hT B hB,Set.mem_centralizer_iff.mp hU B hB]
  obtain ⟨R,hR,hr,hrs,hRF,hRp⟩:=actual_strongStar_average_sequence D hD (T+U) hTU
  apply (actualTraceMoment_le_iSup_strongStar D hD atTop R (T+U)
    (by positivity:0≤‖T+U‖+1) hp0 (Eventually.of_forall hR) (by linarith) hr hrs).trans
  apply iSup_le
  intro n
  obtain ⟨q,hq⟩:=hRF n
  let E:=orbitExhaustionSet D n
  let hE:=orbitExhaustionSet_measurable D hD n
  let hEf:=orbitExhaustionSet_finite D n
  let F:=orbitExhaustionLabels (Γ:=Γ) n
  let ι:F↪Γ:=Function.Embedding.subtype (fun x=>x∈F)
  let W:=cornerCellLocalized D hD E hE hEf q
  let A:=averagingMatrixField D hD E hE hEf ι (T+U) q
  let B:=averagingMatrixField D hD E hE hEf ι T q
  let C:=averagingMatrixField D hD E hE hEf ι U q
  let w: q.range→ℝ≥0∞:=fun k=>volume (W k).val
  have hw:∀k,w k≠∞:=fun k=>(W k).property.2.ne
  have hWD(k:q.range):(W k).val⊆D:=fun _ hx=>(simpleCornerCell_sub D E q k hx).1
  have hDis:Pairwise (fun a b=>Disjoint (W a).val (W b).val):=simpleCornerCell_disjoint D E q
  have hB(k:q.range)(h0:w k≠0):B k=localAverageCompression D hD (W k).val (W k).property.1 (W k).property.2 ι T:=by
    unfold B averagingMatrixField
    rw [if_pos h0]
  have hC(k:q.range)(h0:w k≠0):C k=localAverageCompression D hD (W k).val (W k).property.1 (W k).property.2 ι U:=by
    unfold C averagingMatrixField
    rw [if_pos h0]
  have hA(k:q.range)(h0:w k≠0):A k=localAverageCompression D hD (W k).val (W k).property.1 (W k).property.2 ι (T+U):=by
    unfold A averagingMatrixField
    rw [if_pos h0]
  have hBbud:∑k:q.range,w k*ENNReal.ofReal ((finiteSchatten p (B k))^p)≤actualTraceMoment D hD p T:=
    partitionAverage_trace_budget D hD ι Finset.univ W hDis hWD T hT B (fun k _ hk=>hB k hk) hp
  have hCbud:∑k:q.range,w k*ENNReal.ofReal ((finiteSchatten p (C k))^p)≤actualTraceMoment D hD p U:=
    partitionAverage_trace_budget D hD ι Finset.univ W hDis hWD U hU C (fun k _ hk=>hC k hk) hp
  have hBn:=weightedNorm_le_of_moment_le hp0 w hw B ht hBbud
  have hCn:=weightedNorm_le_of_moment_le hp0 w hw C hu hCbud
  have hM:actualTraceMoment D hD p (R n)=∑k:q.range,w k*ENNReal.ofReal ((finiteSchatten p (B k+C k))^p) := by
    unfold actualTraceMoment
    rw [hq]
    change localizedTraceWeight D hD
      (cfc (fun t:ℝ=>t^(p/2)) (star (simpleBlockOp D hD ι (simpleCornerCell D E q) (simpleCornerCell_measurable D hD E hE q) A)*
        simpleBlockOp D hD ι (simpleCornerCell D E q) (simpleCornerCell_measurable D hD E hE q) A))=_
    rw [actual_simpleBlock_traceMoment D hD ι (simpleCornerCell D E q)
      (simpleCornerCell_measurable D hD E hE q) hDis A hp0 hWD (fun k=>(W k).property.2)]
    apply Finset.sum_congr rfl
    intro k hk
    change w k*ENNReal.ofReal ((finiteSchatten p (A k))^p)=_
    by_cases h0:w k=0
    · simp [h0]
    · rw [hA k h0,hB k h0,hC k h0,localAverageCompression_add' D hD ι (W k) T U]
  rw [hM]
  change (∑k:q.range,w k*ENNReal.ofReal ((finiteSchatten p ((B+C) k))^p))≤_
  rw [weightedMoment_eq hp0 w hw (B+C)]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow (weightedSchattenNorm_nonneg p _ (fun _=>ENNReal.toReal_nonneg) _) _ hp0.le
  exact (weightedSchattenNorm_triangle hp (fun k=>(w k).toReal) (fun _=>ENNReal.toReal_nonneg) B C).trans (add_le_add hBn hCn)

theorem actualTraceMoment_add_finite (T U:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (hU:U∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    {p:ℝ}(hp:1≤p)(ht:actualTraceMoment D hD p T≠∞)(hu:actualTraceMoment D hD p U≠∞):
    actualTraceMoment D hD p (T+U)≠∞ :=
  ((actualTraceMoment_add_finite_bound D hD T U hT hU hp ht hu).trans_lt ENNReal.ofReal_lt_top).ne

/-- Genuine noncommutative trace-Lp triangle on the bounded finite
trace-p core, proved using actual finite orthonormal averages and true
strong-star approximation. Not assumed as a structure field. -/
theorem actualTracePNorm_triangle (T U:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (hU:U∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    {p:ℝ}(hp:1≤p)(ht:actualTraceMoment D hD p T≠∞)(hu:actualTraceMoment D hD p U≠∞):
    actualTracePNorm D hD p (T+U)≤actualTracePNorm D hD p T+actualTracePNorm D hD p U := by
  have hp0:0<p:=zero_lt_one.trans_le hp
  have h:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (actualTraceMoment_add_finite_bound D hD T U hT hU hp ht hu)
  have hn:0≤actualTracePNorm D hD p T+actualTracePNorm D hD p U:=
    add_nonneg (actualTracePNorm_nonneg D hD p T) (actualTracePNorm_nonneg D hD p U)
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hn _)] at h
  have hh:=Real.rpow_le_rpow ENNReal.toReal_nonneg h (by positivity:0≤1/p)
  rwa [←Real.rpow_mul hn,show p*(1/p)=1 by field_simp,Real.rpow_one] at hh
end Global
end
end R407

end

/-! ## R407.ActualTraceNormCore -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 280000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

abbrev TrueOrbitVNSet := Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))

lemma actualTraceMoment_zero {p:ℝ}(hp:0<p):
    actualTraceMoment (Γ:=Γ) D hD p 0=0:=by
  unfold actualTraceMoment
  rw [actualCLMStarZero,zero_mul,cfc_apply_zero]
  simp [Real.zero_rpow (by positivity: p/2≠0),localizedTraceWeight]

/-- Actual CFC homogeneity under complex scalar multiplication, including
zero and infinite trace, from spectral scaling and true trace homogeneity. -/
theorem actualTraceMoment_smul (T:OrbitOp (Γ:=Γ) D)(c:ℂ){p:ℝ}(hp:0<p):
    actualTraceMoment D hD p (c•T)=ENNReal.ofReal (‖c‖^p)*actualTraceMoment D hD p T := by
  let B:=star T*T
  let f:ℝ→ℝ:=fun t=>t^(p/2)
  have hB:IsSelfAdjoint B:=IsSelfAdjoint.star_mul_self T
  have hB0:0≤B:=star_mul_self_nonneg T
  have hf:Continuous f:=Real.continuous_rpow_const (by positivity)
  have hScale:star (c•T)*(c•T)=((‖c‖^2:ℝ):ℂ)•B := by
    rw [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul]
    have he:star c*c=((‖c‖^2:ℝ):ℂ):=by
      rw [Complex.star_def,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
    rw [he]
  have hCfc:cfc f (((‖c‖^2:ℝ):ℂ)•B)=((‖c‖^p:ℝ):ℂ)•cfc f B := by
    have hs:cfc (fun t:ℝ=>‖c‖^2*t) B=(‖c‖^2:ℝ)•B:=cfc_const_mul_id _ B hB
    change cfc (fun t:ℝ=>‖c‖^2*t) B=((‖c‖^2:ℝ):ℂ)•B at hs
    rw [←hs,←cfc_comp' f (fun t:ℝ=>‖c‖^2*t) B hf.continuousOn (by fun_prop) hB]
    have hfun:cfc (fun t:ℝ=>f (‖c‖^2*t)) B=cfc (fun t=>‖c‖^p*f t) B:=by
      apply cfc_congr
      intro t ht
      have ht0:=spectrum_nonneg_of_nonneg hB0 ht
      change (‖c‖^2*t)^(p/2)=‖c‖^p*t^(p/2)
      rw [Real.mul_rpow (sq_nonneg _) ht0,←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg c)]
      congr 1
      norm_num <;> ring
    rw [hfun,cfc_const_mul _ _ _ hf.continuousOn]
    rfl
  unfold actualTraceMoment
  rw [hScale,hCfc,actual_real_smul_trace D hD _ (Real.rpow_nonneg (norm_nonneg _) _)]

theorem actualTracePNorm_smul (T:OrbitOp (Γ:=Γ) D)(c:ℂ){p:ℝ}(hp:0<p):
    actualTracePNorm D hD p (c•T)=‖c‖*actualTracePNorm D hD p T := by
  unfold actualTracePNorm
  rw [actualTraceMoment_smul D hD T c hp,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg,
    ←Real.rpow_mul (norm_nonneg c),show p*(1/p)=1 by field_simp,Real.rpow_one]

theorem actualTraceMoment_definite (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈TrueOrbitVNSet D hD){p:ℝ}(hp:0<p):
    actualTraceMoment D hD p T=0↔T=0 := by
  constructor
  · intro hz
    let B:=star T*T
    let A:=cfc (fun t:ℝ=>t^(p/2)) B
    have hB0:0≤B:=star_mul_self_nonneg T
    have hA0:0≤A:=cfc_nonneg (fun t ht=>Real.rpow_nonneg (spectrum_nonneg_of_nonneg hB0 ht) _)
    have hAm:A∈TrueOrbitVNSet D hD:=
      tensor_cfc_mem_of_bicommutant _ _ (actual_bicomm_mul _ (tensorVN_star_mem_general D hD T hT) hT)
        (IsSelfAdjoint.star_mul_self T) _ (Real.continuous_rpow_const (by positivity))
    have hAz:A=0:=localizedTraceWeight_faithful_positive D hD A hAm hA0 hz
    have hh:cfc (fun t:ℝ=>t^(2/p)) A=B := by
      unfold A
      rw [←cfc_comp' (fun t:ℝ=>t^(2/p)) (fun t:ℝ=>t^(p/2)) B
        (Real.continuous_rpow_const (by positivity)).continuousOn (Real.continuous_rpow_const (by positivity)).continuousOn
        (IsSelfAdjoint.of_nonneg hB0)]
      have he:cfc (fun t:ℝ=>(t^(p/2))^(2/p)) B=cfc (fun t:ℝ=>t) B:=by
        apply cfc_congr
        intro t ht
        change (t^(p/2))^(2/p)=t
        rw [←Real.rpow_mul (spectrum_nonneg_of_nonneg hB0 ht),show p/2*(2/p)=1 by field_simp,Real.rpow_one]
      rw [he,cfc_id' ℝ B (IsSelfAdjoint.of_nonneg hB0)]
    rw [hAz,cfc_apply_zero,Real.zero_rpow (by positivity:2/p≠0),map_zero] at hh
    apply ContinuousLinearMap.ext
    intro v
    have he:=actual_square_inner T v
    change Complex.re ⟪v,B v⟫_ℂ=‖T v‖^2 at he
    rw [←hh,_root_.zero_apply,inner_zero_right,Complex.zero_re] at he
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (T v)])
  · rintro rfl
    exact actualTraceMoment_zero D hD hp

theorem actualTracePNorm_definite (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈TrueOrbitVNSet D hD){p:ℝ}(hp:0<p)(hTf:actualTraceMoment D hD p T≠∞):
    actualTracePNorm D hD p T=0↔T=0 := by
  unfold actualTracePNorm
  rw [Real.rpow_eq_zero ENNReal.toReal_nonneg (by positivity:1/p≠0),ENNReal.toReal_eq_zero_iff]
  simp only [hTf,or_false,actualTraceMoment_definite D hD T hT hp]

theorem actualTraceMoment_unitary_left (T U:OrbitOp (Γ:=Γ) D)(hU:star U*U=1)(p:ℝ):
    actualTraceMoment D hD p (U*T)=actualTraceMoment D hD p T := by
  unfold actualTraceMoment
  rw [StarMul.star_mul,mul_assoc (star T),←mul_assoc (star U),hU,one_mul]

theorem actualTraceMoment_star (T:OrbitOp (Γ:=Γ) D)(hT:T∈TrueOrbitVNSet D hD){p:ℝ}(hp:0<p):
    actualTraceMoment D hD p (star T)=actualTraceMoment D hD p T := by
  unfold actualTraceMoment
  rw [star_star,←localizedTraceWeight_power_cycle D hD T hT (by positivity:p/2>0)]

theorem actualTraceMoment_unitary_right (T U:OrbitOp (Γ:=Γ) D)
    (hT:T∈TrueOrbitVNSet D hD)(hUm:U∈TrueOrbitVNSet D hD)(hU:U*star U=1){p:ℝ}(hp:0<p):
    actualTraceMoment D hD p (T*U)=actualTraceMoment D hD p T := by
  rw [←actualTraceMoment_star D hD (T*U) (actual_bicomm_mul _ hT hUm) hp,StarMul.star_mul,
    actualTraceMoment_unitary_left D hD (star T) (star U) (by rw [star_star,hU]),
    actualTraceMoment_star D hD T hT hp]

lemma trueOrbitVN_add (T U:OrbitOp (Γ:=Γ) D)(hT:T∈TrueOrbitVNSet D hD)(hU:U∈TrueOrbitVNSet D hD):
    T+U∈TrueOrbitVNSet D hD:=by
  apply Set.mem_centralizer_iff.mpr
  intro B hB
  rw [mul_add,add_mul,Set.mem_centralizer_iff.mp hT B hB,Set.mem_centralizer_iff.mp hU B hB]

lemma trueOrbitVN_smul (T:OrbitOp (Γ:=Γ) D)(hT:T∈TrueOrbitVNSet D hD)(c:ℂ):
    c•T∈TrueOrbitVNSet D hD:=by
  apply Set.mem_centralizer_iff.mpr
  intro B hB
  rw [mul_smul_comm,smul_mul_assoc,Set.mem_centralizer_iff.mp hT B hB]

lemma trueOrbitVN_one : (1:OrbitOp (Γ:=Γ) D)∈TrueOrbitVNSet D hD:=by
  apply Set.mem_centralizer_iff.mpr
  simp

/-- The actual bounded finite trace-p members form a concrete complex
submodule of the genuine group VN operators. -/
def trueTraceLpSubmodule (p:ℝ)(hp:1≤p):Submodule ℂ (OrbitOp (Γ:=Γ) D) where
  carrier:={T|T∈TrueOrbitVNSet D hD∧actualTraceMoment D hD p T≠∞}
  zero_mem':=⟨by apply Set.mem_centralizer_iff.mpr;simp,
    by rw [actualTraceMoment_zero D hD (zero_lt_one.trans_le hp)];exact ENNReal.zero_ne_top⟩
  add_mem':=by
    intro T U hT hU
    exact ⟨trueOrbitVN_add D hD T U hT.1 hU.1,actualTraceMoment_add_finite D hD T U hT.1 hU.1 hp hT.2 hU.2⟩
  smul_mem':=by
    intro c T hT
    exact ⟨trueOrbitVN_smul D hD T hT.1 c,by
      rw [actualTraceMoment_smul D hD T c (zero_lt_one.trans_le hp)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT.2⟩

def ActualTraceLpCore (p:ℝ)[Fact (1≤p)]:Type _ :=
  trueTraceLpSubmodule (Γ:=Γ) D hD p (Fact.out:(1:ℝ)≤p)

instance (p:ℝ)[Fact (1≤p)]:AddCommGroup (ActualTraceLpCore (Γ:=Γ) D hD p):=
  inferInstanceAs (AddCommGroup (trueTraceLpSubmodule D hD p (Fact.out:(1:ℝ)≤p)))
instance (p:ℝ)[Fact (1≤p)]:Module ℂ (ActualTraceLpCore (Γ:=Γ) D hD p):=
  inferInstanceAs (Module ℂ (trueTraceLpSubmodule D hD p (Fact.out:(1:ℝ)≤p)))
instance (p:ℝ)[Fact (1≤p)]:Norm (ActualTraceLpCore (Γ:=Γ) D hD p):=
  ⟨fun a=>actualTracePNorm D hD p a.val⟩

def actualTraceNormedCore (p:ℝ)[Fact (1≤p)]:NormedSpace.Core ℂ (ActualTraceLpCore (Γ:=Γ) D hD p) where
  norm_nonneg a:=actualTracePNorm_nonneg D hD p a.val
  norm_smul c a:=actualTracePNorm_smul D hD a.val c (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p))
  norm_triangle a b:=actualTracePNorm_triangle D hD a.val b.val a.property.1 b.property.1 (Fact.out:(1:ℝ)≤p) a.property.2 b.property.2
  norm_eq_zero_iff a:=by
    change actualTracePNorm D hD p a.val=0↔a=0
    rw [actualTracePNorm_definite D hD a.val a.property.1 (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)) a.property.2]
    exact ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩

instance (p:ℝ)[Fact (1≤p)]:NormedAddCommGroup (ActualTraceLpCore (Γ:=Γ) D hD p):=
  NormedAddCommGroup.ofCore (actualTraceNormedCore D hD p)
instance (p:ℝ)[Fact (1≤p)]:NormedSpace ℂ (ActualTraceLpCore (Γ:=Γ) D hD p):=
  NormedSpace.ofCore (actualTraceNormedCore D hD p)

abbrev ActualTraceLpCompletion (p:ℝ)[Fact (1≤p)]:Type _ :=
  UniformSpace.Completion (ActualTraceLpCore (Γ:=Γ) D hD p)

end
end R407

end

/-! ## R407.ActualProjectionContract -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 260000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

lemma actualTracePNorm_star (T:OrbitOp (Γ:=Γ) D)(hT:T∈TrueOrbitVNSet D hD){p:ℝ}(hp:0<p):
    actualTracePNorm D hD p (star T)=actualTracePNorm D hD p T := by
  unfold actualTracePNorm
  rw [actualTraceMoment_star D hD T hT hp]

/-- True projection left action is contractive for all p≥1 in the
genuine Plancherel trace norm, by unitary averaging rather than any
unproved operator-monotonicity of arbitrary spectral powers. -/
theorem actualTraceProjection_left (P T:OrbitOp (Γ:=Γ) D)
    (hP:P∈TrueOrbitVNSet D hD)(hT:T∈TrueOrbitVNSet D hD)
    (hP2:P^2=P)(hPs:IsSelfAdjoint P){p:ℝ}(hp:1≤p)(hTf:actualTraceMoment D hD p T≠∞):
    actualTraceMoment D hD p (P*T)≠∞ ∧ actualTracePNorm D hD p (P*T)≤actualTracePNorm D hD p T := by
  let U:OrbitOp (Γ:=Γ) D:=(2:ℂ)•P-1
  have hUm:U∈TrueOrbitVNSet D hD:=by
    apply Set.mem_centralizer_iff.mpr
    intro B hB
    change B*((2:ℂ)•P-1)=((2:ℂ)•P-1)*B
    rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,Set.mem_centralizer_iff.mp hP B hB]
  have hUs:star U=U:=by unfold U;rw [actualCLMStarSub,actualCLMStarOne,star_smul,hPs.star_eq];simp
  have hU:star U*U=1:=by
    rw [hUs]
    unfold U
    simp only [sub_mul,mul_sub,one_mul,mul_one,mul_smul_comm,smul_mul_assoc,smul_smul]
    rw [←pow_two,hP2]
    module
  have he:P*T=((1/2:ℂ))•(T+U*T):=by
    unfold U
    rw [sub_mul,one_mul,smul_mul_assoc]
    module
  have hUT:=actual_bicomm_mul _ hUm hT
  have hm:=actualTraceMoment_unitary_left D hD T U hU p
  have hn:actualTracePNorm D hD p (U*T)=actualTracePNorm D hD p T:=by
    unfold actualTracePNorm
    rw [hm]
  have hF:=actualTraceMoment_add_finite D hD T (U*T) hT hUT hp hTf (hm.symm ▸ hTf)
  have hp0:0<p:=zero_lt_one.trans_le hp
  constructor
  · rw [he,actualTraceMoment_smul D hD _ _ hp0]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF
  · rw [he,actualTracePNorm_smul D hD _ _ hp0]
    have ht:=actualTracePNorm_triangle D hD T (U*T) hT hUT hp hTf (hm.symm ▸ hTf)
    rw [hn] at ht
    have hhalf:‖(1/2:ℂ)‖=1/2:=by norm_num [norm_div]
    rw [hhalf]
    linarith

theorem actualTraceProjection_right (P T:OrbitOp (Γ:=Γ) D)
    (hP:P∈TrueOrbitVNSet D hD)(hT:T∈TrueOrbitVNSet D hD)
    (hP2:P^2=P)(hPs:IsSelfAdjoint P){p:ℝ}(hp:1≤p)(hTf:actualTraceMoment D hD p T≠∞):
    actualTraceMoment D hD p (T*P)≠∞ ∧ actualTracePNorm D hD p (T*P)≤actualTracePNorm D hD p T := by
  have hp0:0<p:=zero_lt_one.trans_le hp
  have hs:=tensorVN_star_mem_general D hD T hT
  have hh:=actualTraceProjection_left D hD P (star T) hP hs hP2 hPs hp
    (by rw [actualTraceMoment_star D hD T hT hp0];exact hTf)
  have he:=actualTraceMoment_star D hD (T*P) (actual_bicomm_mul _ hT hP) hp0
  have hn:=actualTracePNorm_star D hD (T*P) (actual_bicomm_mul _ hT hP) hp0
  rw [StarMul.star_mul,hPs.star_eq] at he hn
  rw [he,hn,actualTracePNorm_star D hD T hT hp0] at hh
  exact hh

end
end R407

end

/-! ## R407.ActualContinuousCutoff -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000

/-- The continuous high-pass cutoff and its lower-threshold positive
support carrier. The latter is exactly one wherever the former is nonzero. -/
def traceHighPass (n:ℕ)(t:ℝ):ℝ:=min 1 (max 0 (((n:ℝ)+1)*t-1))
def traceHighCarrier (n:ℕ)(t:ℝ):ℝ:=min 1 (max 0 (2*((n:ℝ)+1)*t-1))
lemma traceHighPass_cont (n:ℕ):Continuous (traceHighPass n):=by unfold traceHighPass;fun_prop
lemma traceHighCarrier_cont (n:ℕ):Continuous (traceHighCarrier n):=by unfold traceHighCarrier;fun_prop
lemma traceHighPass_nonneg (n:ℕ)(t:ℝ):0≤traceHighPass n t:=le_min (by norm_num) (le_max_left _ _)
lemma traceHighPass_le_one (n:ℕ)(t:ℝ):traceHighPass n t≤1:=min_le_left _ _
lemma traceHighCarrier_nonneg (n:ℕ)(t:ℝ):0≤traceHighCarrier n t:=le_min (by norm_num) (le_max_left _ _)
lemma traceHighCarrier_le_one (n:ℕ)(t:ℝ):traceHighCarrier n t≤1:=min_le_left _ _
lemma traceHighPass_zero (n:ℕ):traceHighPass n 0=0:=by simp [traceHighPass]
lemma traceHighCarrier_zero (n:ℕ):traceHighCarrier n 0=0:=by simp [traceHighCarrier]
lemma traceHighPass_mono (t:ℝ)(ht:0≤t):Monotone (fun n=>traceHighPass n t) := by
  intro i j hij
  unfold traceHighPass
  apply min_le_min_left
  apply max_le_max_left
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_right _ ht
  exact add_le_add_left (Nat.cast_le.mpr hij) _

lemma traceHighPass_eventually_one {t:ℝ}(ht:0<t):∀ᶠ n:ℕ in atTop,traceHighPass n t=1 := by
  filter_upwards [eventually_ge_atTop ⌈(2/t:ℝ)⌉₊] with n hn
  have hn':2/t≤(n:ℝ):=(Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hmul:= (div_le_iff₀ ht).mp hn'
  unfold traceHighPass
  exact min_eq_left ((by linarith [mul_nonneg ht.le (show 0≤(1:ℝ) by norm_num)]:1≤((n:ℝ)+1)*t-1).trans (le_max_right _ _))

lemma traceHighCarrier_mul_pass (n:ℕ)(t:ℝ):
    traceHighCarrier n t*traceHighPass n t=traceHighPass n t := by
  by_cases h:((n:ℝ)+1)*t≤1
  · have he:traceHighPass n t=0:=by unfold traceHighPass;rw [max_eq_left (by linarith)];norm_num
    rw [he,mul_zero]
  · have he:traceHighCarrier n t=1:=by
      unfold traceHighCarrier
      exact min_eq_left ((by nlinarith:1≤2*((n:ℝ)+1)*t-1).trans (le_max_right _ _))
    rw [he,one_mul]

lemma traceHighCarrier_bound {r:ℝ}(hr:0<r)(n:ℕ){t:ℝ}(ht:0≤t):
    traceHighCarrier n t≤(2*((n:ℝ)+1))^r*t^r := by
  let L:ℝ:=2*((n:ℝ)+1)
  have hL:0<L:=by unfold L;positivity
  by_cases h:L*t≤1
  · have he:traceHighCarrier n t=0:=by change min 1 (max 0 (L*t-1))=0;rw [max_eq_left (by linarith)];norm_num
    rw [he]
    exact mul_nonneg (Real.rpow_nonneg hL.le _) (Real.rpow_nonneg ht _)
  · apply (traceHighCarrier_le_one n t).trans
    change 1≤L^r*t^r
    rw [←Real.mul_rpow hL.le ht]
    exact (Real.one_rpow r).symm.le.trans (Real.rpow_le_rpow zero_le_one (le_of_lt (lt_of_not_ge h)) hr.le)

section Operators
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

/-- Exact spectral formula for composition of a true operator with
a continuous function of its actual T*T. Handles all real p>0. -/
theorem traceMoment_mul_right_cfc (T:OrbitOp (Γ:=Γ) D)(g:ℝ→ℝ)(hg:Continuous g){p:ℝ}(hp:0<p):
    actualTraceMoment D hD p (T*cfc g (star T*T))=
      localizedTraceWeight D hD (cfc (fun t:ℝ=>t^(p/2)*|g t|^p) (star T*T)) := by
  let B:=star T*T
  let Q:=cfc g B
  have hB:0≤B:=star_mul_self_nonneg T
  have hQs:IsSelfAdjoint Q:=cfc_predicate _ _
  have hComm:Commute Q B:=(commute_real_cfc B B (IsSelfAdjoint.of_nonneg hB) (Commute.refl B) g hg).symm
  have hprod:star (T*Q)*(T*Q)=cfc (fun t:ℝ=>t*g t*g t) B:=by
    rw [StarMul.star_mul,hQs.star_eq,←mul_assoc (Q*star T),mul_assoc Q (star T) T]
    change (Q*B)*Q=_
    rw [hComm.eq]
    unfold Q
    calc
      B*cfc g B*cfc g B=cfc (fun t:ℝ=>t) B*cfc g B*cfc g B:=by rw [cfc_id' ℝ B (IsSelfAdjoint.of_nonneg hB)]
      _=cfc (fun t:ℝ=>t*g t) B*cfc g B:=by rw [cfc_mul (fun t:ℝ=>t) g B continuous_id.continuousOn hg.continuousOn]
      _=_:= (cfc_mul (fun t:ℝ=>t*g t) g B (continuous_id.mul hg).continuousOn hg.continuousOn).symm
  unfold actualTraceMoment
  change localizedTraceWeight D hD (cfc (fun t:ℝ=>t^(p/2)) (star (T*Q)*(T*Q)))=_
  rw [hprod,←cfc_comp' (fun t:ℝ=>t^(p/2)) (fun t:ℝ=>t*g t*g t) B
    (Real.continuous_rpow_const (by positivity)).continuousOn ((continuous_id.mul hg).mul hg).continuousOn
    (IsSelfAdjoint.of_nonneg hB)]
  congr 1
  apply cfc_congr
  intro t ht
  have ht0:=spectrum_nonneg_of_nonneg hB ht
  change (t*g t*g t)^(p/2)=t^(p/2)*|g t|^p
  rw [show t*g t*g t=t*(g t)^2 by ring,←sq_abs,Real.mul_rpow ht0 (sq_nonneg _),
    ←Real.rpow_natCast,←Real.rpow_mul (abs_nonneg _)]
  congr 1
  norm_num <;> ring

lemma cutoffTraceMoment_finite (T:OrbitOp (Γ:=Γ) D)
    {p:ℝ}(hp:0<p)(ht:actualTraceMoment D hD p T≠∞)(n:ℕ):
    actualTraceMoment D hD p (T*cfc (traceHighPass n) (star T*T))≠∞ := by
  rw [traceMoment_mul_right_cfc D hD T _ (traceHighPass_cont n) hp]
  apply ne_of_lt
  apply lt_of_le_of_lt _ (lt_top_iff_ne_top.mpr ht)
  apply actual_trace_mono_order D hD
  have hf:Continuous (fun t:ℝ=>t^(p/2)*|traceHighPass n t|^p):=
    (Real.continuous_rpow_const (by positivity)).mul ((Real.continuous_rpow_const hp.le).comp
      (continuous_abs.comp (traceHighPass_cont n)))
  apply (cfc_le_iff _ _ _ hf.continuousOn (Real.continuous_rpow_const (by positivity)).continuousOn
    (IsSelfAdjoint.star_mul_self T)).mpr
  intro t ht'
  have ht0:=spectrum_nonneg_of_nonneg (star_mul_self_nonneg T) ht'
  have hg:|traceHighPass n t|^p≤1:=by
    rw [←Real.one_rpow p,abs_of_nonneg (traceHighPass_nonneg n t)]
    exact Real.rpow_le_rpow (traceHighPass_nonneg n t) (traceHighPass_le_one n t) hp.le
  exact mul_le_of_le_one_right (Real.rpow_nonneg ht0 _) hg

/-- A sequence of genuine continuous high-pass cutoffs tends to the
original T in actual trace-p norm, all p>0 whenever the original trace
moment is finite. This does not assume a Borel projection calculus. -/
theorem cutoffTraceMoment_error_tendsto (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    {p:ℝ}(hp:0<p)(ht:actualTraceMoment D hD p T≠∞):
    Tendsto (fun n:ℕ=>actualTraceMoment D hD p (T-T*cfc (traceHighPass n) (star T*T))) atTop (𝓝 0) := by
  let B:=star T*T
  have hB:0≤B:=star_mul_self_nonneg T
  let f:ℝ→ℝ:=fun t=>t^(p/2)
  let g(n:ℕ)(t:ℝ):ℝ:=1-traceHighPass n t
  let k(n:ℕ)(t:ℝ):ℝ:=f t*|g n t|^p
  let h(n:ℕ)(t:ℝ):ℝ:=f t-k n t
  have hf:Continuous f:=Real.continuous_rpow_const (by positivity)
  have hg(n:ℕ):Continuous (g n):=continuous_const.sub (traceHighPass_cont n)
  have hk(n:ℕ):Continuous (k n):=hf.mul ((Real.continuous_rpow_const hp.le).comp (continuous_abs.comp (hg n)))
  have hh(n:ℕ):Continuous (h n):=hf.sub (hk n)
  have hg0(n:ℕ)(t:ℝ):0≤g n t:=sub_nonneg.mpr (traceHighPass_le_one n t)
  have hg1(n:ℕ)(t:ℝ):g n t≤1:=sub_le_self _ (traceHighPass_nonneg n t)
  have hm(i j:ℕ)(hij:i≤j)(t:ℝ)(ht':t∈spectrum ℝ B):h i t≤h j t:=by
    unfold h k
    have ht0:=spectrum_nonneg_of_nonneg hB ht'
    have hsub:g j t≤g i t:=sub_le_sub_left (traceHighPass_mono t ht0 hij) _
    rw [abs_of_nonneg (hg0 j t),abs_of_nonneg (hg0 i t)]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hg0 j t) hsub hp.le) (Real.rpow_nonneg ht0 _)) _
  have hpoint(t:ℝ)(ht':t∈spectrum ℝ B):Tendsto (fun n=>h n t) atTop (𝓝 (f t)) := by
    have ht0:=spectrum_nonneg_of_nonneg hB ht'
    by_cases hz:t=0
    · subst t
      simp [h,k,f,Real.zero_rpow (show p/2≠0 by positivity),tendsto_const_nhds]
    · apply tendsto_const_nhds.congr'
      filter_upwards [traceHighPass_eventually_one (lt_of_le_of_ne ht0 (Ne.symm hz))] with n hn
      simp [h,k,g,hn,Real.zero_rpow hp.ne']
  have hlim:=actual_trace_cfc_monotone_limit D hD B (IsSelfAdjoint.of_nonneg hB) h f hh hf hm hpoint
  have hBm:B∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
    actual_bicomm_mul _ (tensorVN_star_mem_general D hD T hT) hT
  have heq(n:ℕ):actualTraceMoment D hD p (T-T*cfc (traceHighPass n) B)=localizedTraceWeight D hD (cfc (k n) B) := by
    have he:T-T*cfc (traceHighPass n) B=T*cfc (g n) B:=by
      unfold g
      rw [cfc_sub (fun _:ℝ=>1) (traceHighPass n) B continuous_const.continuousOn (traceHighPass_cont n).continuousOn,
        cfc_const 1 B (IsSelfAdjoint.of_nonneg hB),map_one,mul_sub,mul_one]
    rw [he]
    exact traceMoment_mul_right_cfc D hD T (g n) (hg n) hp
  have hposK(n:ℕ):0≤cfc (k n) B:=cfc_nonneg (fun t ht'=>mul_nonneg
    (Real.rpow_nonneg (spectrum_nonneg_of_nonneg hB ht') _) (Real.rpow_nonneg (abs_nonneg _) _))
  have hposH(n:ℕ):0≤cfc (h n) B:=by
    apply cfc_nonneg
    intro t ht'
    unfold h k f
    rw [abs_of_nonneg (hg0 n t)]
    exact sub_nonneg.mpr (mul_le_of_le_one_right (Real.rpow_nonneg (spectrum_nonneg_of_nonneg hB ht') _)
      (by rw [←Real.one_rpow p];exact Real.rpow_le_rpow (hg0 n t) (hg1 n t) hp.le))
  have hEq(n:ℕ):localizedTraceWeight D hD (cfc f B)=
      localizedTraceWeight D hD (cfc (h n) B)+localizedTraceWeight D hD (cfc (k n) B) := by
    have he:cfc (h n) B+cfc (k n) B=cfc f B:=by
      rw [←cfc_add B (h n) (k n) (hh n).continuousOn (hk n).continuousOn]
      apply cfc_congr
      intro t ht'
      change (f t-k n t)+k n t=f t
      ring
    rw [←he]
    exact localizedTraceWeight_add D hD _ _
      (tensor_cfc_mem_of_bicommutant _ B hBm (IsSelfAdjoint.of_nonneg hB) _ (hh n))
      (tensor_cfc_mem_of_bicommutant _ B hBm (IsSelfAdjoint.of_nonneg hB) _ (hk n))
      (fun v=>actual_positive_quad _ (hposH n) v) (fun v=>actual_positive_quad _ (hposK n) v)
  have he(n:ℕ):localizedTraceWeight D hD (cfc (k n) B)=localizedTraceWeight D hD (cfc f B)-localizedTraceWeight D hD (cfc (h n) B) := by
    rw [hEq n]
    have hfin:localizedTraceWeight D hD (cfc (h n) B)≠∞:=by
      intro htop
      have ht':localizedTraceWeight D hD (cfc f B)≠∞:=ht
      rw [hEq n,htop,top_add] at ht'
      exact ht' rfl
    exact (ENNReal.add_sub_cancel_left hfin).symm
  change Tendsto (fun n:ℕ=>actualTraceMoment D hD p (T-T*cfc (traceHighPass n) B)) atTop (𝓝 0)
  simp_rw [heq,he]
  have ht':localizedTraceWeight D hD (cfc f B)≠∞:=ht
  have hfinal:=ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl ht')
  simpa only [tsub_self] using hfinal

end Operators
end
end R407

end

/-! ## R407.ActualSupportedMoments -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

lemma spectral_power_bound (B:OrbitOp (Γ:=Γ) D)(hB:0≤B){r M:ℝ}(hr:0<r)(hM:‖B‖≤M)
    (t:ℝ)(ht:t∈spectrum ℝ B):
    t^r≤M^r := by
  have hnorm:‖t‖≤‖B‖:=IsometricContinuousFunctionalCalculus.norm_spectrum_le B ht (IsSelfAdjoint.of_nonneg hB)
  have ht0:=spectrum_nonneg_of_nonneg hB ht
  rw [Real.norm_eq_abs,abs_of_nonneg ht0] at hnorm
  exact Real.rpow_le_rpow ht0 (hnorm.trans hM) hr.le

lemma supported_square_eq (Y Q:OrbitOp (Γ:=Γ) D)(hQ:0≤Q)(hYQ:Y*Q=Y):
    Q*(star Y*Y)=star Y*Y := by
  have he:=congrArg star hYQ
  rw [StarMul.star_mul,(IsSelfAdjoint.of_nonneg hQ).star_eq] at he
  rw [←mul_assoc,he]

/-- Finite trace positive support carrier gives a genuine trace-p
moment bound, with no support projection calculus. -/
theorem supportedMoment_bound (Y Q:OrbitOp (Γ:=Γ) D)
    (hQ:0≤Q)(hYQ:Y*Q=Y){p:ℝ}(hp:0<p):
    actualTraceMoment D hD p Y≤ENNReal.ofReal (‖Y‖^p)*localizedTraceWeight D hD Q := by
  let B:=star Y*Y
  have hB:0≤B:=star_mul_self_nonneg Y
  have hM:‖B‖≤‖Y‖^2:=by
    unfold B
    have he:‖star Y‖=‖Y‖:=ContinuousLinearMap.adjoint.norm_map _
    exact (norm_mul_le _ _).trans (by rw [he,pow_two])
  have he:cfc (fun t:ℝ=>t^(p/2)) B≤((‖Y‖^p:ℝ):ℂ)•Q := by
    apply actual_cfc_support_bound B Q hB hQ (supported_square_eq D Y Q hQ hYQ)
      _ (Real.continuous_rpow_const (by positivity)) (Real.zero_rpow (by positivity:p/2≠0))
    intro t ht
    have h:=spectral_power_bound D B hB (show 0<p/2 by linarith) hM t ht
    rw [←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)] at h
    norm_num at h
    rw [show (2:ℝ)*(p/2)=p by ring] at h
    exact h
  exact (actual_trace_mono_order D hD _ _ he).trans_eq
    (actual_real_smul_trace D hD _ (Real.rpow_nonneg (norm_nonneg _) _) Q)

def supportFactor (n:ℕ)(t:ℝ):ℝ:=max t 0/(max t 0+1/((n:ℝ)+1))
lemma supportFactor_cont (n:ℕ):Continuous (supportFactor n) := by
  unfold supportFactor
  exact (continuous_id.max continuous_const).div (by fun_prop)
    (fun x=>by have h:0≤ max x 0:=le_max_right _ _;positivity)
lemma supportFactor_zero (n:ℕ):supportFactor n 0=0:=by simp [supportFactor]
lemma supportFactor_nonneg (n:ℕ)(t:ℝ):0≤ supportFactor n t:=by
  unfold supportFactor;have h:0≤ max t 0:=le_max_right _ _;positivity
lemma supportFactor_le_one (n:ℕ)(t:ℝ):supportFactor n t≤1:=by
  unfold supportFactor
  have h:0≤ max t 0:=le_max_right _ _
  apply (div_le_one (by positivity)).mpr
  exact le_add_of_nonneg_right (by positivity)

/-- Quantitative small spectral moment for p∈(0,2], uniformly on all
genuine bounded operators with a positive finite-support trace carrier.
The proof uses scalar splitting and regularized positive powers. -/
theorem supportedMoment_small_le (Y Q:OrbitOp (Γ:=Γ) D)
    (hY:Y∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (hQ:0≤Q)(hYQ:Y*Q=Y){p η:ℝ}(hp:0<p)(hp2:p≤2)(hη:0<η):
    actualTraceMoment D hD p Y≤
      ENNReal.ofReal (η^(p/2))*localizedTraceWeight D hD Q+
      ENNReal.ofReal (η^(p/2-1))*actualTraceMoment D hD 2 Y := by
  let B:=star Y*Y
  let r:=p/2
  have hr:0<r:=by unfold r;linarith
  have hr1:r≤1:=by unfold r;linarith
  have hB:0≤B:=star_mul_self_nonneg Y
  have hBm:B∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
    actual_bicomm_mul _ (tensorVN_star_mem_general D hD Y hY) hY
  let R(n:ℕ):=cfc (fun t:ℝ=>t*cycleRegularizer r n t) B
  let U(n:ℕ):=cfc (supportFactor n) B
  have hpU(n:ℕ):0≤U n:=cfc_nonneg (fun t _=>supportFactor_nonneg n t)
  have hU(n:ℕ):U n≤Q:=by
    have he:=actual_cfc_support_bound B Q hB hQ (supported_square_eq D Y Q hQ hYQ)
      (supportFactor n) (supportFactor_cont n) (supportFactor_zero n) (C:=1)
      (fun t _=>supportFactor_le_one n t)
    simpa only [Complex.ofReal_one,one_smul] using he
  have hR(n:ℕ):R n≤((η^r:ℝ):ℂ)•U n+((η^(r-1):ℝ):ℂ)•B := by
    have he:cfc (fun t:ℝ=>η^r*supportFactor n t+η^(r-1)*t) B=
        ((η^r:ℝ):ℂ)•U n+((η^(r-1):ℝ):ℂ)•B := by
      rw [cfc_add B (fun t:ℝ=>η^r*supportFactor n t) (fun t:ℝ=>η^(r-1)*t) (continuous_const.mul (supportFactor_cont n)).continuousOn
        (continuous_const.mul continuous_id).continuousOn,
        cfc_const_mul _ _ _ (supportFactor_cont n).continuousOn,
        cfc_const_mul_id _ B (IsSelfAdjoint.of_nonneg hB)]
      rfl
    rw [←he]
    apply (cfc_le_iff _ _ B (continuous_id.mul (cycleRegularizer_continuous hr n)).continuousOn
      ((continuous_const.mul (supportFactor_cont n)).add (continuous_const.mul continuous_id)).continuousOn
      (IsSelfAdjoint.of_nonneg hB)).mpr
    intro t ht
    have ht0:=spectrum_nonneg_of_nonneg hB ht
    have hEq:t*cycleRegularizer r n t=t^r*supportFactor n t:=by
      unfold cycleRegularizer supportFactor
      rw [max_eq_left ht0]
      ring
    change t*cycleRegularizer r n t≤η^r*supportFactor n t+η^(r-1)*t
    rw [hEq]
    by_cases htη:t≤η
    · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht0 htη hr.le) (supportFactor_nonneg n t)).trans
        (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hη.le _) ht0))
    · have hRpow:t^r≤η^(r-1)*t:=by
        have htpos:0<t:=hη.trans (lt_of_not_ge htη)
        calc
          t^r=t^(r-1)*t := by
            calc
              _=t^((r-1)+1):=by ring_nf
              _=t^(r-1)*t:=by rw [Real.rpow_add htpos,Real.rpow_one]
          _≤_:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hη (le_of_lt (lt_of_not_ge htη)) (sub_nonpos.mpr hr1)) ht0
      exact ((mul_le_of_le_one_right (Real.rpow_nonneg ht0 _) (supportFactor_le_one n t)).trans hRpow).trans
        (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hη.le _) (supportFactor_nonneg n t)))
  have hB2:actualTraceMoment D hD 2 Y=localizedTraceWeight D hD B:=by
    unfold actualTraceMoment
    rw [show (2:ℝ)/2=1 by norm_num]
    simp_rw [Real.rpow_one]
    rw [cfc_id' ℝ B (IsSelfAdjoint.of_nonneg hB)]
  have hTr(n:ℕ):localizedTraceWeight D hD (R n)≤
      ENNReal.ofReal (η^r)*localizedTraceWeight D hD Q+ENNReal.ofReal (η^(r-1))*localizedTraceWeight D hD B := by
    have hUmem:U n∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
      tensor_cfc_mem_of_bicommutant _ B hBm (IsSelfAdjoint.of_nonneg hB) _ (supportFactor_cont n)
    have hu:((η^r:ℝ):ℂ)•U n∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
      trueOrbitVN_smul D hD _ hUmem _
    have hb:((η^(r-1):ℝ):ℂ)•B∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
      trueOrbitVN_smul D hD _ hBm _
    apply (actual_trace_mono_order D hD _ _ (hR n)).trans
    rw [localizedTraceWeight_add D hD _ _ hu hb]
    · rw [actual_real_smul_trace D hD _ (Real.rpow_nonneg hη.le _) _,
        actual_real_smul_trace D hD _ (Real.rpow_nonneg hη.le _) _]
      exact add_le_add (mul_le_mul_right (actual_trace_mono_order D hD _ _ (hU n)) _) le_rfl
    · intro v
      rw [_root_.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
      exact mul_nonneg (Real.rpow_nonneg hη.le _) (actual_positive_quad _ (hpU n) _)
    · intro v
      rw [_root_.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
      exact mul_nonneg (Real.rpow_nonneg hη.le _) (actual_positive_quad _ hB _)
  have hlim:=cycleRegularized_cfc_tendsto B hB hr
  have hl:localizedTraceWeight D hD (cfc (fun t:ℝ=>t^r) B)≤⨆n,localizedTraceWeight D hD (R n) :=
    localizedTraceWeight_le_iSup_strong atTop D hD _ _ (fun v=>
      ((ContinuousLinearMap.apply ℂ (orbitHilbert (Γ:=Γ) D) v).continuous.continuousAt.tendsto.comp hlim))
  rw [hB2]
  exact hl.trans (iSup_le hTr)

/-- Large spectral moments are controlled by the actual operator norm
and the trace-square, with no support assumption. -/
theorem largeMoment_le_square (Y:OrbitOp (Γ:=Γ) D){p M:ℝ}(hp:2≤p)(hM:‖Y‖≤M):
    actualTraceMoment D hD p Y≤ENNReal.ofReal ((M^2+1)^(p/2-1))*actualTraceMoment D hD 2 Y := by
  let B:=star Y*Y
  let r:=p/2
  have hr:0<r:=by unfold r;linarith
  have hB:0≤B:=star_mul_self_nonneg Y
  have hM0:0≤M:=(norm_nonneg _).trans hM
  have hN:‖B‖≤M^2:=by
    unfold B
    have he:‖star Y‖=‖Y‖:=ContinuousLinearMap.adjoint.norm_map _
    exact (norm_mul_le _ _).trans (by rw [he,pow_two];exact mul_le_mul hM hM (norm_nonneg _) hM0)
  have he:cfc (fun t:ℝ=>t^r) B≤(((M^2+1)^(r-1):ℝ):ℂ)•B := by
    have hs:cfc (fun t:ℝ=>(M^2+1)^(r-1)*t) B=((M^2+1)^(r-1):ℝ)•B:=
      cfc_const_mul_id _ B (IsSelfAdjoint.of_nonneg hB)
    change cfc (fun t:ℝ=>(M^2+1)^(r-1)*t) B=(((M^2+1)^(r-1):ℝ):ℂ)•B at hs
    rw [←hs]
    apply (cfc_le_iff _ _ B (Real.continuous_rpow_const hr.le).continuousOn (continuous_const.mul continuous_id).continuousOn
      (IsSelfAdjoint.of_nonneg hB)).mpr
    intro t ht
    have ht0:=spectrum_nonneg_of_nonneg hB ht
    have hn:‖t‖≤‖B‖:=IsometricContinuousFunctionalCalculus.norm_spectrum_le B ht (IsSelfAdjoint.of_nonneg hB)
    rw [Real.norm_eq_abs,abs_of_nonneg ht0] at hn
    have htM:t≤M^2+1:=(hn.trans hN).trans (by linarith)
    by_cases h0:t=0
    · simp [h0,Real.zero_rpow hr.ne']
    · have htpos:0<t:=lt_of_le_of_ne ht0 (Ne.symm h0)
      calc
        t^r=t^(r-1)*t:=by
          calc
            _=t^((r-1)+1):=by ring_nf
            _=_:=by rw [Real.rpow_add htpos,Real.rpow_one]
        _≤_:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht0 htM (by unfold r;linarith)) ht0
  have hB2:actualTraceMoment D hD 2 Y=localizedTraceWeight D hD B:=by
    unfold actualTraceMoment
    rw [show (2:ℝ)/2=1 by norm_num]
    simp_rw [Real.rpow_one]
    rw [cfc_id' ℝ B (IsSelfAdjoint.of_nonneg hB)]
  rw [hB2]
  exact (actual_trace_mono_order D hD _ _ he).trans_eq
    (actual_real_smul_trace D hD _ (Real.rpow_nonneg (by positivity) _) B)

end
end R407

end

/-! ## R407.ActualTraceL2Tails -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
local instance : Encodable Γ := Encodable.ofCountable Γ

lemma orbitExhaustionLabels_mono (n m : ℕ) (h : n ≤ m) :
    orbitExhaustionLabels (Γ:=Γ) n⊆orbitExhaustionLabels (Γ:=Γ) m := by
  intro t ht
  obtain ⟨k,hk,he⟩:=(Finset.mem_filterMap (Encodable.decode₂ Γ)).mp ht
  exact (Finset.mem_filterMap (Encodable.decode₂ Γ)).mpr ⟨k,
    Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le h),he⟩

lemma orbitFiniteP_mul_of_le (n m : ℕ) (h : n ≤ m) :
    orbitFiniteP (Γ:=Γ) D hD m*orbitFiniteP D hD n=orbitFiniteP D hD n := by
  ext f
  let P:=orbitFiniteP (Γ:=Γ) D hD n
  let Q:=orbitFiniteP (Γ:=Γ) D hD m
  have hS:orbitExhaustionSet D n⊆orbitExhaustionSet D m:=fun _ hx=>⟨hx.1,spanningSets_mono h hx.2⟩
  have hF:=orbitExhaustionLabels_mono (Γ:=Γ) n m h
  filter_upwards [finiteOrbitProjection_ae D _ (orbitExhaustionSet_measurable D hD m) (orbitExhaustionLabels (Γ:=Γ) m) (P f),
    finiteOrbitProjection_ae D _ (orbitExhaustionSet_measurable D hD n) (orbitExhaustionLabels (Γ:=Γ) n) f] with p h1 h2
  change Q (P f) p=P f p
  change Q (P f) p=(if _ then _ else _) at h1
  change P f p=(if _ then _ else _) at h2
  rw [h1,h2]
  by_cases hn:p.1.1.val∈orbitExhaustionSet D n∧p.1.2∈orbitExhaustionLabels (Γ:=Γ) n
  · have hm:p.1.1.val∈orbitExhaustionSet D m∧p.1.2∈orbitExhaustionLabels (Γ:=Γ) m:=⟨hS hn.1,hF hn.2⟩
    simp [hm,hn]
  · simp [hn]

lemma orbitFiniteP_mono_order (n m : ℕ) (h : n ≤ m) :
    orbitFiniteP (Γ:=Γ) D hD n≤orbitFiniteP D hD m := by
  let P:=orbitFiniteP (Γ:=Γ) D hD n
  let Q:=orbitFiniteP (Γ:=Γ) D hD m
  have hPs:IsSelfAdjoint P:=(orbitFiniteP_proj D hD n).2
  have hQs:IsSelfAdjoint Q:=(orbitFiniteP_proj D hD m).2
  have hP2:P*P=P:=by rw [←pow_two];exact (orbitFiniteP_proj D hD n).1
  have hQ2:Q*Q=Q:=by rw [←pow_two];exact (orbitFiniteP_proj D hD m).1
  have hQP:Q*P=P:=orbitFiniteP_mul_of_le D hD n m h
  have hPQ:P*Q=P:=by
    have hh:=congrArg star hQP
    rw [StarMul.star_mul,hPs.star_eq,hQs.star_eq] at hh
    exact hh
  apply sub_nonneg.mp
  have he:star (Q-P)*(Q-P)=Q-P:=by
    rw [actualCLMStarSub,hQs.star_eq,hPs.star_eq]
    calc
      (Q-P)*(Q-P)=Q*Q-Q*P-P*Q+P*P:=actualSubExpand Q P
      _=Q-P:=by rw [hQP,hPQ,hP2,hQ2];abel
  rw [←he]
  exact star_mul_self_nonneg _

lemma orbitFiniteP_le_one (n:ℕ):
    orbitFiniteP (Γ:=Γ) D hD n≤1 := by
  let P:=orbitFiniteP (Γ:=Γ) D hD n
  have hp:IsSelfAdjoint P:=(orbitFiniteP_proj D hD n).2
  have hp2:P*P=P:=by rw [←pow_two];exact (orbitFiniteP_proj D hD n).1
  have he:star (1-P)*(1-P)=1-P:=by
    rw [actualCLMStarSub,actualCLMStarOne,hp.star_eq]
    calc
      (1-P)*(1-P)=1-P-P+P*P:=actualOneSubExpand P
      _=1-P:=by rw [hp2];abel
  apply sub_nonneg.mp
  rw [←he]
  exact star_mul_self_nonneg _

lemma orbitFiniteP_nonneg (n:ℕ):0≤orbitFiniteP (Γ:=Γ) D hD n:=by
  have he:star (orbitFiniteP (Γ:=Γ) D hD n)*orbitFiniteP D hD n=orbitFiniteP D hD n:=by
    rw [(orbitFiniteP_proj D hD n).2.star_eq,←pow_two,(orbitFiniteP_proj D hD n).1]
  rw [←he]
  exact star_mul_self_nonneg _

lemma trueOrbitVN_sub (T U:OrbitOp (Γ:=Γ) D)(hT:T∈TrueOrbitVNSet D hD)(hU:U∈TrueOrbitVNSet D hD):
    T-U∈TrueOrbitVNSet D hD:=by
  apply Set.mem_centralizer_iff.mpr
  intro B hB
  rw [mul_sub,sub_mul,Set.mem_centralizer_iff.mp hT B hB,Set.mem_centralizer_iff.mp hU B hB]

lemma actualMoment_two (Y:OrbitOp (Γ:=Γ) D):
    actualTraceMoment D hD 2 Y=localizedTraceWeight D hD (star Y*Y) := by
  unfold actualTraceMoment
  rw [show (2:ℝ)/2=1 by norm_num]
  simp_rw [Real.rpow_one]
  rw [cfc_id' ℝ _ (IsSelfAdjoint.star_mul_self Y)]

/-- A genuine finite trace-square operator has vanishing left and right
L2 tails under the actual finite-trace orbit projection exhaustion. -/
theorem actualTraceMoment_two_left_tail (X:OrbitOp (Γ:=Γ) D)
    (hX:X∈TrueOrbitVNSet D hD)(hXf:actualTraceMoment D hD 2 X≠∞):
    Tendsto (fun n:ℕ=>actualTraceMoment D hD 2 ((1-orbitFiniteP D hD n)*X)) atTop (𝓝 0) := by
  let P (n:ℕ):=orbitFiniteP (Γ:=Γ) D hD n
  let T (n:ℕ):=star X*P n*X
  let B:=star X*X
  have hBf:localizedTraceWeight D hD B≠∞:=by simpa only [actualMoment_two,B] using hXf
  have hTpos (n:ℕ):0≤T n:=star_left_conjugate_nonneg (orbitFiniteP_nonneg D hD n) X
  let V (n:ℕ):=star X*(1-P n)*X
  have hVpos (n:ℕ):0≤V n:=star_left_conjugate_nonneg (sub_nonneg.mpr (orbitFiniteP_le_one D hD n)) X
  have hEq (n:ℕ):B=T n+V n:=by unfold B T V; rw [mul_sub,sub_mul,mul_one]; abel
  have hTLe (n:ℕ):T n≤B:=by rw [hEq n];exact le_add_of_nonneg_right (hVpos n)
  have hMono:Monotone (fun n=>localizedTraceWeight D hD (T n)):=by
    intro n m hnm
    apply actual_trace_mono_order D hD
    apply sub_nonneg.mp
    have he:T m-T n=star X*(P m-P n)*X:=by unfold T; rw [mul_sub,sub_mul]
    rw [he]
    exact star_left_conjugate_nonneg (sub_nonneg.mpr (orbitFiniteP_mono_order D hD n m hnm)) X
  have hStrong (v:orbitHilbert (Γ:=Γ) D):
      Tendsto (fun n=>T n v) atTop (𝓝 (B v)):=by
    change Tendsto (fun n=>star X (P n (X v))) atTop (𝓝 (star X (X v)))
    exact (star X : OrbitOp (Γ:=Γ) D).continuous.continuousAt.tendsto.comp (orbitFiniteP_strong D hD (X v))
  have hsup:localizedTraceWeight D hD B=⨆n,localizedTraceWeight D hD (T n):=
    le_antisymm (localizedTraceWeight_le_iSup_strong atTop D hD T B hStrong)
      (iSup_le (fun n=>actual_trace_mono_order D hD _ _ (hTLe n)))
  have hlim:Tendsto (fun n=>localizedTraceWeight D hD (T n)) atTop (𝓝 (localizedTraceWeight D hD B)):=by
    rw [hsup]
    exact tendsto_atTop_iSup hMono
  have hTm (n:ℕ):T n∈TrueOrbitVNSet D hD:=
    actual_bicomm_mul _ (actual_bicomm_mul _ (tensorVN_star_mem_general D hD X hX) (orbitFiniteP_mem D hD n)) hX
  have hVm (n:ℕ):V n∈TrueOrbitVNSet D hD:=
    actual_bicomm_mul _ (actual_bicomm_mul _ (tensorVN_star_mem_general D hD X hX)
      (trueOrbitVN_sub D hD _ _ (trueOrbitVN_one D hD) (orbitFiniteP_mem D hD n))) hX
  have htrace (n:ℕ):localizedTraceWeight D hD B=localizedTraceWeight D hD (T n)+localizedTraceWeight D hD (V n):=by
    rw [hEq n]
    exact localizedTraceWeight_add D hD _ _ (hTm n) (hVm n)
      (fun v=>actual_positive_quad _ (hTpos n) v) (fun v=>actual_positive_quad _ (hVpos n) v)
  have hdiff (n:ℕ):localizedTraceWeight D hD (V n)=localizedTraceWeight D hD B-localizedTraceWeight D hD (T n):=by
    rw [htrace n]
    exact (ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top hBf (actual_trace_mono_order D hD _ _ (hTLe n)))).symm
  have hp (n:ℕ):star (1-P n)*(1-P n)=1-P n:=by
    rw [actualCLMStarSub,actualCLMStarOne,(orbitFiniteP_proj D hD n).2.star_eq]
    calc
      _=1-P n-P n+P n*P n:=actualOneSubExpand (P n)
      _=1-P n:=by rw [←pow_two,(orbitFiniteP_proj D hD n).1];abel
  have hV (n:ℕ):actualTraceMoment D hD 2 ((1-P n)*X)=localizedTraceWeight D hD (V n):=by
    rw [actualMoment_two,StarMul.star_mul,←mul_assoc (star X*star (1-P n)),mul_assoc (star X) (star (1-P n)) (1-P n),hp]
  change Tendsto (fun n=>actualTraceMoment D hD 2 ((1-P n)*X)) atTop (𝓝 0)
  simp_rw [hV,hdiff]
  simpa only [tsub_self] using ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl hBf)

theorem actualTraceMoment_two_right_tail (X:OrbitOp (Γ:=Γ) D)
    (hX:X∈TrueOrbitVNSet D hD)(hXf:actualTraceMoment D hD 2 X≠∞):
    Tendsto (fun n:ℕ=>actualTraceMoment D hD 2 (X*(1-orbitFiniteP D hD n))) atTop (𝓝 0) := by
  have hstar:=tensorVN_star_mem_general D hD X hX
  have hf:actualTraceMoment D hD 2 (star X)≠∞:=by rw [actualTraceMoment_star D hD X hX (by norm_num)];exact hXf
  have h:=actualTraceMoment_two_left_tail D hD (star X) hstar hf
  have he (n:ℕ):actualTraceMoment D hD 2 ((1-orbitFiniteP D hD n)*star X)=
      actualTraceMoment D hD 2 (X*(1-orbitFiniteP D hD n)) := by
    have hm:X*(1-orbitFiniteP D hD n)∈TrueOrbitVNSet D hD:=
      actual_bicomm_mul _ hX (trueOrbitVN_sub D hD _ _ (trueOrbitVN_one D hD) (orbitFiniteP_mem D hD n))
    have hh:=actualTraceMoment_star D hD (X*(1-orbitFiniteP D hD n)) hm (show 0<(2:ℝ) by norm_num)
    rwa [StarMul.star_mul,actualCLMStarSub,actualCLMStarOne,(orbitFiniteP_proj D hD n).2.star_eq] at hh
  simpa only [he] using h
end
end R407

end

/-! ## R407.ActualTraceSupportLimit -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

/-- On a single finite trace carrier, actual L2 convergence plus a uniform
operator norm bound implies convergence of actual trace-p moments, for all p>0. -/
theorem supportedMoment_tendsto_zero (Y:ℕ→OrbitOp (Γ:=Γ) D)(Q:OrbitOp (Γ:=Γ) D)
    (hY:∀n,Y n∈TrueOrbitVNSet D hD)(hQ:0≤Q)(hQf:localizedTraceWeight D hD Q≠∞)
    (hYQ:∀n,Y n*Q=Y n)(M:ℝ)(hM:∀n,‖Y n‖≤M){p:ℝ}(hp:0<p)
    (h2:Tendsto (fun n=>actualTraceMoment D hD 2 (Y n)) atTop (𝓝 0)):
    Tendsto (fun n=>actualTraceMoment D hD p (Y n)) atTop (𝓝 0) := by
  by_cases hp2:p≤2
  · apply tendsto_order.mpr
    constructor
    · intro a ha
      exact (not_lt_of_ge (zero_le (a:=a)) ha).elim
    · intro b hb
      let b0:ℝ≥0∞:=min b 1
      have hb0:0<b0:=lt_min hb (by norm_num)
      have hb0f:b0≠∞:=ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
      let η (n:ℕ):ℝ:=((n:ℝ)+1)⁻¹
      have hη (n:ℕ):0<η n:=by unfold η;positivity
      have hηlim:Tendsto η atTop (𝓝 0):=by
        unfold η
        exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      have ht:Tendsto (fun n=>ENNReal.ofReal ((η n)^(p/2))) atTop (𝓝 0):=by
        have hh:Continuous (fun t:ℝ=>ENNReal.ofReal (t^(p/2))):=ENNReal.continuous_ofReal.comp
          (Real.continuous_rpow_const (by positivity))
        have he:=hh.continuousAt.tendsto.comp hηlim
        simpa only [Function.comp_apply,Real.zero_rpow (show p/2≠0 by positivity),ENNReal.ofReal_zero] using! he
      have ht':Tendsto (fun n=>ENNReal.ofReal ((η n)^(p/2))*localizedTraceWeight D hD Q) atTop (𝓝 0):=by
        simpa only [zero_mul] using ENNReal.Tendsto.mul_const ht (Or.inr hQf)
      obtain ⟨k,hk⟩:=((tendsto_order.mp ht').2 (b0/2) (ENNReal.half_pos (ne_of_gt hb0))).exists
      have hh:Tendsto (fun n=>ENNReal.ofReal ((η k)^(p/2-1))*actualTraceMoment D hD 2 (Y n)) atTop (𝓝 0):=by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top)
      filter_upwards [(tendsto_order.mp hh).2 (b0/2) (ENNReal.half_pos (ne_of_gt hb0))] with n hn
      apply (supportedMoment_small_le D hD (Y n) Q (hY n) hQ (hYQ n) hp hp2 (hη k)).trans_lt
      exact (ENNReal.add_lt_add hk hn).trans_le (by rw [ENNReal.add_halves];exact min_le_left _ _)
  · have hh:Tendsto (fun n=>ENNReal.ofReal ((M^2+1)^(p/2-1))*actualTraceMoment D hD 2 (Y n)) atTop (𝓝 0):=by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _=>zero_le)
      (fun n=>largeMoment_le_square D hD (Y n) (le_of_lt (lt_of_not_ge hp2)) (hM n))

/-- A bounded continuous high-pass cutoff has genuine two-sided positive
support of finite trace. This is derived from the original trace-p moment. -/
theorem actual_cutoff_finite_carriers (T:OrbitOp (Γ:=Γ) D)(hT:T∈TrueOrbitVNSet D hD)
    {p:ℝ}(hp:0<p)(hTf:actualTraceMoment D hD p T≠∞)(n:ℕ):
    let X:=T*cfc (traceHighPass n) (star T*T)
    let Q:=cfc (traceHighCarrier n) (star T*T)
    let Q':=cfc (traceHighCarrier n) (T*star T)
    X∈TrueOrbitVNSet D hD ∧ 0≤Q ∧ 0≤Q' ∧
      X*Q=X ∧ Q'*X=X ∧ localizedTraceWeight D hD Q≠∞ ∧ localizedTraceWeight D hD Q'≠∞ := by
  let B:=star T*T
  let C:=T*star T
  have hB:0≤B:=star_mul_self_nonneg T
  have hC:0≤C:=mul_star_self_nonneg T
  have hBm:B∈TrueOrbitVNSet D hD:=actual_bicomm_mul _ (tensorVN_star_mem_general D hD T hT) hT
  have hCm:C∈TrueOrbitVNSet D hD:=actual_bicomm_mul _ hT (tensorVN_star_mem_general D hD T hT)
  let F:=cfc (traceHighPass n) B
  let X:=T*F
  let Q:=cfc (traceHighCarrier n) B
  let Q':=cfc (traceHighCarrier n) C
  have hQ:0≤Q:=cfc_nonneg (fun t _=>traceHighCarrier_nonneg n t)
  have hQ':0≤Q':=cfc_nonneg (fun t _=>traceHighCarrier_nonneg n t)
  have hFQ:F*Q=F:=by
    unfold F Q
    rw [←cfc_mul (traceHighPass n) (traceHighCarrier n) B (traceHighPass_cont n).continuousOn (traceHighCarrier_cont n).continuousOn]
    apply cfc_congr
    intro t ht
    exact (mul_comm _ _).trans (traceHighCarrier_mul_pass n t)
  have hXQ:X*Q=X:=by unfold X; rw [mul_assoc,hFQ]
  have hQT:Q'*T=T*Q:=by
    symm
    exact actual_cfc_intertwine T B C (IsSelfAdjoint.of_nonneg hB) (IsSelfAdjoint.of_nonneg hC)
      (by unfold B C;exact (mul_assoc _ _ _).symm) (traceHighCarrier n) (traceHighCarrier_cont n)
  have hQF:Q*F=F:=by
    unfold Q F
    rw [←cfc_mul (traceHighCarrier n) (traceHighPass n) B (traceHighCarrier_cont n).continuousOn (traceHighPass_cont n).continuousOn]
    exact cfc_congr (fun t _=>traceHighCarrier_mul_pass n t)
  have hQX:Q'*X=X:=by unfold X;rw [←mul_assoc,hQT,mul_assoc,hQF]
  let r:=p/2
  have hr:0<r:=by unfold r;linarith
  have hcarrier (A:OrbitOp (Γ:=Γ) D)(hA:0≤A):
      localizedTraceWeight D hD (cfc (traceHighCarrier n) A)≤
        ENNReal.ofReal ((2*((n:ℝ)+1))^r)*localizedTraceWeight D hD (cfc (fun t:ℝ=>t^r) A) := by
    have hle:cfc (traceHighCarrier n) A≤cfc (fun t:ℝ=>((2*((n:ℝ)+1))^r)*t^r) A:=by
      apply (cfc_le_iff _ _ A (traceHighCarrier_cont n).continuousOn
        (continuous_const.mul (Real.continuous_rpow_const hr.le)).continuousOn (IsSelfAdjoint.of_nonneg hA)).mpr
      intro t ht
      exact traceHighCarrier_bound hr n (spectrum_nonneg_of_nonneg hA ht)
    rw [cfc_const_mul _ _ _ (Real.continuous_rpow_const hr.le).continuousOn] at hle
    exact (actual_trace_mono_order D hD _ _ hle).trans_eq
      (actual_real_smul_trace D hD _ (Real.rpow_nonneg (by positivity) _) _)
  have hQf:localizedTraceWeight D hD Q≠∞:=ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTf) (hcarrier B hB)
  have hCf:localizedTraceWeight D hD (cfc (fun t:ℝ=>t^r) C)≠∞:=by
    rw [←localizedTraceWeight_power_cycle D hD T hT hr]
    exact hTf
  have hQ'f:localizedTraceWeight D hD Q'≠∞:=ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCf) (hcarrier C hC)
  exact ⟨actual_bicomm_mul _ hT (tensor_cfc_mem_of_bicommutant _ B hBm (IsSelfAdjoint.of_nonneg hB) _ (traceHighPass_cont n)),
    hQ,hQ',hXQ,hQX,hQf,hQ'f⟩
end
end R407

end

/-! ## R407.ActualTraceCornerDensity -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

lemma tracePNorm_tendsto_zero (Y:ℕ→OrbitOp (Γ:=Γ) D){p:ℝ}(hp:0<p)
    (h:Tendsto (fun n=>actualTraceMoment D hD p (Y n)) atTop (𝓝 0)):
    Tendsto (fun n=>actualTracePNorm D hD p (Y n)) atTop (𝓝 0) := by
  have ht:= (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  have ht':Tendsto (fun n=>(actualTraceMoment D hD p (Y n)).toReal) atTop (𝓝 0):=by
    simpa only [Function.comp_apply,ENNReal.toReal_zero] using! ht
  have hh:= (Real.continuous_rpow_const (by positivity:0≤1/p)).continuousAt.tendsto.comp ht'
  simpa only [Function.comp_apply,actualTracePNorm,Real.zero_rpow (by positivity:1/p≠0)] using! hh

lemma orbitFiniteComplement_proj (n:ℕ):
    (1-orbitFiniteP (Γ:=Γ) D hD n)^2=1-orbitFiniteP D hD n ∧
    IsSelfAdjoint (1-orbitFiniteP (Γ:=Γ) D hD n) := by
  let P:=orbitFiniteP (Γ:=Γ) D hD n
  have hP2:P^2=P:=(orbitFiniteP_proj D hD n).1
  have hPs:IsSelfAdjoint P:=(orbitFiniteP_proj D hD n).2
  constructor
  · change (1-P)^2=1-P
    calc
      (1-P)^2=1-P-P+P^2:=actualOneSubPowExpand P
      _=1-P:=by rw [hP2];abel
  · change star (1-P)=1-P
    rw [actualCLMStarSub,actualCLMStarOne,hPs.star_eq]

lemma orbitFiniteComplement_norm_le (n:ℕ):‖1-orbitFiniteP (Γ:=Γ) D hD n‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact actual_projection_norm _ (orbitFiniteComplement_proj D hD n).1 (orbitFiniteComplement_proj D hD n).2 v

lemma finiteMoment_of_carrier (Y Q:OrbitOp (Γ:=Γ) D)(hQ:0≤Q)(hQf:localizedTraceWeight D hD Q≠∞)
    (hYQ:Y*Q=Y){p:ℝ}(hp:0<p):actualTraceMoment D hD p Y≠∞:=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQf) (supportedMoment_bound D hD Y Q hQ hYQ hp)

/-- Each left tail of the actual finite projection exhaustion goes to
zero in the original trace-p norm on operators with finite positive right carrier. -/
theorem supported_left_tail (X Q:OrbitOp (Γ:=Γ) D)(hX:X∈TrueOrbitVNSet D hD)
    (hQ:0≤Q)(hQf:localizedTraceWeight D hD Q≠∞)(hXQ:X*Q=X){p:ℝ}(hp:0<p):
    (∀n:ℕ,actualTraceMoment D hD p ((1-orbitFiniteP D hD n)*X)≠∞) ∧
    Tendsto (fun n:ℕ=>actualTracePNorm D hD p ((1-orbitFiniteP D hD n)*X)) atTop (𝓝 0) := by
  let Y (n:ℕ):=(1-orbitFiniteP (Γ:=Γ) D hD n)*X
  have hYm (n:ℕ):Y n∈TrueOrbitVNSet D hD:=actual_bicomm_mul _
    (trueOrbitVN_sub D hD _ _ (trueOrbitVN_one D hD) (orbitFiniteP_mem D hD n)) hX
  have hYQ (n:ℕ):Y n*Q=Y n:=by unfold Y;rw [mul_assoc,hXQ]
  have hYn (n:ℕ):‖Y n‖≤‖X‖:=by
    apply (norm_mul_le _ _).trans
    exact (mul_le_mul_of_nonneg_right (orbitFiniteComplement_norm_le D hD n) (norm_nonneg _)).trans_eq (one_mul _)
  have hX2:actualTraceMoment D hD 2 X≠∞:=finiteMoment_of_carrier D hD X Q hQ hQf hXQ (by norm_num)
  exact ⟨fun n=>finiteMoment_of_carrier D hD (Y n) Q hQ hQf (hYQ n) hp,
    tracePNorm_tendsto_zero D hD Y hp (supportedMoment_tendsto_zero D hD Y Q hYm hQ hQf hYQ _ hYn hp
      (actualTraceMoment_two_left_tail D hD X hX hX2))⟩

/-- A finite positive two-sided carrier gives actual trace-p corner
convergence for all p≥1. -/
theorem twoCarrier_finite_corner_dense (X Q Q':OrbitOp (Γ:=Γ) D)(hX:X∈TrueOrbitVNSet D hD)
    (hQ:0≤Q)(hQ':0≤Q')(hQf:localizedTraceWeight D hD Q≠∞)(hQ'f:localizedTraceWeight D hD Q'≠∞)
    (hXQ:X*Q=X)(hQX:Q'*X=X){p:ℝ}(hp:1≤p):
    Tendsto (fun n:ℕ=>actualTracePNorm D hD p (X-orbitFiniteP D hD n*X*orbitFiniteP D hD n)) atTop (𝓝 0) := by
  have hp0:0<p:=zero_lt_one.trans_le hp
  let P (n:ℕ):=orbitFiniteP (Γ:=Γ) D hD n
  let Y (n:ℕ):=(1-P n)*X
  let Z (n:ℕ):=X*(1-P n)
  let U (n:ℕ):=P n*Z n
  have hY:=supported_left_tail D hD X Q hX hQ hQf hXQ hp0
  have hstarQ:star X*Q'=star X:=by
    have h:=congrArg star hQX
    rwa [StarMul.star_mul,(IsSelfAdjoint.of_nonneg hQ').star_eq] at h
  have hZs:=supported_left_tail D hD (star X) Q' (tensorVN_star_mem_general D hD X hX) hQ' hQ'f hstarQ hp0
  have hPc (n:ℕ):1-P n∈TrueOrbitVNSet D hD:=trueOrbitVN_sub D hD _ _ (trueOrbitVN_one D hD) (orbitFiniteP_mem D hD n)
  have hYm (n:ℕ):Y n∈TrueOrbitVNSet D hD:=actual_bicomm_mul _ (hPc n) hX
  have hZm (n:ℕ):Z n∈TrueOrbitVNSet D hD:=actual_bicomm_mul _ hX (hPc n)
  have hU (n:ℕ):U n∈TrueOrbitVNSet D hD:=actual_bicomm_mul _ (orbitFiniteP_mem D hD n) (hZm n)
  have hZstar (n:ℕ):star (Z n)=(1-P n)*star X:=by unfold Z;rw [StarMul.star_mul,actualCLMStarSub,actualCLMStarOne,(orbitFiniteP_proj D hD n).2.star_eq]
  have hZf (n:ℕ):actualTraceMoment D hD p (Z n)≠∞:=by
    have hh:=hZs.1 n
    rw [←hZstar n,actualTraceMoment_star D hD (Z n) (hZm n) hp0] at hh
    exact hh
  have hZlim:Tendsto (fun n=>actualTracePNorm D hD p (Z n)) atTop (𝓝 0):=by
    apply hZs.2.congr
    intro n
    rw [←hZstar n,actualTracePNorm_star D hD _ (hZm n) hp0]
  have hUf (n:ℕ):actualTraceMoment D hD p (U n)≠∞∧actualTracePNorm D hD p (U n)≤actualTracePNorm D hD p (Z n):=
    actualTraceProjection_left D hD (P n) (Z n) (orbitFiniteP_mem D hD n) (hZm n)
      (orbitFiniteP_proj D hD n).1 (orbitFiniteP_proj D hD n).2 hp (hZf n)
  have hUlim:Tendsto (fun n=>actualTracePNorm D hD p (U n)) atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hZlim
      (fun n=>actualTracePNorm_nonneg D hD p (U n)) (fun n=>(hUf n).2)
  have hlim:Tendsto (fun n=>actualTracePNorm D hD p (Y n)+actualTracePNorm D hD p (U n)) atTop (𝓝 0):=by
    simpa only [zero_add] using hY.2.add hUlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
  · intro n;exact actualTracePNorm_nonneg D hD p _
  · intro n
    have he:X-P n*X*P n=Y n+U n:=by unfold Y U Z; rw [sub_mul,mul_sub,mul_sub,one_mul,mul_one]; abel
    change actualTracePNorm D hD p (X-P n*X*P n)≤actualTracePNorm D hD p (Y n)+actualTracePNorm D hD p (U n)
    rw [he]
    exact actualTracePNorm_triangle D hD _ _ (hYm n) (hU n) hp (hY.1 n) (hUf n).1
end
end R407

end

/-! ## R407.ActualTraceSimpleSupport -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

lemma localizedMatrixUnit_mul_finiteProjection (E S:Set (RealMat d))(hE:MeasurableSet E)(hS:MeasurableSet S)
    (hSE:S⊆E)(F:Finset Γ)(t s:Γ)(hs:s∈F):
    localizedMatrixUnit D hD S hS t s*finiteOrbitProjection D E hE F=localizedMatrixUnit D hD S hS t s := by
  let P:=finiteOrbitProjection D E hE F
  let U:=localizedMatrixUnit D hD S hS t s
  ext f
  have ha:∀ᵐ x∂orbitProductMeasure (Γ:=Γ) D,x.1.2=t→
      P f ((x.1.1,s),x.2)=if x.1.1.val∈E∧s∈F then f ((x.1.1,s),x.2) else 0:=by
    have h:=(orbitShiftMap_preserving D hD (t*s⁻¹)).quasiMeasurePreserving.ae
      (finiteOrbitProjection_ae D E hE F f)
    filter_upwards [h] with x hx hxt
    have he:(t*s⁻¹)⁻¹*t=s:=by group
    simpa only [orbitShiftMap,hxt,he] using hx
  filter_upwards [localizedMatrixUnit_ae D hD S hS t s (P f),localizedMatrixUnit_ae D hD S hS t s f,ha] with x h1 h2 h3
  change U (P f) x=U f x
  rw [h1,h2]
  by_cases hx:x.1.1.val∈S∧x.1.2=t
  · simp only [if_pos hx,h3 hx.2,if_pos (show x.1.1.val∈E∧s∈F from ⟨hSE hx.1,hs⟩)]
  · simp only [if_neg hx]

lemma finiteBlock_mul_finiteProjection (E S:Set (RealMat d))(hE:MeasurableSet E)(hS:MeasurableSet S)
    (hSE:S⊆E)(F:Finset Γ){I:Type*}[Fintype I](ι:I↪Γ)(hι:∀i,ι i∈F)(A:Matrix I I ℂ):
    finiteBlockOp D hD S hS ι A*finiteOrbitProjection D E hE F=finiteBlockOp D hD S hS ι A := by
  unfold finiteBlockOp
  simp only [Finset.sum_mul,smul_mul_assoc,localizedMatrixUnit_mul_finiteProjection D hD E S hE hS hSE F _ _ (hι _)]

lemma simpleBlock_mul_finiteProjection (E:Set (RealMat d))(hE:MeasurableSet E)(F:Finset Γ)
    {I K:Type*}[Fintype I][Fintype K](ι:I↪Γ)(hι:∀i,ι i∈F)(S:K→Set (RealMat d))
    (hm:∀k,MeasurableSet (S k))(hSE:∀k,S k⊆E)(A:K→Matrix I I ℂ):
    simpleBlockOp D hD ι S hm A*finiteOrbitProjection D E hE F=simpleBlockOp D hD ι S hm A := by
  unfold simpleBlockOp
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _=>finiteBlock_mul_finiteProjection D hD E (S k) hE (hm k) (hSE k) F ι hι (A k))

lemma simpleBlock_mem_actual {I K:Type*}[Fintype I][Fintype K](ι:I↪Γ)(S:K→Set (RealMat d))
    (hm:∀k,MeasurableSet (S k))(A:K→Matrix I I ℂ):
    simpleBlockOp D hD ι S hm A∈TrueOrbitVNSet D hD := by
  unfold simpleBlockOp
  apply Set.mem_centralizer_iff.mpr
  intro B hB
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _=>Set.mem_centralizer_iff.mp (finiteBlockOp_mem D hD (S k) (hm k) ι (A k)) B hB)

lemma actualTracePNorm_le_opnorm_carrier (Y Q:OrbitOp (Γ:=Γ) D)(hQ:0≤Q)(hQf:localizedTraceWeight D hD Q≠∞)
    (hYQ:Y*Q=Y){p:ℝ}(hp:0<p):
    actualTracePNorm D hD p Y≤‖Y‖*(localizedTraceWeight D hD Q).toReal^(1/p) := by
  have h:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQf) (supportedMoment_bound D hD Y Q hQ hYQ hp)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] at h
  unfold actualTracePNorm
  apply (Real.rpow_le_rpow ENNReal.toReal_nonneg h (by positivity:0≤1/p)).trans_eq
  rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg,
    ←Real.rpow_mul (norm_nonneg _),show p*(1/p)=1 by field_simp,Real.rpow_one]

end
end R407

end

/-! ## R407.ActualTraceSimpleDensity -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

lemma actualTraceMoment_sub_finite (T U:OrbitOp (Γ:=Γ) D)(hT:T∈TrueOrbitVNSet D hD)(hU:U∈TrueOrbitVNSet D hD)
    {p:ℝ}(hp:1≤p)(hTf:actualTraceMoment D hD p T≠∞)(hUf:actualTraceMoment D hD p U≠∞):
    actualTraceMoment D hD p (T-U)≠∞:=by
  rw [show T-U=T+(-1:ℂ)•U by rw [sub_eq_add_neg]; congr 1; exact (neg_one_smul ℂ U).symm]
  apply actualTraceMoment_add_finite D hD _ _ hT (trueOrbitVN_smul D hD U hU _) hp hTf
  rw [actualTraceMoment_smul D hD U _ (zero_lt_one.trans_le hp)]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hUf

/-- Canonical actual finite simple block, with a finite measurable
partition of the exhausting spatial set and an exhausting finite set
of genuine orbit matrix rows and columns. -/
def exhaustionSimpleOp (n:ℕ)(q:SimpleFunc D ((orbitExhaustionLabels (Γ:=Γ) n)×(orbitExhaustionLabels (Γ:=Γ) n)→ℂ)) : OrbitOp (Γ:=Γ) D :=
  simpleBlockOp D hD (Function.Embedding.subtype (fun x=>x∈orbitExhaustionLabels (Γ:=Γ) n))
    (simpleCornerCell D (orbitExhaustionSet D n) q)
    (simpleCornerCell_measurable D hD (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n) q)
    (fun k=>fun i j=>k.val (i,j))

lemma exhaustionSimpleOp_mem (n:ℕ)(q:SimpleFunc D ((orbitExhaustionLabels (Γ:=Γ) n)×(orbitExhaustionLabels (Γ:=Γ) n)→ℂ)):
    exhaustionSimpleOp D hD n q∈TrueOrbitVNSet D hD :=by
  unfold exhaustionSimpleOp
  exact simpleBlock_mem_actual D hD _ _ _ _

lemma exhaustionSimpleOp_supported (n:ℕ)(q:SimpleFunc D ((orbitExhaustionLabels (Γ:=Γ) n)×(orbitExhaustionLabels (Γ:=Γ) n)→ℂ)):
    exhaustionSimpleOp D hD n q*orbitFiniteP D hD n=exhaustionSimpleOp D hD n q :=by
  unfold exhaustionSimpleOp orbitFiniteP
  apply simpleBlock_mul_finiteProjection D hD _ _ _ _ (fun i=>i.property)
  intro k x hx
  exact (simpleCornerCell_sub D _ q k hx).2

/-- Every bounded finite trace-p element of the true group von Neumann
algebra is approximated in its actual trace norm by finite Haar/Schur
matrix fields, not just in the strong operator topology. -/
theorem actual_simple_trace_dense (T:OrbitOp (Γ:=Γ) D)(hT:T∈TrueOrbitVNSet D hD)
    {p:ℝ}(hp:1≤p)(hTf:actualTraceMoment D hD p T≠∞){ε:ℝ}(hε:0<ε):
    ∃ (n:ℕ)(q:SimpleFunc D ((orbitExhaustionLabels (Γ:=Γ) n)×(orbitExhaustionLabels (Γ:=Γ) n)→ℂ)),
      actualTraceMoment D hD p (exhaustionSimpleOp D hD n q)≠∞ ∧
      actualTracePNorm D hD p (T-exhaustionSimpleOp D hD n q)<ε:=by
  have hp0:0<p:=zero_lt_one.trans_le hp
  let X (m:ℕ):=T*cfc (traceHighPass m) (star T*T)
  have hcut:=tracePNorm_tendsto_zero D hD (fun m=>T-X m) hp0 (cutoffTraceMoment_error_tendsto D hD T hT hp0 hTf)
  obtain ⟨m,hm⟩:=((tendsto_order.mp hcut).2 (ε/3) (by positivity)).exists
  let Q:=cfc (traceHighCarrier m) (star T*T)
  let Q':=cfc (traceHighCarrier m) (T*star T)
  obtain ⟨hXm,hQ,hQ',hXQ,hQX,hQf,hQ'f⟩:=actual_cutoff_finite_carriers D hD T hT hp0 hTf m
  have hXf:actualTraceMoment D hD p (X m)≠∞:=cutoffTraceMoment_finite D hD T hp0 hTf m
  have hcorner:=twoCarrier_finite_corner_dense D hD (X m) Q Q' hXm hQ hQ' hQf hQ'f hXQ hQX hp
  obtain ⟨n,hn⟩:=((tendsto_order.mp hcorner).2 (ε/3) (by positivity)).exists
  let P:=orbitFiniteP (Γ:=Γ) D hD n
  let U:=P*X m*P
  have hP:0≤P:=orbitFiniteP_nonneg D hD n
  have hPf:localizedTraceWeight D hD P≠∞:=(orbitFiniteP_trace_finite D hD n).ne
  have hPm:P∈TrueOrbitVNSet D hD:=orbitFiniteP_mem D hD n
  have hP2:P*P=P:=by rw [←pow_two];exact (orbitFiniteP_proj D hD n).1
  have hUm:U∈TrueOrbitVNSet D hD:=actual_bicomm_mul _ (actual_bicomm_mul _ hPm hXm) hPm
  have hUP:U*P=U:=by unfold U;rw [mul_assoc (_*_) P P,hP2]
  have hUf:actualTraceMoment D hD p U≠∞:=finiteMoment_of_carrier D hD U P hP hPf hUP hp0
  let C:ℝ:=(localizedTraceWeight D hD P).toReal^(1/p)
  have hC:0≤C:=Real.rpow_nonneg ENNReal.toReal_nonneg _
  let δ:ℝ:=(ε/3)/(C+1)
  have hδ:0<δ:=by unfold δ;positivity
  obtain ⟨q,hq⟩:=actual_finiteCorner_uniform_simple D hD (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n)
    (orbitExhaustionSet_finite D n) (X m) hXm (orbitExhaustionLabels (Γ:=Γ) n) hδ
  let S:=exhaustionSimpleOp D hD n q
  have hSP:S*P=S:=exhaustionSimpleOp_supported D hD n q
  have hSm:S∈TrueOrbitVNSet D hD:=exhaustionSimpleOp_mem D hD n q
  have hSf:actualTraceMoment D hD p S≠∞:=finiteMoment_of_carrier D hD S P hP hPf hSP hp0
  have hUS:(U-S)*P=U-S:=by rw [sub_mul,hUP,hSP]
  have hUSf:actualTraceMoment D hD p (U-S)≠∞:=finiteMoment_of_carrier D hD (U-S) P hP hPf hUS hp0
  have hUSn:actualTracePNorm D hD p (U-S)<ε/3:=by
    have hh:=actualTracePNorm_le_opnorm_carrier D hD (U-S) P hP hPf hUS hp0
    change ‖U-S‖≤δ at hq
    have hbound:actualTracePNorm D hD p (U-S)≤δ*C:=hh.trans (mul_le_mul_of_nonneg_right hq hC)
    apply hbound.trans_lt
    have he:δ*(C+1)=ε/3:=div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hTXf:=actualTraceMoment_sub_finite D hD T (X m) hT hXm hp hTf hXf
  have hXUf:=actualTraceMoment_sub_finite D hD (X m) U hXm hUm hp hXf hUf
  have hTXm:=trueOrbitVN_sub D hD T (X m) hT hXm
  have hXUm:=trueOrbitVN_sub D hD (X m) U hXm hUm
  have hUSm:=trueOrbitVN_sub D hD U S hUm hSm
  have hsum:=actualTraceMoment_add_finite D hD _ _ hTXm hXUm hp hTXf hXUf
  have hTri1:=actualTracePNorm_triangle D hD _ _ hTXm hXUm hp hTXf hXUf
  have hTri2:=actualTracePNorm_triangle D hD ((T-X m)+(X m-U)) (U-S)
    (trueOrbitVN_add D hD _ _ hTXm hXUm) hUSm hp hsum hUSf
  have he:(T-X m)+(X m-U)+(U-S)=T-S:=by abel
  rw [he] at hTri2
  change actualTracePNorm D hD p (T-X m)<ε/3 at hm
  change actualTracePNorm D hD p (X m-U)<ε/3 at hn
  exact ⟨n,q,hSf,by change actualTracePNorm D hD p (T-S)<ε;linarith⟩
end
end R407

end

/-! ## R407.ActualSchattenReceiver -/

@[expose] public section
namespace R407
open Filter Set Matrix MeasureTheory UniformSpace
open scoped ENNReal Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*} [Group Γ]
local instance receiverLabelsDecEq (F:Finset Γ) : DecidableEq F := Classical.decEq _

def matrixToCore (F:Finset Γ)(A:Matrix F F ℂ):Γ×Γ→₀ℂ :=
  Finsupp.onFinset (F.product F) (fun z=>if h:z.1∈F∧z.2∈F then A ⟨z.1,h.1⟩ ⟨z.2,h.2⟩ else 0)
    (fun z hz=>by
      by_cases h:z.1∈F∧z.2∈F
      · exact Finset.mem_product.mpr h
      · exact False.elim (hz (by simp [h])))

lemma matrixToCore_on (F:Finset Γ)(A:Matrix F F ℂ)(i j:F):
    matrixToCore F A (i.val,j.val)=A i j:=by
  unfold matrixToCore
  rw [Finsupp.onFinset_apply,dif_pos (show i.val∈F∧j.val∈F from ⟨i.property,j.property⟩)]

lemma matrixToCore_labels (F:Finset Γ)(A:Matrix F F ℂ):
    matrixCoreLabels (matrixToCore F A)⊆F := by
  have hs:(matrixToCore F A).support⊆F.product F:=Finsupp.support_onFinset_subset
  unfold matrixCoreLabels
  intro t ht
  rcases Finset.mem_union.mp ht with ht|ht
  · obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ht
    exact (Finset.mem_product.mp (hs hz)).1
  · obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ht
    exact (Finset.mem_product.mp (hs hz)).2

lemma matrixToCore_norm {p:ℝ}(hp:0<p)(F:Finset Γ)(A:Matrix F F ℂ):
    finitelySupportedSchattenPNorm p (matrixToCore F A)=finiteSchatten p A := by
  rw [finitelySupportedSchattenPNorm_on_labels hp _ F (matrixToCore_labels F A)]
  congr 1
  ext i j
  exact matrixToCore_on F A i j

lemma matrixToCore_schur (m:Γ→ℂ)(F:Finset Γ)(A:Matrix F F ℂ):
    coreSchur m (matrixToCore F A)=matrixToCore F (finiteLabelSchur m F A) := by
  ext z
  rcases z with ⟨t,s⟩
  simp only [coreSchur_apply,matrixToCore,Finsupp.onFinset_apply]
  by_cases h:t∈F∧s∈F <;> simp [h,finiteLabelSchur]

variable (m:Γ→ℂ)(p:ℝ)[Fact (1≤p)]
theorem completedSchur_bound_iff {C C₀:ℝ}
    (h:finiteLabelSchurBound m p C₀) (hC:0≤C):
    ‖completedSchur m p h‖≤C↔finiteLabelSchurBound m p C := by
  constructor
  · intro hnorm F A
    let a:ActualSchattenCore Γ p:=matrixToCore F A
    have hp:0<p:=zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)
    have he:completedSchur m p h (a:ActualSchattenCompletion Γ p)=
        ((coreSchurLinear m p a:ActualSchattenCore Γ p):ActualSchattenCompletion Γ p):=
      completedSchurAdd_coe m p h a
    have hb:‖completedSchur m p h (a:ActualSchattenCompletion Γ p)‖≤C*‖(a:ActualSchattenCompletion Γ p)‖:=
      ((completedSchur m p h).le_opNorm _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    rw [he,UniformSpace.Completion.norm_coe,UniformSpace.Completion.norm_coe] at hb
    change finitelySupportedSchattenPNorm p (coreSchur m (matrixToCore F A))≤C*finitelySupportedSchattenPNorm p (matrixToCore F A) at hb
    simpa only [matrixToCore_schur,matrixToCore_norm hp] using hb
  · intro hnew
    have hb:∀a:ActualSchattenCompletion Γ p,completedSchur m p h a=completedSchur m p hnew a:=by
      intro a
      refine UniformSpace.Completion.induction_on a ?_ ?_
      · exact isClosed_eq (completedSchur m p h).continuous (completedSchur m p hnew).continuous
      · intro x
        change completedSchurAdd m p h x=completedSchurAdd m p hnew x
        rw [completedSchurAdd_coe,completedSchurAdd_coe]
    have he:completedSchur m p h=completedSchur m p hnew:=ContinuousLinearMap.ext hb
    rw [he]
    exact completedSchur_norm_le m p hC hnew

section Bochner
variable {X:Type*} [MeasurableSpace X](μ:Measure X)
def schattenLpExponent := ENNReal.ofReal p
instance : Fact (1≤ schattenLpExponent p) :=
  ⟨by unfold schattenLpExponent; rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal (Fact.out:(1:ℝ)≤p)⟩
abbrev ActualSchattenFieldLp :=
  Lp (ActualSchattenCompletion Γ p) (schattenLpExponent p) μ

def actualFieldSchur {C:ℝ}(h:finiteLabelSchurBound m p C):
    ActualSchattenFieldLp (Γ:=Γ) p μ→L[ℂ]ActualSchattenFieldLp (Γ:=Γ) p μ :=
  (completedSchur m p h).compLpL (schattenLpExponent p) μ

theorem actualFieldSchur_norm_le {C:ℝ}(hC:0≤C)(h:finiteLabelSchurBound m p C):
    ‖actualFieldSchur m p μ h‖≤C :=
  (ContinuousLinearMap.norm_compLpL_le (p:=schattenLpExponent p) (μ:=μ) (completedSchur m p h)).trans
    (completedSchur_norm_le m p hC h)

theorem actualFieldSchur_ae {C:ℝ}(h:finiteLabelSchurBound m p C)
    (f:ActualSchattenFieldLp (Γ:=Γ) p μ):
    actualFieldSchur m p μ h f=ᵐ[μ] fun x=>completedSchur m p h (f x):=
  ContinuousLinearMap.coeFn_compLpL _ _
end Bochner
end
end R407

end

/-! ## R407.ActualSimpleFieldAlgebra -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

abbrev CoreSimpleFn := SimpleFunc D (Γ×Γ→₀ℂ)

def simpleCoeffLabels (q:CoreSimpleFn (Γ:=Γ) D):Finset (Γ×Γ):=q.range.biUnion Finsupp.support
lemma simpleCoeffLabels_mem (q:CoreSimpleFn (Γ:=Γ) D)(x:D)(z:Γ×Γ)(hz:q x z≠0):
    z∈simpleCoeffLabels D q:=Finset.mem_biUnion.mpr ⟨q x,SimpleFunc.mem_range_self q x,Finsupp.mem_support_iff.mpr hz⟩

def simpleCoeffBound (q:CoreSimpleFn (Γ:=Γ) D)(z:Γ×Γ):ℝ:=∑ a∈q.range,‖a z‖
lemma simpleCoeffBound_nonneg (q:CoreSimpleFn (Γ:=Γ) D)(z:Γ×Γ):0≤ simpleCoeffBound D q z:=
  Finset.sum_nonneg (fun _ _=>norm_nonneg _)
lemma simpleCoeffBound_valid (q:CoreSimpleFn (Γ:=Γ) D)(z:Γ×Γ)(x:D):‖q x z‖≤ simpleCoeffBound D q z:=
  Finset.single_le_sum (fun a _=>norm_nonneg (a z)) (SimpleFunc.mem_range_self q x)

def simpleCoeffUnit (q:CoreSimpleFn (Γ:=Γ) D)(z:Γ×Γ):OrbitOp (Γ:=Γ) D :=
  orbitMatrixUnit D hD (fun x=>q x z) (by simpa only [SimpleFunc.coe_map,Function.comp_apply] using! (q.map (fun a:Γ×Γ→₀ℂ=>a z)).measurable)
    (simpleCoeffBound_nonneg D q z) (simpleCoeffBound_valid D q z) z.1 z.2

lemma simpleCoeffUnit_ae (q:CoreSimpleFn (Γ:=Γ) D)(z:Γ×Γ)(f:orbitHilbert (Γ:=Γ) D):
    (simpleCoeffUnit D hD q z f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure D]
      fun x=>if x.1.2=z.1 then q x.1.1 z*f ((x.1.1,z.2),x.2) else 0 :=
  orbitMatrixUnit_ae D hD (fun x=>q x z) (by simpa only [SimpleFunc.coe_map,Function.comp_apply] using! (q.map (fun a:Γ×Γ→₀ℂ=>a z)).measurable) _ _ z.1 z.2 f

lemma simpleCoeffUnit_zero (q:CoreSimpleFn (Γ:=Γ) D)(z:Γ×Γ)(h:∀x,q x z=0):
    simpleCoeffUnit D hD q z=0:=by
  ext f
  filter_upwards [simpleCoeffUnit_ae D hD q z f,Lp.coeFn_zero ℂ 2 (orbitProductMeasure (Γ:=Γ) D)] with x h1 h2
  change simpleCoeffUnit D hD q z f x=(0:orbitHilbert (Γ:=Γ) D) x
  rw [h1,h2,h]
  split <;> simp

lemma simpleCoeffUnit_add (q r:CoreSimpleFn (Γ:=Γ) D)(z:Γ×Γ):
    simpleCoeffUnit D hD (q+r) z=simpleCoeffUnit D hD q z+simpleCoeffUnit D hD r z :=by
  ext f
  filter_upwards [simpleCoeffUnit_ae D hD (q+r) z f,simpleCoeffUnit_ae D hD q z f,simpleCoeffUnit_ae D hD r z f,
    Lp.coeFn_add (simpleCoeffUnit D hD q z f) (simpleCoeffUnit D hD r z f)] with x h0 h1 h2 h3
  change simpleCoeffUnit D hD (q+r) z f x=(simpleCoeffUnit D hD q z f+simpleCoeffUnit D hD r z f) x
  rw [h0,h3]
  change _=simpleCoeffUnit D hD q z f x+simpleCoeffUnit D hD r z f x
  rw [h1,h2]
  by_cases h:x.1.2=z.1
  · simp only [if_pos h,SimpleFunc.add_apply,Finsupp.add_apply,add_mul]
  · simp [h]

lemma simpleCoeffUnit_smul (c:ℂ)(q:CoreSimpleFn (Γ:=Γ) D)(z:Γ×Γ):
    simpleCoeffUnit D hD (c•q) z=c•simpleCoeffUnit D hD q z :=by
  ext f
  filter_upwards [simpleCoeffUnit_ae D hD (c•q) z f,simpleCoeffUnit_ae D hD q z f,
    Lp.coeFn_smul c (simpleCoeffUnit D hD q z f)] with x h0 h1 h2
  change simpleCoeffUnit D hD (c•q) z f x=(c•simpleCoeffUnit D hD q z f) x
  rw [h0,h2]
  change _=c•simpleCoeffUnit D hD q z f x
  rw [h1]
  by_cases h:x.1.2=z.1
  · simp only [if_pos h,SimpleFunc.smul_apply,Finsupp.smul_apply,smul_eq_mul,mul_assoc]
  · simp [h]

def coreSimpleOp (q:CoreSimpleFn (Γ:=Γ) D):OrbitOp (Γ:=Γ) D:=
  ∑ z∈simpleCoeffLabels D q,simpleCoeffUnit D hD q z

lemma coreSimpleOp_sum_on (q:CoreSimpleFn (Γ:=Γ) D)(Z:Finset (Γ×Γ))(hZ:simpleCoeffLabels D q⊆Z):
    coreSimpleOp D hD q=∑ z∈Z,simpleCoeffUnit D hD q z:=by
  unfold coreSimpleOp
  apply Finset.sum_subset hZ
  intro z hz hn
  apply simpleCoeffUnit_zero
  intro x
  by_contra h
  exact hn (simpleCoeffLabels_mem D q x z h)

lemma coreSimpleOp_add (q r:CoreSimpleFn (Γ:=Γ) D):
    coreSimpleOp D hD (q+r)=coreSimpleOp D hD q+coreSimpleOp D hD r:=by
  let Z:=simpleCoeffLabels D (q+r)∪simpleCoeffLabels D q∪simpleCoeffLabels D r
  have h1:simpleCoeffLabels D (q+r)⊆Z:=(Finset.subset_union_left).trans Finset.subset_union_left
  have h2:simpleCoeffLabels D q⊆Z:=(Finset.subset_union_right).trans Finset.subset_union_left
  have h3:simpleCoeffLabels D r⊆Z:=Finset.subset_union_right
  simp only [coreSimpleOp_sum_on D hD (q+r) Z h1,coreSimpleOp_sum_on D hD q Z h2,coreSimpleOp_sum_on D hD r Z h3,
    simpleCoeffUnit_add,Finset.sum_add_distrib]

lemma coreSimpleOp_smul (c:ℂ)(q:CoreSimpleFn (Γ:=Γ) D):
    coreSimpleOp D hD (c•q)=c•coreSimpleOp D hD q:=by
  let Z:=simpleCoeffLabels D (c•q)∪simpleCoeffLabels D q
  rw [coreSimpleOp_sum_on D hD (c•q) Z Finset.subset_union_left,coreSimpleOp_sum_on D hD q Z Finset.subset_union_right]
  simp only [simpleCoeffUnit_smul,Finset.smul_sum]

def coreSimpleOpLinear : CoreSimpleFn (Γ:=Γ) D →ₗ[ℂ]OrbitOp (Γ:=Γ) D where
  toFun:=coreSimpleOp D hD
  map_add':=coreSimpleOp_add D hD
  map_smul':=coreSimpleOp_smul D hD

lemma coreSimpleOp_mem (q:CoreSimpleFn (Γ:=Γ) D):coreSimpleOp D hD q∈TrueOrbitVNSet D hD:=by
  apply Set.mem_centralizer_iff.mpr
  intro B hB
  unfold coreSimpleOp
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z hz
  exact (Set.mem_centralizer_iff.mp hB _ ⟨_,_,_,_,_,z.1,z.2,rfl⟩).symm

end
end R407

end

/-! ## R407.ActualSimpleFieldBlocks -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

def coreSimpleCell (q:CoreSimpleFn (Γ:=Γ) D)(a:q.range):Set (RealMat d):=
  ((↑):D→RealMat d) '' {x:D|q x=a.val∧a.val≠0}

lemma coreSimpleCell_mem (q:CoreSimpleFn (Γ:=Γ) D)(a:q.range)(x:D):
    x.val∈coreSimpleCell D q a↔q x=a.val∧a.val≠0:=by
  unfold coreSimpleCell
  constructor
  · rintro ⟨y,hy,he⟩
    cases Subtype.ext he
    exact hy
  · exact fun h=>⟨x,h,rfl⟩

include hD in
lemma coreSimpleCell_measurable (q:CoreSimpleFn (Γ:=Γ) D)(a:q.range):MeasurableSet (coreSimpleCell D q a):=by
  apply (MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr
  by_cases ha:a.val≠0
  · convert q.measurableSet_fiber a.val using 1
    ext x
    simp [ha]
  · simp [ha]

lemma coreSimpleCell_sub (q:CoreSimpleFn (Γ:=Γ) D)(a:q.range):coreSimpleCell D q a⊆D :=by
  rintro _ ⟨x,_,rfl⟩;exact x.property

lemma coreSimpleCell_disjoint (q:CoreSimpleFn (Γ:=Γ) D):Pairwise (fun a b:q.range=>Disjoint (coreSimpleCell D q a) (coreSimpleCell D q b)):=by
  intro a b hne
  rw [Set.disjoint_left]
  intro x ha hb
  obtain ⟨y,hy,rfl⟩:=ha
  exact hne (Subtype.ext (hy.1.symm.trans ((coreSimpleCell_mem D q b y).mp hb).1))

include hD in
lemma coreSimpleCell_finite (q:CoreSimpleFn (Γ:=Γ) D)
    (hq:orbitDomainMeasure D {x:D|q x≠0}<∞)(a:q.range):volume (coreSimpleCell D q a)<∞:=by
  have hmeas:MeasurableSet {x:D|q x≠0}:=(q.measurableSet_fiber 0).compl
  have hμ:orbitDomainMeasure D {x:D|q x≠0}=volume (((↑):D→RealMat d) '' {x:D|q x≠0}):=by
    unfold orbitDomainMeasure
    exact Measure.comap_apply ((↑):D→RealMat d) Subtype.val_injective
      (fun s hs=>(MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr hs) (volume : Measure (RealMat d)) hmeas
  rw [hμ] at hq
  apply (measure_mono _).trans_lt hq
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,by change q x≠0;rw [hx.1];exact hx.2,rfl⟩

lemma simpleCoeffUnit_as_cells (q:CoreSimpleFn (Γ:=Γ) D)(z:Γ×Γ):
    simpleCoeffUnit D hD q z=∑ a:q.range,a.val z•localizedMatrixUnit D hD (coreSimpleCell D q a)
      (coreSimpleCell_measurable D hD q a) z.1 z.2 :=by
  let U:=fun a:q.range=>localizedMatrixUnit D hD (coreSimpleCell D q a) (coreSimpleCell_measurable D hD q a) z.1 z.2
  ext f
  have ha (a:q.range):∀ᵐ x∂orbitProductMeasure (Γ:=Γ) D,
      (a.val z•U a) f x=a.val z*(if x.1.1.val∈coreSimpleCell D q a∧x.1.2=z.1 then f ((x.1.1,z.2),x.2) else 0):=by
    filter_upwards [localizedMatrixUnit_ae D hD _ (coreSimpleCell_measurable D hD q a) z.1 z.2 f,
      Lp.coeFn_smul (a.val z) (U a f)] with x h1 h2
    change (a.val z•U a f) x=_
    rw [h2]
    change a.val z*U a f x=_
    rw [h1]
  filter_upwards [simpleCoeffUnit_ae D hD q z f,orbitOp_sum_ae D Finset.univ (fun a:q.range=>a.val z•U a) f,
    ae_all_iff.mpr ha] with x h1 h2 h3
  change simpleCoeffUnit D hD q z f x=(∑ a:q.range,a.val z•U a) f x
  rw [h1,h2]
  simp_rw [h3,coreSimpleCell_mem D q]
  by_cases hx:x.1.2=z.1
  · rw [if_pos hx]
    simp only [hx,and_true]
    by_cases hq:q x.1.1=0
    · rw [hq,Finsupp.zero_apply,zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro a ha
      rw [if_neg (by intro h;exact h.2 h.1.symm),mul_zero]
    · let a:q.range:=⟨q x.1.1,SimpleFunc.mem_range_self q x.1.1⟩
      rw [Finset.sum_eq_single a]
      · rw [if_pos ⟨rfl,hq⟩]
      · intro b hb hne
        rw [if_neg (fun h=>hne (Subtype.ext h.1.symm)),mul_zero]
      · simp
  · simp [hx]

def coreFieldLabels (q:CoreSimpleFn (Γ:=Γ) D):Finset Γ:=q.range.biUnion matrixCoreLabels
lemma coreFieldLabels_mem (q:CoreSimpleFn (Γ:=Γ) D)(a:q.range):matrixCoreLabels a.val⊆coreFieldLabels D q:=
  fun _ ht=>Finset.mem_biUnion.mpr ⟨a.val,a.property,ht⟩

lemma coreSimpleOp_as_blocks (q:CoreSimpleFn (Γ:=Γ) D)(F:Finset Γ)(hF:∀a:q.range,matrixCoreLabels a.val⊆F):
    coreSimpleOp D hD q=simpleBlockOp D hD (Function.Embedding.subtype (fun x=>x∈F))
      (coreSimpleCell D q) (coreSimpleCell_measurable D hD q) (fun a=>matrixOnLabels a.val F) :=by
  have hZ:simpleCoeffLabels D q⊆F.product F:=by
    intro z hz
    obtain ⟨a,ha,hz'⟩:=Finset.mem_biUnion.mp hz
    have h:=matrixCoreLabels_mem a z.1 z.2 (Finsupp.mem_support_iff.mp hz')
    exact Finset.mem_product.mpr ⟨hF ⟨a,ha⟩ h.1,hF ⟨a,ha⟩ h.2⟩
  rw [coreSimpleOp_sum_on D hD q _ hZ]
  let C:=fun t s:Γ=>fun a:q.range=>a.val (t,s)•localizedMatrixUnit D hD (coreSimpleCell D q a)
    (coreSimpleCell_measurable D hD q a) t s
  simp_rw [simpleCoeffUnit_as_cells D hD q]
  change (∑ z∈F.product F,∑ a:q.range,C z.1 z.2 a)=_
  calc
    _=∑ t∈F,∑ s∈F,∑ a:q.range,C t s a:=Finset.sum_product F F _
    _=∑ t∈F,∑ a:q.range,∑ s∈F,C t s a:=Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
    _=∑ a:q.range,∑ t∈F,∑ s∈F,C t s a:=Finset.sum_comm
    _=_:=by
      unfold simpleBlockOp finiteBlockOp matrixOnLabels
      apply Finset.sum_congr rfl
      intro a ha
      rw [←Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro i hi
      rw [←Finset.sum_attach]
      rfl
end
end R407

end

/-! ## R407.ActualSimpleFieldNorm -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 330000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

include hD in
lemma coreSimpleCell_measure (q:CoreSimpleFn (Γ:=Γ) D)(a:q.range)(ha:a.val≠0):
    volume (coreSimpleCell D q a)=orbitDomainMeasure D (q ⁻¹' {a.val}):=by
  unfold orbitDomainMeasure
  rw [Measure.comap_apply ((↑):D→RealMat d) Subtype.val_injective
    (fun s hs=>(MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr hs) (volume:Measure (RealMat d)) (q.measurableSet_fiber a.val)]
  congr 1
  unfold coreSimpleCell
  simp [ha]
  rfl

/-- Exact genuine trace moment for any finite-valued matrix-core function
whose nonzero values have finite-measure support. -/
theorem coreSimpleOp_moment_eq (q:CoreSimpleFn (Γ:=Γ) D)(hq:orbitDomainMeasure D {x:D|q x≠0}<∞)
    {p:ℝ}(hp:0<p):
    actualTraceMoment D hD p (coreSimpleOp D hD q)=
      ∫⁻x:D,ENNReal.ofReal ((finitelySupportedSchattenPNorm p (q x))^p) ∂orbitDomainMeasure D :=by
  let F:=coreFieldLabels D q
  have hF:=coreFieldLabels_mem D q
  rw [coreSimpleOp_as_blocks D hD q F hF]
  unfold actualTraceMoment
  rw [actual_simpleBlock_traceMoment D hD _ _ _ (coreSimpleCell_disjoint D q) _ hp
    (coreSimpleCell_sub D q) (coreSimpleCell_finite D hD q hq)]
  let g:=fun a:Γ×Γ→₀ℂ=>ENNReal.ofReal ((finitelySupportedSchattenPNorm p a)^p)
  change _=∫⁻x:D,g (q x) ∂orbitDomainMeasure D
  rw [←show ((q.map g:SimpleFunc D ℝ≥0∞):D→ℝ≥0∞)=fun x=>g (q x) from rfl,
    ]
  rw [SimpleFunc.lintegral_eq_lintegral (q.map g) (orbitDomainMeasure D), SimpleFunc.map_lintegral]
  rw [←Finset.sum_attach q.range (fun a=>g a*orbitDomainMeasure D (q ⁻¹' {a}))]
  apply Finset.sum_congr rfl
  intro a ha
  change volume (coreSimpleCell D q a)*ENNReal.ofReal ((finiteSchatten p (matrixOnLabels a.val F))^p)=
    g a.val * orbitDomainMeasure D (q ⁻¹' {a.val})
  have he:finiteSchatten p (matrixOnLabels a.val F)=finitelySupportedSchattenPNorm p a.val:=by
    exact (finitelySupportedSchattenPNorm_on_labels hp a.val F (hF a)).symm
  rw [he]
  by_cases hz:a.val=0
  · have hzero:finitelySupportedSchattenPNorm p (0:Γ×Γ→₀ℂ)=0:=(finitelySupportedSchattenPNorm_definite hp _).mpr rfl
    simp [coreSimpleCell,hz,g,hzero,Real.zero_rpow hp.ne']
  · rw [coreSimpleCell_measure D hD q a hz,mul_comm]

/-- The simple-field operator really belongs to the bounded finite
trace-Lp core; all finite cells and their exact matrix moments are used. -/
lemma coreSimpleOp_moment_finite (q:CoreSimpleFn (Γ:=Γ) D)(hq:orbitDomainMeasure D {x:D|q x≠0}<∞)
    {p:ℝ}(hp:0<p):actualTraceMoment D hD p (coreSimpleOp D hD q)≠∞:=by
  let F:=coreFieldLabels D q
  rw [coreSimpleOp_as_blocks D hD q F (coreFieldLabels_mem D q)]
  unfold actualTraceMoment
  rw [actual_simpleBlock_traceMoment D hD _ _ _ (coreSimpleCell_disjoint D q) _ hp
    (coreSimpleCell_sub D q) (coreSimpleCell_finite D hD q hq)]
  exact (ENNReal.sum_lt_top.mpr (fun a _=>ENNReal.mul_lt_top (coreSimpleCell_finite D hD q hq a) ENNReal.ofReal_lt_top)).ne

section Bochner
variable (p:ℝ)[Fact (1≤p)]

def coreValueCompletion (a:Γ×Γ→₀ℂ):ActualSchattenCompletion Γ p:=
  @UniformSpace.Completion.coe' (ActualSchattenCore Γ p) _ a
lemma coreValueCompletion_norm (a:Γ×Γ→₀ℂ):‖coreValueCompletion p a‖=finitelySupportedSchattenPNorm p a:=
  by unfold coreValueCompletion; exact @UniformSpace.Completion.norm_coe (ActualSchattenCore Γ p) _ a
lemma coreValueCompletion_zero :coreValueCompletion (Γ:=Γ) p 0=0:=by
  unfold coreValueCompletion
  exact UniformSpace.Completion.coe_zero (α:=ActualSchattenCore Γ p)
lemma coreValueCompletion_add (a b:Γ×Γ→₀ℂ):coreValueCompletion p (a+b)=coreValueCompletion p a+coreValueCompletion p b:=by
  unfold coreValueCompletion
  exact @UniformSpace.Completion.coe_add (ActualSchattenCore Γ p) _ _ _ a b
lemma coreValueCompletion_smul (c:ℂ)(a:Γ×Γ→₀ℂ):coreValueCompletion p (c•a)=c•coreValueCompletion p a:=by
  unfold coreValueCompletion
  exact @UniformSpace.Completion.coe_smul ℂ (ActualSchattenCore Γ p) _ _ _ c a

def coreSimpleValue (q:CoreSimpleFn (Γ:=Γ) D):SimpleFunc D (ActualSchattenCompletion Γ p):=
  q.map (coreValueCompletion p)

lemma coreSimpleValue_memLp (q:CoreSimpleFn (Γ:=Γ) D)(hq:orbitDomainMeasure D {x:D|q x≠0}<∞):
    MemLp (coreSimpleValue D p q) (schattenLpExponent p) (orbitDomainMeasure D):=by
  apply SimpleFunc.memLp_of_finite_measure_preimage
  intro y hy
  apply (measure_mono _).trans_lt hq
  intro x hx
  change q x≠0
  intro hzero
  change coreValueCompletion p (q x)=y at hx
  rw [hzero,coreValueCompletion_zero] at hx
  exact hy hx.symm

def coreSimpleBochner (q:CoreSimpleFn (Γ:=Γ) D)(hq:orbitDomainMeasure D {x:D|q x≠0}<∞):
    ActualSchattenFieldLp (Γ:=Γ) p (orbitDomainMeasure D):=
  (coreSimpleValue_memLp D p q hq).toLp (coreSimpleValue D p q)

/-- Exact norm agreement with the genuine Bochner Lp of Schatten class
fields on the full finite-valued common simple core. -/
theorem coreSimpleBochner_norm_eq (q:CoreSimpleFn (Γ:=Γ) D)(hq:orbitDomainMeasure D {x:D|q x≠0}<∞):
    ‖coreSimpleBochner D p q hq‖=actualTracePNorm D hD p (coreSimpleOp D hD q):=by
  have hp:0<p:=zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)
  unfold coreSimpleBochner actualTracePNorm
  rw [Lp.norm_toLp]
  unfold schattenLpExponent
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
      (coreSimpleValue_memLp D p q hq).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le,
    ←ENNReal.toReal_rpow,coreSimpleOp_moment_eq D hD q hq hp]
  congr 1
  apply congrArg (fun u:ℝ≥0∞=>u.toReal)
  apply lintegral_congr
  intro x
  change ‖coreValueCompletion p (q x)‖ₑ ^ p=ENNReal.ofReal ((finitelySupportedSchattenPNorm p (q x))^p)
  rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,coreValueCompletion_norm]

end Bochner
end
end R407

end
