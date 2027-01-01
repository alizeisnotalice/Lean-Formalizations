module
public import GapChallenge.Shards.Part11
public import Gap.Geometry.RankThreeEnergySplit
public import Gap.Selection.RotationTensorJet
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Gap.Paper.FixedRankHeatAdjoint


/- Original independently audited shadow block: GapChallenge.Paper.FixedRankHeatEnergy -/
section
@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace Metric YauGap.Recovery
open scoped ContDiff Topology InnerProductSpace Interval

namespace YauGap.Geometry

variable {n k : ℕ}
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 2200000

set_option maxHeartbeats 700000 in
theorem fixedRankHeat_derivative (hn : 0 < n) {V : Amb n → FixedRank n k}
    (hV : ContDiff ℝ ∞ V) (x : Amb n) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => fixedRankRotationHeat hn (Real.toNNReal t) V x)
      (fixedRankCasimir (fixedRankRotationHeat hn (Real.toNNReal s) V) x) s := by
  let Q : ℝ → FixedRank n k := fun t => fixedRankRotationHeat hn (Real.toNNReal t) V x
  let D : ℝ → FixedRank n k := fun t =>
    fixedRankCasimir (fixedRankRotationHeat hn (Real.toNNReal t) V) x
  let i : ℝ → ℝ × Amb n := fun t => (t,x)
  have hi : Continuous i := continuous_id.prodMk continuous_const
  let q : ℝ × Amb n → FixedRank n k := fun p => fixedRankRotationHeat hn (Real.toNNReal p.1) V p.2
  let d : ℝ × Amb n → FixedRank n k := fun p =>
    fixedRankCasimir (fixedRankRotationHeat hn (Real.toNNReal p.1) V) p.2
  have hq : Continuous q := fixedRankRotationHeat_joint_continuous hn hV
  have hd : Continuous d := fixedRankCasimir_heat_joint_continuous hn hV
  have hQ : Continuous Q := Continuous.comp (g := q) (f := i) hq hi
  have hD : Continuous D := Continuous.comp (g := d) (f := i) hd hi
  have hInt (r : ℝ) (hr : 0 ≤ r) : (∫ y in 0..r, D y) = Q r - Q 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hr hQ.continuousOn
      (fun y hy => (fixedRankHeat_derivative_right hn hV x hy.1.le).mono (fun _ hz => hz.le))
      (hD.intervalIntegrable 0 r)
  have hFT := intervalIntegral.integral_hasDerivAt_right
    (hD.intervalIntegrable 0 s) hD.aestronglyMeasurable.stronglyMeasurableAtFilter hD.continuousAt
  have he : (fun r => (∫ y in 0..r,D y) + Q 0) =ᶠ[𝓝 s] Q := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    rw [hInt r (mem_Ioi.mp hr).le,sub_add_cancel]
  exact (hFT.add_const (Q 0)).congr_of_eventuallyEq he.symm

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankTimeFTC -/
section
@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace Metric YauGap.Recovery
open scoped ContDiff Topology InnerProductSpace Interval

namespace YauGap.Geometry

variable {n k : ℕ}
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 2200000

set_option maxHeartbeats 500000 in
theorem fixedRankHeat_timeFTC (hn : 0 < n) {V : Amb n → FixedRank n k}
    (hV : ContDiff ℝ ∞ V) (x : Amb n) {t : ℝ} (ht : 0 ≤ t) :
    let Q := fun r : ℝ => fixedRankRotationHeat hn (Real.toNNReal r) V
    (∫ r in 0..t, fixedRankCasimir (Q r) x) = Q t x - V x := by
  let Q : ℝ → Amb n → FixedRank n k := fun r => fixedRankRotationHeat hn (Real.toNNReal r) V
  let i : ℝ → ℝ × Amb n := fun r => (r,x)
  let q : ℝ × Amb n → FixedRank n k := fun p => Q p.1 p.2
  let d : ℝ × Amb n → FixedRank n k := fun p => fixedRankCasimir (Q p.1) p.2
  have hi : Continuous i := continuous_id.prodMk continuous_const
  have hq : Continuous q := fixedRankRotationHeat_joint_continuous hn hV
  have hd : Continuous d := fixedRankCasimir_heat_joint_continuous hn hV
  have hQ : Continuous (fun r => Q r x) := Continuous.comp (g := q) (f := i) hq hi
  have hD : Continuous (fun r => fixedRankCasimir (Q r) x) := Continuous.comp (g := d) (f := i) hd hi
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hQ.continuousOn
    (fun r hr => (fixedRankHeat_derivative_right hn hV x hr.1.le).mono (fun _ hz => hz.le))
    (hD.intervalIntegrable 0 t)
  change (∫ r in 0..t, fixedRankCasimir (Q r) x) = Q t x - Q 0 x at h
  have h₀ : Q 0 = V := by simp only [Q,Real.toNNReal_zero,fixedRankRotationHeat_zero]
  rwa [h₀] at h

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankCasimirJets -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry

variable {n k : ℕ}
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 2200000


set_option backward.isDefEq.respectTransparency false in
theorem fixedRankCasimirHeat_fderiv_joint_continuous (hn : 0 < n)
    {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V) :
    Continuous (fun p : ℝ × Amb n =>
      fderiv ℝ (fixedRankCasimir (fixedRankRotationHeat hn (Real.toNNReal p.1) V)) p.2) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let K := fun i j => planeKilling (e i) (e j)
  let W := fun x (T : End n) => fixedRankPullback T (V (T x))
  let H i j x T := fixedRankLieDerivative (K i j) (fixedRankLieDerivative (K i j) (fun y => W y T)) x
  let D x T := (1/(2*(n : ℝ))) • ∑ i, ∑ j, H i j x T
  have hW : ContDiff ℝ ∞ (Function.uncurry W) := fixedRankPullback_contDiff_param hV
  have hH (i j) : ContDiff ℝ ∞ (Function.uncurry (H i j)) :=
    fixedRankLieDerivative_smooth_family (K i j) (fixedRankLieDerivative_smooth_family (K i j) hW)
  have hD : ContDiff ℝ ∞ (Function.uncurry D) := by
    change ContDiff ℝ ∞ (fun p : Amb n × End n => (1/(2*(n : ℝ))) • ∑ i, ∑ j, H i j p.1 p.2)
    exact (ContDiff.sum fun i _ => ContDiff.sum fun j _ => hH i j).const_smul _
  have he (r : ℝ) : fixedRankCasimir (fixedRankRotationHeat hn (Real.toNNReal r) V) =
      fun x => ∫ g : TensorRotationGroup n, D x (g : End n) ∂tensorHeatLaw n hn (Real.toNNReal r) := by
    funext x
    have hi (i j) : Integrable (fun g : TensorRotationGroup n => H i j x (g : End n))
        (tensorHeatLaw n hn (Real.toNNReal r)) := by
      have hP : Continuous (fun T : End n => (x,T)) := continuous_const.prodMk continuous_id
      have hc : Continuous (fun T : End n => H i j x T) :=
        Continuous.comp (g := Function.uncurry (H i j)) (f := fun T : End n => (x,T)) (hH i j).continuous hP
      exact (hc.comp continuous_subtypeVal).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hSum : (∫ g : TensorRotationGroup n, ∑ i, ∑ j, H i j x (g : End n)
        ∂tensorHeatLaw n hn (Real.toNNReal r)) =
      ∑ i, ∑ j, ∫ g : TensorRotationGroup n, H i j x (g : End n)
        ∂tensorHeatLaw n hn (Real.toNNReal r) := by
      rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum Finset.univ (fun j _ => hi i j)
    change _ = ∫ g : TensorRotationGroup n, (1/(2*(n : ℝ))) • (∑ i, ∑ j, H i j x (g : End n))
      ∂tensorHeatLaw n hn (Real.toNNReal r)
    rw [integral_smul,hSum]
    change (1/(2*(n : ℝ))) • (∑ i, ∑ j, fixedRankLieDerivative (K i j)
      (fixedRankLieDerivative (K i j) (fixedRankRotationHeat hn (Real.toNNReal r) V)) x) =
      (1/(2*(n : ℝ))) • (∑ i, ∑ j, ∫ g : TensorRotationGroup n, H i j x (g : End n)
        ∂tensorHeatLaw n hn (Real.toNNReal r))
    apply congrArg (fun T : FixedRank n k => (1/(2*(n : ℝ))) • T)
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact fixedRankLieDerivative_second_rotation_integral hn (Real.toNNReal r) (K i j) (W := W) hW x
  let U : Amb n × End n → Amb n →L[ℝ] FixedRank n k := fun p => fderiv ℝ (fun y => D y p.2) p.1
  have hU : ContDiff ℝ ∞ U := by
    apply contDiffOn_univ.mp
    have h : ContDiffOn ℝ (∞+1) (Function.uncurry D) (univ ×ˢ univ) := hD.contDiffOn
    simpa only [U,univ_prod_univ] using h.fderiv_left (n := ∞) isOpen_univ
  let i : Amb n × TensorRotationGroup n → Amb n × End n := fun p => (p.1,(p.2 : End n))
  have hi : Continuous i := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hEq (p : ℝ × Amb n) :
      fderiv ℝ (fixedRankCasimir (fixedRankRotationHeat hn (Real.toNNReal p.1) V)) p.2 =
      ∫ g : TensorRotationGroup n, (U ∘ i) (p.2,g) ∂tensorHeatLaw n hn (Real.toNNReal p.1) := by
    rw [he]
    exact (rotationHeat_fderiv hn (Real.toNNReal p.1) hD p.2).fderiv
  simp_rw [hEq]
  exact tensorHeatLaw_integral_joint_continuous hn (hU.continuous.comp hi)

set_option backward.isDefEq.respectTransparency false in
theorem fixedRankHeat_fderiv_time_derivative (hn : 0 < n)
    {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V) {r : ℝ} (hr : 0 < r) (x : Amb n) :
    let W := fun l => fixedRankRotationHeat hn (Real.toNNReal l) V
    HasDerivAt (fun l => fderiv ℝ (W l) x) (fderiv ℝ (fixedRankCasimir (W r)) x) r := by
  let W l := fixedRankRotationHeat hn (Real.toNNReal l) V
  let G l := fixedRankCasimir (W l)
  have hGc : Continuous (Function.uncurry G) := fixedRankCasimir_heat_joint_continuous hn hV
  have hGj : Continuous (fun p : ℝ × Amb n => fderiv ℝ (G p.1) p.2) :=
    fixedRankCasimirHeat_fderiv_joint_continuous hn hV
  have hg (l : ℝ) : Differentiable ℝ (G l) :=
    (fixedRankCasimir_contDiff (fixedRankRotationHeat_contDiff hn _ hV)).differentiable (by simp)
  let flip : Amb n × ℝ → ℝ × Amb n := Prod.swap
  have hFlip : Continuous flip := continuous_swap
  have hG : Continuous (fun p : Amb n × ℝ => G p.2 p.1) :=
    Continuous.comp (g := Function.uncurry G) (f := flip) hGc hFlip
  have hGd : Continuous (fun p : Amb n × ℝ => fderiv ℝ (G p.2) p.1) :=
    Continuous.comp (g := fun p : ℝ × Amb n => fderiv ℝ (G p.1) p.2) (f := flip) hGj hFlip
  exact hasDerivAt_fderiv_of_time_primitive (W := W) (G := G) (hV.differentiable (by simp))
    hg hG hGd (fun l hl y => fixedRankHeat_timeFTC hn hV y hl) hr x

private theorem fixedRankSmoothFamily_fderiv_joint_continuous (hn : 0 < n) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Amb n → End n → F} (hW : ContDiff ℝ ∞ (Function.uncurry W)) :
    Continuous (fun p : ℝ × Amb n =>
      fderiv ℝ (fun y => ∫ g : TensorRotationGroup n, W y (g : End n)
        ∂tensorHeatLaw n hn (Real.toNNReal p.1)) p.2) := by
  let U : Amb n × End n → Amb n →L[ℝ] F :=
    fun p => fderiv ℝ (fun y => W y p.2) p.1
  have hU : ContDiff ℝ ∞ U := by
    apply contDiffOn_univ.mp
    have h : ContDiffOn ℝ (∞+1) (Function.uncurry W) (univ ×ˢ univ) := hW.contDiffOn
    simpa only [U,univ_prod_univ] using h.fderiv_left (n := ∞) isOpen_univ
  let i : Amb n × TensorRotationGroup n → Amb n × End n := fun p => (p.1,(p.2 : End n))
  have hi : Continuous i := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have h := tensorHeatLaw_integral_joint_continuous (F := Amb n →L[ℝ] F) hn (hU.continuous.comp hi)
  have hEq (p : ℝ × Amb n) :
      fderiv ℝ (fun y => ∫ g : TensorRotationGroup n, W y (g : End n)
        ∂tensorHeatLaw n hn (Real.toNNReal p.1)) p.2 =
      ∫ g : TensorRotationGroup n, (U ∘ i) (p.2,g)
        ∂tensorHeatLaw n hn (Real.toNNReal p.1) :=
    (rotationHeat_fderiv hn (Real.toNNReal p.1) hW p.2).fderiv
  simp_rw [hEq]
  exact h

theorem fixedRankRotationHeat_fderiv_joint_continuous (hn : 0 < n)
    {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V) :
    Continuous (fun p : ℝ × Amb n => fderiv ℝ (fixedRankRotationHeat hn (Real.toNNReal p.1) V) p.2) :=
  fixedRankSmoothFamily_fderiv_joint_continuous hn
    (W := fun x T => fixedRankPullback T (V (T x))) (fixedRankPullback_contDiff_param hV)

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankJet -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n k : ℕ}
set_option maxHeartbeats 2000000

abbrev FixedRankLieJetSpace (n k : ℕ) := PiLp 2 (fun _ : RotationPlanes n => FixedRank n k)

def fixedRankJet (V : Amb n → FixedRank n k) (x : Amb n) : FixedRankLieJetSpace n k :=
  WithLp.toLp 2 (fun p : RotationPlanes n =>
    Real.sqrt (1/(2*(n : ℝ))) • fixedRankLieDerivative (coordinateKilling p) V x)

def fixedRankWeightJet (φ : Amb n → ℝ) (T : FixedRank n k) (x : Amb n) : FixedRankLieJetSpace n k :=
  WithLp.toLp 2 (fun p : RotationPlanes n =>
    (Real.sqrt (1/(2*(n : ℝ))) * fderiv ℝ φ x (coordinateKilling p x)) • T)

theorem fixedRankWeightJet_norm (hn : 0 < n) (φ : Amb n → ℝ) (T : FixedRank n k)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖fixedRankWeightJet φ T x‖ = ‖gradS φ x‖*‖T‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ p : RotationPlanes n,
      ‖(Real.sqrt (1/(2*(n : ℝ))) * fderiv ℝ φ x (coordinateKilling p x)) • T‖^2)
      = (‖gradS φ x‖*‖T‖)^2
  have h (p : RotationPlanes n) :
      ‖(Real.sqrt (1/(2*(n : ℝ))) * fderiv ℝ φ x (coordinateKilling p x)) • T‖^2 =
      (1/(2*(n : ℝ)))*(fderiv ℝ φ x (coordinateKilling p x))^2*‖T‖^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
  simp only [h]
  rw [← Finset.sum_mul,← Finset.mul_sum,coordinateKilling_scalar_energy hn φ hx,mul_pow]

theorem fixedRankJet_continuous {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V) :
    Continuous (fixedRankJet V) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : RotationPlanes n => FixedRank n k)).symm.continuous.comp
  apply continuous_pi
  intro p
  exact (fixedRankLieDerivative_contDiff (coordinateKilling p) hV).continuous.const_smul
    (Real.sqrt (1/(2*(n : ℝ))))

theorem fixedRankWeightJet_continuous {V : Amb n → FixedRank n k} (hV : Continuous V)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (fun x => fixedRankWeightJet φ (V x) x) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : RotationPlanes n => FixedRank n k)).symm.continuous.comp
  apply continuous_pi
  intro p
  have h := (hφ.continuous_fderiv (by simp)).clm_apply (coordinateKilling p).continuous
  exact (h.const_mul _).smul hV

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankSlotOperator -/
section
@[expose] public noncomputable section
namespace YauGap.Geometry
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
set_option maxHeartbeats 1600000
variable {n k:ℕ}

def fixedRankSlot (K:End n)(T:FixedRank n k):FixedRank n k:=
  fderiv ℝ (fun A:End n=>fixedRankPullback A T) 1 K

theorem fixedRankSlot_add (K:End n)(T U:FixedRank n k):fixedRankSlot K (T+U)=fixedRankSlot K T+fixedRankSlot K U:=by
  let F:End n→FixedRank n k:=fun A=>fixedRankPullback A T
  let G:End n→FixedRank n k:=fun A=>fixedRankPullback A U
  have hF:ContDiff ℝ ∞ F:=fixedRankPullback_smooth contDiff_id contDiff_const
  have hG:ContDiff ℝ ∞ G:=fixedRankPullback_smooth contDiff_id contDiff_const
  have he:(fun A:End n=>fixedRankPullback A (T+U))=F+G:=by ext1 A;exact map_add _ _ _
  unfold fixedRankSlot
  rw [he,fderiv_add (hF.differentiable (by simp) 1) (hG.differentiable (by simp) 1)]
  rfl

theorem fixedRankSlot_smul (K:End n)(r:ℝ)(T:FixedRank n k):fixedRankSlot K (r•T)=r•fixedRankSlot K T:=by
  let F:End n→FixedRank n k:=fun A=>fixedRankPullback A T
  have hF:ContDiff ℝ ∞ F:=fixedRankPullback_smooth contDiff_id contDiff_const
  have he:(fun A:End n=>fixedRankPullback A (r•T))=r•F:=by ext1 A;exact map_smul _ _ _
  unfold fixedRankSlot
  rw [he,fderiv_const_smul (hF.differentiable (by simp) 1)]
  rfl

def fixedRankSlotCLM (K:End n):FixedRank n k→L[ℝ]FixedRank n k:=
  ({toFun:=fixedRankSlot K,map_add':=fixedRankSlot_add K,map_smul':=fixedRankSlot_smul K}:
    FixedRank n k→ₗ[ℝ]FixedRank n k).toContinuousLinearMap

theorem fixedRankLieDerivative_decompose (K:End n){V:Amb n→FixedRank n k}
    (hV:ContDiff ℝ ∞ V)(x:Amb n):
    fixedRankLieDerivative K V x=fderiv ℝ V x (K x)+fixedRankSlotCLM K (V x):=by
  let F:End n×FixedRank n k→FixedRank n k:=fun p=>fixedRankPullback p.1 p.2
  let G:End n→End n×FixedRank n k:=fun A=>(A,V (A x))
  let A:End n→L[ℝ]Amb n:=ContinuousLinearMap.apply ℝ (Amb n) x
  have hF:ContDiff ℝ ∞ F:=fixedRankPullback_smooth contDiff_fst contDiff_snd
  have hVd:HasFDerivAt (fun K:End n=>V (K x)) ((fderiv ℝ V x).comp A) 1:=by
    have h:HasFDerivAt A A (1:End n):=A.hasFDerivAt
    change HasFDerivAt (fun K:End n=>K x) A 1 at h
    have h₁:=((hV.differentiable (by simp) x).hasFDerivAt)
    have hm:(1:End n) x=x:=rfl
    exact (hm.symm ▸ h₁).comp 1 h
  have hG:HasFDerivAt G ((ContinuousLinearMap.id ℝ (End n)).prod ((fderiv ℝ V x).comp A)) 1:=
    (hasFDerivAt_id (1:End n)).prodMk hVd
  have hFG:=((hF.differentiable (by simp) (G 1)).hasFDerivAt).comp 1 hG
  have hEval:(fixedRankLieDerivative K V x)=fderiv ℝ F (1,V x) (K,fderiv ℝ V x (K x)):=by
    unfold fixedRankLieDerivative
    change fderiv ℝ (F ∘ G) 1 K=_
    rw [hFG.fderiv]
    rfl
  rw [hEval,show (K,fderiv ℝ V x (K x))=(0,fderiv ℝ V x (K x))+(K,0) by simp,map_add,
    ←fderiv_prod_right_apply hF 1 (V x),←fderiv_prod_left_apply hF 1 K (V x)]
  have he:(fun T:FixedRank n k=>F (1,T))=id:=funext fixedRankPullback_one
  rw [he,fderiv_id]
  rfl

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankJetGreen -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n k : ℕ}
set_option maxHeartbeats 2000000

def fixedRankHeatD (V : Amb n → FixedRank n k) : Amb n → FixedRank n k := fun x => -fixedRankCasimir V x

theorem fixedRankJet_inner (V W : Amb n → FixedRank n k) (x : Amb n) :
    ⟪fixedRankJet V x,fixedRankJet W x⟫_ℝ = (1/(2*(n : ℝ)))*∑ p : RotationPlanes n,
      ⟪fixedRankLieDerivative (coordinateKilling p) V x,
        fixedRankLieDerivative (coordinateKilling p) W x⟫_ℝ := by
  rw [PiLp.inner_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  change ⟪Real.sqrt (1/(2*(n : ℝ))) • fixedRankLieDerivative (coordinateKilling p) V x,
    Real.sqrt (1/(2*(n : ℝ))) • fixedRankLieDerivative (coordinateKilling p) W x⟫_ℝ = _
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← pow_two,Real.sq_sqrt (by positivity)]

theorem round_fixedRankJet_green (hn : 0 < n) {V W : Amb n → FixedRank n k}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    (∫ x,⟪fixedRankHeatD V x,W x⟫_ℝ ∂round n) =
      ∫ x,⟪fixedRankJet V x,fixedRankJet W x⟫_ℝ ∂round n := by
  let F (p : RotationPlanes n) x :=
    ⟪fixedRankLieDerivative (coordinateKilling p) V x,fixedRankLieDerivative (coordinateKilling p) W x⟫_ℝ
  have hI (p : RotationPlanes n) : Integrable (F p) (round n) :=
    (Smoothing.round_param n).integrable
      ((fixedRankLieDerivative_contDiff (coordinateKilling p) hV).continuous.inner
        (fixedRankLieDerivative_contDiff (coordinateKilling p) hW).continuous)
  simp_rw [fixedRankJet_inner]
  change _ = ∫ x,(1/(2*(n : ℝ)))*∑ p : RotationPlanes n,F p x ∂round n
  rw [integral_const_mul,integral_finsetSum Finset.univ (fun p _ => hI p),Fintype.sum_prod_type]
  unfold fixedRankHeatD
  simp only [inner_neg_left,integral_neg]
  change -roundFixedRankPair n (fixedRankCasimir V) W = _
  rw [round_fixedRank_casimir_pair hn hV hW,neg_neg]
  rfl

theorem fixedRankLieDerivative_scalar_mul (K : End n) {f : Amb n → ℝ} {V : Amb n → FixedRank n k}
    (hf : ContDiff ℝ ∞ f) (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    fixedRankLieDerivative K (fun y => f y • V y) x =
      fderiv ℝ f x (K x) • V x + f x • fixedRankLieDerivative K V x := by
  have hd : fderiv ℝ (fun y => f y • V y) x =
      f x • fderiv ℝ V x + (fderiv ℝ f x).smulRight (V x) :=
    fderiv_smul (hf.differentiable (by simp) x) (hV.differentiable (by simp) x)
  have hF:ContDiff ℝ ∞ (fun y=>f y•V y):=hf.smul hV
  rw [fixedRankLieDerivative_decompose K hF x,fixedRankLieDerivative_decompose K hV x]
  let J := fixedRankSlotCLM (k:=k) K
  change fderiv ℝ (fun y => f y • V y) x (K x)+J (f x • V x) =
    fderiv ℝ f x (K x) • V x + f x • (fderiv ℝ V x (K x)+J (V x))
  rw [hd,map_smul,smul_add]
  change (f x • fderiv ℝ V x (K x)+fderiv ℝ f x (K x) • V x)+f x • J (V x) = _
  abel

theorem fixedRankJet_exp_mul {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {W : Amb n → FixedRank n k} (hW : ContDiff ℝ ∞ W) (x : Amb n) :
    fixedRankJet (fun y => Real.exp (φ y) • W y) x =
        Real.exp (φ x) • (fixedRankJet W x+fixedRankWeightJet φ (W x) x) := by
  ext p : 1
  let K := coordinateKilling p
  let c := Real.sqrt (1/(2*(n : ℝ)))
  change c • fixedRankLieDerivative K (fun y => Real.exp (φ y) • W y) x =
    Real.exp (φ x) • (c • fixedRankLieDerivative K W x+(c*fderiv ℝ φ x (K x)) • W x)
  have hE : ContDiff ℝ ∞ (fun y => Real.exp (φ y)) := Real.contDiff_exp.comp hφ
  have hD : fderiv ℝ (fun y => Real.exp (φ y)) x (K x) =
      Real.exp (φ x)*fderiv ℝ φ x (K x) := by
    rw [fderiv_exp (hφ.differentiable (by simp) x)]
    rfl
  rw [fixedRankLieDerivative_scalar_mul K hE hW,hD]
  simp only [smul_add,smul_smul]
  rw [add_comm]
  congr 2 <;> ring

theorem fixedRankWeightJet_two_smul {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (T : FixedRank n k) (x : Amb n) :
    fixedRankWeightJet (fun y => 2*φ y) T x = (2:ℝ) • fixedRankWeightJet φ T x := by
  ext p : 1
  let c := Real.sqrt (1/(2*(n : ℝ)))
  change (c*fderiv ℝ (fun y => 2*φ y) x (coordinateKilling p x)) • T =
    (2:ℝ) • ((c*fderiv ℝ φ x (coordinateKilling p x)) • T)
  have hD : fderiv ℝ (fun y => 2*φ y) x (coordinateKilling p x) =
      2*fderiv ℝ φ x (coordinateKilling p x) := by
    rw [fderiv_const_mul (hφ.differentiable (by simp) x)]
    rfl
  rw [hD,smul_smul]
  congr 1
  ring

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankWeightedGreen -/
section
@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n k : ℕ}
set_option maxHeartbeats 2000000

/-- Weighted Green identity for the actual rotation generator on three slots. -/
theorem round_fixedRankJet_weighted_green (hn : 0 < n) {V W : Amb n → FixedRank n k}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (∫ x,⟪Real.exp (φ x) • fixedRankHeatD V x,
      Real.exp (φ x) • W x⟫_ℝ ∂round n) =
      (∫ x,⟪Real.exp (φ x) • fixedRankJet V x,
        Real.exp (φ x) • fixedRankJet W x⟫_ℝ ∂round n) +
        2*(∫ x,⟪Real.exp (φ x) • fixedRankJet V x,
          Real.exp (φ x) • fixedRankWeightJet φ (W x) x⟫_ℝ ∂round n) := by
  let a := fun x => Real.exp (φ x)
  let P := fun x => Real.exp (2*φ x) • W x
  have hP : ContDiff ℝ ∞ P :=
    (Real.contDiff_exp.comp (contDiff_const.mul hφ)).smul hW
  have hL : (∫ x,⟪a x • fixedRankHeatD V x,
      a x • W x⟫_ℝ ∂round n) =
      ∫ x,⟪fixedRankHeatD V x,P x⟫_ℝ ∂round n := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ⟪a x • fixedRankHeatD V x,
        a x • W x⟫_ℝ =
        ⟪fixedRankHeatD V x,P x⟫_ℝ
      unfold P a
      rw [real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
        ← mul_assoc,← Real.exp_add]
      congr 2
      ring
  rw [hL,round_fixedRankJet_green hn hV hP]
  let B := fun x => ⟪a x • fixedRankJet V x,a x • fixedRankJet W x⟫_ℝ
  let C := fun x => ⟪a x • fixedRankJet V x,a x • fixedRankWeightJet φ (W x) x⟫_ℝ
  have ha : Continuous a := Real.continuous_exp.comp hφ.continuous
  have hJ := ha.smul (fixedRankJet_continuous hV)
  have hB : Integrable B (round n) :=
    (Smoothing.round_param n).integrable (hJ.inner (ha.smul (fixedRankJet_continuous hW)))
  have hC : Integrable C (round n) :=
    (Smoothing.round_param n).integrable (hJ.inner (ha.smul (fixedRankWeightJet_continuous hW.continuous hφ)))
  change _ = (∫ x,B x ∂round n)+2*(∫ x,C x ∂round n)
  rw [← integral_const_mul, ← integral_add hB (hC.const_mul _)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change ⟪fixedRankJet V x,fixedRankJet P x⟫_ℝ = B x+2*C x
    have hE := fixedRankJet_exp_mul (contDiff_const.mul hφ : ContDiff ℝ ∞ (fun y => 2*φ y)) hW x
    change fixedRankJet P x = _ at hE
    rw [hE,fixedRankWeightJet_two_smul hφ,real_inner_smul_right,inner_add_right,
      real_inner_smul_right]
    unfold B C a
    simp only [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← Real.exp_add]
    rw [show φ x+φ x = 2*φ x by ring]
    ring

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankHeatJet -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n k : ℕ}
set_option maxHeartbeats 2200000


set_option backward.isDefEq.respectTransparency false in
theorem fixedRankLieDerivative_time_derivative {U : ℝ → Amb n → FixedRank n k} {P : Amb n → FixedRank n k}
    {r : ℝ} {x : Amb n} (K : End n)
    (hSmooth:∀s,ContDiff ℝ ∞ (U s))(hP:ContDiff ℝ ∞ P)
    (hU : HasDerivAt (fun s => U s x) (P x) r)
    (hD : HasDerivAt (fun s => fderiv ℝ (U s) x) (fderiv ℝ P x) r) :
    HasDerivAt (fun s => fixedRankLieDerivative K (U s) x) (fixedRankLieDerivative K P x) r := by
  let A : (Amb n →L[ℝ] FixedRank n k) →L[ℝ] FixedRank n k :=
    ContinuousLinearMap.apply ℝ (FixedRank n k) (K x)
  have hA : HasDerivAt (fun s => A (fderiv ℝ (U s) x)) (A (fderiv ℝ P x)) r := by
    have hAt : HasFDerivAt (⇑A) A (fderiv ℝ (U r) x) :=
      ContinuousLinearMap.hasFDerivAt A (x := fderiv ℝ (U r) x)
    exact hAt.comp_hasDerivAt r (f := fun s => fderiv ℝ (U s) x) hD
  have hS := (fixedRankSlotCLM K).hasFDerivAt.comp_hasDerivAt r hU
  simp_rw [fixedRankLieDerivative_decompose K (hSmooth _) x,fixedRankLieDerivative_decompose K hP x]
  exact hA.fun_add hS

theorem fixedRankJet_time_derivative {U : ℝ → Amb n → FixedRank n k} {P : Amb n → FixedRank n k}
    {r : ℝ} {x : Amb n}
    (hSmooth:∀s,ContDiff ℝ ∞ (U s))(hP:ContDiff ℝ ∞ P)
    (hU : HasDerivAt (fun s => U s x) (P x) r)
    (hD : HasDerivAt (fun s => fderiv ℝ (U s) x) (fderiv ℝ P x) r) :
    HasDerivAt (fun s => fixedRankJet (U s) x) (fixedRankJet P x) r := by
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : RotationPlanes n => FixedRank n k)).symm
  let c := Real.sqrt (1/(2*(n : ℝ)))
  have h (p : RotationPlanes n) :
      HasDerivAt (fun s => c • fixedRankLieDerivative (coordinateKilling p) (U s) x)
        (c • fixedRankLieDerivative (coordinateKilling p) P x) r :=
    (fixedRankLieDerivative_time_derivative _ hSmooth hP hU hD).const_smul c
  have he := hasDerivAt_pi.mpr h
  exact E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r he

theorem fixedRankJet_joint_continuous {U : ℝ → Amb n → FixedRank n k}
    (hSmooth:∀s,ContDiff ℝ ∞ (U s))
    (hU : Continuous (Function.uncurry U))
    (hD : Continuous (fun p : ℝ × Amb n => fderiv ℝ (U p.1) p.2)) :
    Continuous (fun p : ℝ × Amb n => fixedRankJet (U p.1) p.2) := by
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : RotationPlanes n => FixedRank n k)).symm
  let c := Real.sqrt (1/(2*(n : ℝ)))
  apply E.continuous.comp
  apply continuous_pi
  intro p
  let K := coordinateKilling p
  have hA := hD.clm_apply (K.continuous.comp continuous_snd)
  have hS := (fixedRankSlotCLM K).continuous.comp hU
  have hEq:(fun p:ℝ×Amb n=>fixedRankLieDerivative K (U p.1) p.2)=
      fun p=>fderiv ℝ (U p.1) p.2 (K p.2)+(fixedRankSlotCLM K) (U p.1 p.2):=
    funext fun p=>fixedRankLieDerivative_decompose K (hSmooth p.1) p.2
  have hEq':(fun q:ℝ×Amb n=>c•fixedRankLieDerivative K (U q.1) q.2)=
      fun q=>c•(fderiv ℝ (U q.1) q.2 (K q.2)+(fixedRankSlotCLM K) (U q.1 q.2)):=
    funext fun q=>congrArg (fun z:FixedRank n k=>c•z) (fixedRankLieDerivative_decompose K (hSmooth q.1) q.2)
  change Continuous (fun q:ℝ×Amb n=>c•fixedRankLieDerivative K (U q.1) q.2)
  rw [hEq']
  exact (hA.add hS).const_smul c

theorem fixedRankJet_neg {V : Amb n → FixedRank n k} (hV:ContDiff ℝ ∞ V)(x : Amb n) :
    fixedRankJet (fun y => -V y) x = -fixedRankJet V x := by
  ext p : 1
  let c := Real.sqrt (1/(2*(n : ℝ)))
  let K := coordinateKilling p
  change c • fixedRankLieDerivative K (fun y => -V y) x = -(c • fixedRankLieDerivative K V x)
  have he : fixedRankLieDerivative K (fun y => -V y) x = -(fixedRankLieDerivative K V x) := by
    have hN':ContDiff ℝ ∞ (fun y=>-V y):=hV.neg
    rw [fixedRankLieDerivative_decompose K hN' x,fixedRankLieDerivative_decompose K hV x]
    let J := fixedRankSlotCLM (k:=k) K
    change fderiv ℝ (fun y => -V y) x (K x)+J (-V x) = -(fderiv ℝ V x (K x)+J (V x))
    have hN : fderiv ℝ (fun y => -V y) x = -fderiv ℝ V x := fderiv_neg (f := V) (x := x)
    rw [hN,map_neg]
    change -fderiv ℝ V x (K x)+ -J (V x) = _
    abel
  rw [he,smul_neg]

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankDavies -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n k : ℕ}
set_option maxHeartbeats 2400000


set_option backward.isDefEq.respectTransparency false in
theorem fixedRankHeat_weighted_davies (hn : 0 < n) {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ) {Λ l : ℝ} (hΛ : 0 ≤ Λ) (hl : 0 ≤ l)
    (hφG : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS φ x‖ ≤ Λ) :
    let W := fixedRankRotationHeat hn (Real.toNNReal l) V
    (∫ x,‖Real.exp (φ x) • W x‖^2 ∂round n) +
      l*(∫ x,‖Real.exp (φ x) • fixedRankJet W x‖^2 ∂round n) ≤
        Real.exp (4*Λ^2*l)*(∫ x,‖Real.exp (φ x) • V x‖^2 ∂round n) := by
  let a := fun x => Real.exp (φ x)
  let W r := fixedRankRotationHeat hn (Real.toNNReal r) V
  let D r := fixedRankHeatD (W r)
  let U r x := a x • W r x
  let P r x := a x • D r x
  let U₁ r x := a x • fixedRankJet (W r) x
  let P₁ r x := a x • fixedRankJet (D r) x
  let C₀ r x := a x • fixedRankWeightJet φ (W r x) x
  let C₁ r x := a x • fixedRankWeightJet φ (D r x) x
  have ha : Continuous a := Real.continuous_exp.comp hφ.continuous
  have ha' := ha.comp (continuous_snd : Continuous (Prod.snd : ℝ × Amb n → Amb n))
  have hW (r : ℝ) : ContDiff ℝ ∞ (W r) := fixedRankRotationHeat_contDiff hn _ hV
  have hD (r : ℝ) : ContDiff ℝ ∞ (D r) := (fixedRankCasimir_contDiff (hW r)).neg
  have hWc : Continuous (Function.uncurry W) := fixedRankRotationHeat_joint_continuous hn hV
  have hDc : Continuous (Function.uncurry D) := (fixedRankCasimir_heat_joint_continuous hn hV).neg
  have hWj := fixedRankRotationHeat_fderiv_joint_continuous hn hV
  let G r := fixedRankCasimir (W r)
  have hGc : Continuous (Function.uncurry G) := fixedRankCasimir_heat_joint_continuous hn hV
  have hGj : Continuous (fun p : ℝ × Amb n => fderiv ℝ (G p.1) p.2) :=
    fixedRankCasimirHeat_fderiv_joint_continuous hn hV
  have hUc : Continuous (Function.uncurry U) := ha'.smul hWc
  have hPc : Continuous (Function.uncurry P) := ha'.smul hDc
  have hU₁c : Continuous (Function.uncurry U₁) :=
    ha'.smul (fixedRankJet_joint_continuous hW hWc hWj)
  have hP₁c : Continuous (Function.uncurry P₁) := by
    have he : Function.uncurry P₁ = fun p : ℝ × Amb n => -(a p.2 • fixedRankJet (G p.1) p.2) := by
      funext p
      change a p.2 • fixedRankJet (fun y => -G p.1 y) p.2 = _
      rw [fixedRankJet_neg (fixedRankCasimir_contDiff (hW p.1)),smul_neg]
    rw [he]
    exact (ha'.smul (fixedRankJet_joint_continuous (fun r=>fixedRankCasimir_contDiff (hW r)) hGc hGj)).neg
  have hC₀ (r : ℝ) : Continuous (C₀ r) :=
    ha.smul (fixedRankWeightJet_continuous (hW r).continuous hφ)
  have hC₁ (r : ℝ) : Continuous (C₁ r) :=
    ha.smul (fixedRankWeightJet_continuous (hD r).continuous hφ)
  have hUD (r : ℝ) (hr : 0 < r) (x : Amb n) : HasDerivAt (fun s => U s x) (-P r x) r := by
    change HasDerivAt (fun s => a x • W s x)
      (-(a x • (-(fixedRankCasimir (W r) x)))) r
    rw [smul_neg,neg_neg]
    exact (fixedRankHeat_derivative hn hV x hr).const_smul (a x)
  have hJD (r : ℝ) (hr : 0 < r) (x : Amb n) :
      HasDerivAt (fun s => U₁ s x) (-P₁ r x) r := by
    have hFd := fixedRankHeat_fderiv_time_derivative hn hV hr x
    have h := fixedRankJet_time_derivative hW (fixedRankCasimir_contDiff (hW r)) (fixedRankHeat_derivative hn hV x hr) hFd
    change HasDerivAt (fun s => a x • fixedRankJet (W s) x)
      (-(a x • fixedRankJet (fun y => -G r y) x)) r
    rw [fixedRankJet_neg (fixedRankCasimir_contDiff (hW r)),smul_neg,neg_neg]
    exact h.const_smul (a x)
  have hBound (F : Amb n → FixedRank n k) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      ‖a x • fixedRankWeightJet φ (F x) x‖ ≤ Λ*‖a x • F x‖ := by
    simp only [norm_smul,fixedRankWeightJet_norm hn φ (F x) hx]
    change ‖a x‖ * (‖gradS φ x‖*‖F x‖) ≤
      Λ*(‖a x‖*‖F x‖)
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hφG x hx) (norm_nonneg (F x))) (norm_nonneg (a x))
    exact h.trans_eq (by ring)
  have hGreen₀ (r : ℝ) (_ : 0 < r) : (∫ x,⟪U r x,P r x⟫_ℝ ∂round n) =
      (∫ x,‖U₁ r x‖^2 ∂round n)+2*(∫ x,⟪U₁ r x,C₀ r x⟫_ℝ ∂round n) := by
    have hEq : (∫ x,⟪P r x,U r x⟫_ℝ ∂round n) =
        (∫ x,⟪U₁ r x,U₁ r x⟫_ℝ ∂round n)+2*(∫ x,⟪U₁ r x,C₀ r x⟫_ℝ ∂round n) :=
      round_fixedRankJet_weighted_green hn (hW r) (hW r) hφ
    simpa only [real_inner_comm (P r _) (U r _),real_inner_self_eq_norm_sq] using hEq
  have hGreen₁ (r : ℝ) (_ : 0 < r) : (∫ x,⟪U₁ r x,P₁ r x⟫_ℝ ∂round n) =
      (∫ x,‖P r x‖^2 ∂round n)-2*(∫ x,⟪U₁ r x,C₁ r x⟫_ℝ ∂round n) := by
    have he : (∫ x,⟪P r x,P r x⟫_ℝ ∂round n) =
        (∫ x,⟪U₁ r x,P₁ r x⟫_ℝ ∂round n)+2*(∫ x,⟪U₁ r x,C₁ r x⟫_ℝ ∂round n) :=
      round_fixedRankJet_weighted_green hn (hW r) (hD r) hφ
    simpa only [real_inner_self_eq_norm_sq] using eq_sub_of_add_eq he.symm
  have h := round_weighted_heat_jet_bound (U := U) (P := P) (V₁ := U₁) (Q := P₁)
    (B₀ := C₀) (B₁ := C₁) hUc hPc hU₁c hP₁c hC₀ hC₁
    (fun r hr x _ => hUD r hr x) (fun r hr x _ => hJD r hr x) hΛ hl
    (fun r x hx => hBound (W r) x hx) (fun r x hx => hBound (D r) x hx) hGreen₀ hGreen₁
  change (∫ x,‖U l x‖^2 ∂round n)+l*(∫ x,‖U₁ l x‖^2 ∂round n) ≤
    Real.exp (4*Λ^2*l)*(∫ x,‖a x • V x‖^2 ∂round n)
  simpa only [U,W,Real.toNNReal_zero,fixedRankRotationHeat_zero] using h

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankDaviesNorm -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n k : ℕ}
set_option maxHeartbeats 2200000

def fixedRankRoundL2 (V : Amb n → FixedRank n k) : ℝ :=
  Real.sqrt (∫ x,‖V x‖^2 ∂round n)

def fixedRankRoundH1 (t : ℝ) (V : Amb n → FixedRank n k) : ℝ :=
  Real.sqrt ((∫ x, ‖fixedRankJet V x‖^2 ∂round n) +
    t⁻¹*(∫ x,‖V x‖^2 ∂round n))

def exponentialFixedRank (φ : Amb n → ℝ) (V : Amb n → FixedRank n k) : Amb n → FixedRank n k :=
  fun x => Real.exp (φ x) • V x

theorem exponentialFixedRank_smooth {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (exponentialFixedRank φ V) :=
  (Real.contDiff_exp.comp hφ).smul hV

theorem fixedRankRoundL2_nonneg (V : Amb n → FixedRank n k) : 0 ≤ fixedRankRoundL2 V := Real.sqrt_nonneg _

theorem fixedRankRoundH1_nonneg (t : ℝ) (V : Amb n → FixedRank n k) : 0 ≤ fixedRankRoundH1 t V := Real.sqrt_nonneg _

private theorem norm_add_sq_le (E : Type*) [NormedAddCommGroup E] (u v : E) :
    ‖u+v‖^2 ≤ 2*‖u‖^2+2*‖v‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith only [h,sq_nonneg (‖u‖-‖v‖)]

theorem exponentialFixedRank_jet_sq_le (hn : 0 < n)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ) {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hB : ‖gradS φ x‖ ≤ Λ) :
    ‖fixedRankJet (exponentialFixedRank φ V) x‖^2 ≤
      2*‖Real.exp (φ x) • fixedRankJet V x‖^2 +
      2*Λ^2*‖exponentialFixedRank φ V x‖^2 := by
  have he : fixedRankJet (exponentialFixedRank φ V) x =
      (Real.exp (φ x) • fixedRankJet V x) +
        (Real.exp (φ x) • fixedRankWeightJet φ (V x) x) :=
    (fixedRankJet_exp_mul hφ hV x).trans (smul_add _ _ _)
  have hJ : ‖Real.exp (φ x) • fixedRankWeightJet φ (V x) x‖ ≤
      Λ*‖exponentialFixedRank φ V x‖ := by
    rw [exponentialFixedRank,norm_smul,norm_smul,fixedRankWeightJet_norm hn φ (V x) hx]
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB (norm_nonneg (V x))) (norm_nonneg (Real.exp (φ x)))
    exact hh.trans_eq (by ring)
  have h := pow_le_pow_left₀ (norm_nonneg _) hJ 2
  rw [mul_pow] at h
  change _ ≤ Λ^2*‖exponentialFixedRank φ V x‖^2 at h
  rw [he]
  exact (norm_add_sq_le _ _ _).trans (by linarith only [h])

theorem fixedRankRoundH1_weighted_heat (hn : 0 < n)
    {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {Λ l t : ℝ} (hΛ : 0 ≤ Λ) (hl : 0 < l) (ht : 0 < t)
    (hφG : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS φ x‖ ≤ Λ) :
    fixedRankRoundH1 t (exponentialFixedRank φ (fixedRankRotationHeat hn (Real.toNNReal l) V)) ≤
      Real.sqrt (t⁻¹+2/l+2*Λ^2) * Real.exp (2*Λ^2*l) * fixedRankRoundL2 (exponentialFixedRank φ V) := by
  let W := fixedRankRotationHeat hn (Real.toNNReal l) V
  let G := ∫ x,‖Real.exp (φ x) • fixedRankJet W x‖^2 ∂round n
  let M := ∫ x,‖exponentialFixedRank φ W x‖^2 ∂round n
  let Q := ∫ x,‖exponentialFixedRank φ V x‖^2 ∂round n
  have hW := fixedRankRotationHeat_contDiff hn (Real.toNNReal l) hV
  have hG₀ : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  have hM₀ : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  have hQ₀ : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
  have hD : M+l*G ≤ Real.exp (4*Λ^2*l)*Q := by
    simpa only [M,G,Q,W,exponentialFixedRank] using fixedRankHeat_weighted_davies hn hV hφ hΛ hl.le hφG
  have hG : G ≤ Real.exp (4*Λ^2*l)*Q/l := (le_div_iff₀ hl).2 (by linarith only [hD,hM₀])
  have hM : M ≤ Real.exp (4*Λ^2*l)*Q := by nlinarith only [hD,hG₀,hl.le]
  have hNorm : (∫ x, ‖fixedRankJet (exponentialFixedRank φ W) x‖^2 ∂round n) ≤ 2*G+2*Λ^2*M := by
    have hI := (Smoothing.round_param n).integrable
      ((fixedRankJet_continuous (exponentialFixedRank_smooth hφ hW)).norm.pow 2)
    have hJ : Integrable (fun x => ‖Real.exp (φ x) • fixedRankJet W x‖^2) (round n) :=
      (Smoothing.round_param n).integrable
        (((Real.continuous_exp.comp hφ.continuous).smul (fixedRankJet_continuous hW)).norm.pow 2)
    have hK : Integrable (fun x => ‖exponentialFixedRank φ W x‖^2) (round n) :=
      (Smoothing.round_param n).integrable
        ((exponentialFixedRank_smooth hφ hW).continuous.norm.pow 2)
    refine (integral_mono_ae hI ((hJ.const_mul (2:ℝ)).add (hK.const_mul (2*Λ^2))) ?_).trans_eq ?_
    · filter_upwards [round_support n] with x hx
      exact exponentialFixedRank_jet_sq_le hn hφ hW hΛ hx (hφG x hx)
    · change (∫ x,2*‖Real.exp (φ x) • fixedRankJet W x‖^2+2*Λ^2*‖exponentialFixedRank φ W x‖^2 ∂round n) = _
      rw [integral_add (hJ.const_mul (2:ℝ)) (hK.const_mul (2*Λ^2)),integral_const_mul,integral_const_mul]
  apply (sq_le_sq₀ (fixedRankRoundH1_nonneg t _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)) (fixedRankRoundL2_nonneg _))).1
  unfold fixedRankRoundH1 fixedRankRoundL2
  change (Real.sqrt ((∫ x,‖fixedRankJet (exponentialFixedRank φ W) x‖^2 ∂round n)+t⁻¹*M))^2 ≤
    (Real.sqrt (t⁻¹+2/l+2*Λ^2)*Real.exp (2*Λ^2*l)*Real.sqrt Q)^2
  rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hQ₀,
    ← Real.exp_natCast_mul]
  rw [show (2:ℕ)*(2*Λ^2*l) = 4*Λ^2*l by push_cast; ring]
  have hB := mul_le_mul_of_nonneg_left hM (show 0 ≤ 2*Λ^2+t⁻¹ by positivity)
  linarith only [hNorm,hG,hB,show Real.exp (4*Λ^2*l)*Q/l*2 =
    (2/l)*Real.exp (4*Λ^2*l)*Q by ring]

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankContract -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000


set_option backward.isDefEq.respectTransparency false in
theorem fixedRankRotationHeat_jet_time_derivative (hn : 0 < n)
    {V : Amb n → FixedRank n rank} (hV : ContDiff ℝ ∞ V) {r : ℝ} (hr : 0 < r) (x : Amb n) :
    let W := fun l => fixedRankRotationHeat hn (Real.toNNReal l) V
    HasDerivAt (fun l => fixedRankJet (W l) x) (fixedRankJet (fixedRankCasimir (W r)) x) r := by
  let W l := fixedRankRotationHeat hn (Real.toNNReal l) V
  exact fixedRankJet_time_derivative (fun r=>fixedRankRotationHeat_contDiff hn _ hV)
    (fixedRankCasimir_contDiff (fixedRankRotationHeat_contDiff hn _ hV)) (fixedRankHeat_derivative hn hV x hr)
    (fixedRankHeat_fderiv_time_derivative hn hV hr x)

set_option backward.isDefEq.respectTransparency false in
theorem fixedRankRoundH1_heat_contract (hn : 0 < n) {V : Amb n → FixedRank n rank} (hV : ContDiff ℝ ∞ V)
    {t l : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ l) :
    fixedRankRoundH1 t (fixedRankRotationHeat hn (Real.toNNReal l) V) ≤ fixedRankRoundH1 t V := by
  let W l := fixedRankRotationHeat hn (Real.toNNReal l) V
  let G l := fixedRankCasimir (W l)
  let U l x := W l x
  let P l x := G l x
  let U₁ l := fixedRankJet (W l)
  let P₁ l := fixedRankJet (G l)
  let M l := ∫ x,‖U l x‖^2 ∂round n
  let K l := ∫ x,‖U₁ l x‖^2 ∂round n
  have hWc : Continuous (Function.uncurry W) := fixedRankRotationHeat_joint_continuous hn hV
  have hGc : Continuous (Function.uncurry G) := fixedRankCasimir_heat_joint_continuous hn hV
  have hUc : Continuous (Function.uncurry U) := hWc
  have hPc : Continuous (Function.uncurry P) := hGc
  have hU₁c : Continuous (Function.uncurry U₁) := fixedRankJet_joint_continuous (fun r=>fixedRankRotationHeat_contDiff hn _ hV) hWc
    (fixedRankRotationHeat_fderiv_joint_continuous hn hV)
  have hP₁c : Continuous (Function.uncurry P₁) := fixedRankJet_joint_continuous (fun r=>fixedRankCasimir_contDiff (fixedRankRotationHeat_contDiff hn _ hV)) hGc
    (fixedRankCasimirHeat_fderiv_joint_continuous hn hV)
  have hW (r : ℝ) : ContDiff ℝ ∞ (W r) := fixedRankRotationHeat_contDiff hn _ hV
  have hG (r : ℝ) : ContDiff ℝ ∞ (G r) := fixedRankCasimir_contDiff (hW r)
  have hMc : Continuous M := by
    apply (Smoothing.round_param n).continuous_integral (f := fun l x => ‖U l x‖^2)
    change Continuous (fun p : ℝ × Amb n => ‖U p.1 p.2‖^2)
    exact hUc.norm.pow 2
  have hM : AntitoneOn M (Ici 0) := by
    apply antitoneOn_heat_energy hMc
    intro r hr
    have h := round_normSq_derivative hUc hPc hr (fun l hl x _ =>
      fixedRankHeat_derivative hn hV x hl)
    refine ⟨_,?_,h⟩
    have he := round_fixedRankJet_green hn (hW r) (hW r)
    change (∫ x,⟪-(G r x),U r x⟫_ℝ ∂round n) = (∫ x,⟪U₁ r x,U₁ r x⟫_ℝ ∂round n) at he
    simp only [inner_neg_left,integral_neg,real_inner_self_eq_norm_sq] at he
    change -(∫ x,⟪P r x,U r x⟫_ℝ ∂round n) = K r at he
    have hEq : (∫ x,⟪U r x,P r x⟫_ℝ ∂round n) = -(K r) := by
      rw [← he,neg_neg]
      exact integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)
    rw [hEq]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr (integral_nonneg fun _ => sq_nonneg _))
  have hKc : Continuous K := by
    apply (Smoothing.round_param n).continuous_integral (f := fun l x => ‖U₁ l x‖^2)
    change Continuous (fun p : ℝ × Amb n => ‖U₁ p.1 p.2‖^2)
    exact hU₁c.norm.pow 2
  have hK : AntitoneOn K (Ici 0) := by
    apply antitoneOn_heat_energy hKc
    intro r hr
    have h := round_normSq_derivative hU₁c hP₁c hr (fun l hl x _ => fixedRankRotationHeat_jet_time_derivative hn hV hl x)
    refine ⟨_,?_,h⟩
    have he := round_fixedRankJet_green hn (hW r) (hG r)
    change (∫ x,⟪-(G r x),P r x⟫_ℝ ∂round n) = ∫ x,⟪U₁ r x,P₁ r x⟫_ℝ ∂round n at he
    simp only [inner_neg_left,integral_neg] at he
    change -(∫ x,⟪P r x,P r x⟫_ℝ ∂round n) = _ at he
    simp only [real_inner_self_eq_norm_sq] at he
    rw [← he]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr (integral_nonneg fun _ => sq_nonneg _))
  have h₀ : W 0 = V := by simp [W]
  have h := add_le_add (hK (show (0:ℝ) ∈ Ici 0 from le_rfl) (show l ∈ Ici 0 from hl) hl)
    (mul_le_mul_of_nonneg_left (hM (show (0:ℝ) ∈ Ici 0 from le_rfl) (show l ∈ Ici 0 from hl) hl) (inv_nonneg.mpr ht))
  unfold fixedRankRoundH1
  apply Real.sqrt_le_sqrt
  change K l+t⁻¹*M l ≤ (∫ x,‖fixedRankJet V x‖^2 ∂round n) +
    t⁻¹*(∫ x,‖V x‖^2 ∂round n)
  simpa only [K,M,U,U₁,h₀] using h

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankDualHeat -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

/-- A bound for the genuine volume dual norm on smooth tensor tests. -/
def FixedRankDualBound (t : ℝ) (F : Amb n → FixedRank n rank) (N : ℝ) : Prop :=
  ∀ V : Amb n → FixedRank n rank, ContDiff ℝ ∞ V →
    |roundFixedRankPair n F V| ≤ N*fixedRankRoundH1 t V

theorem exponentialFixedRank_neg_cancel (φ : Amb n → ℝ) (F : Amb n → FixedRank n rank) :
    exponentialFixedRank φ (exponentialFixedRank (fun x => -φ x) F) = F := by
  funext x
  change Real.exp (φ x) • (Real.exp (-φ x) • F x) = _
  rw [smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]

theorem exponentialFixedRank_cancel_neg (φ : Amb n → ℝ) (F : Amb n → FixedRank n rank) :
    exponentialFixedRank (fun x => -φ x) (exponentialFixedRank φ F) = F := by
  funext x
  change Real.exp (-φ x) • (Real.exp (φ x) • F x) = _
  rw [smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul]

theorem roundFixedRankPair_exp_move (φ : Amb n → ℝ) (F V : Amb n → FixedRank n rank) :
    roundFixedRankPair n (exponentialFixedRank φ F) V =
      roundFixedRankPair n F (exponentialFixedRank φ V) := by
  unfold roundFixedRankPair
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change ⟪exponentialFixedRank φ F x,V x⟫_ℝ =
      ⟪F x,exponentialFixedRank φ V x⟫_ℝ
    rw [exponentialFixedRank,exponentialFixedRank,real_inner_smul_left,real_inner_smul_right]

theorem fixedRankRoundL2_sq (F : Amb n → FixedRank n rank) :
    (fixedRankRoundL2 F)^2 = roundFixedRankPair n F F := by
  unfold fixedRankRoundL2 roundFixedRankPair
  have h : 0 ≤ ∫ x,‖F x‖^2 ∂round n := integral_nonneg (fun _ => sq_nonneg _)
  rw [Real.sq_sqrt h]
  simp only [real_inner_self_eq_norm_sq]

theorem roundFixedRankPair_abs_le (F G : Amb n → FixedRank n rank) (hF : Continuous F) (hG : Continuous G) :
    |roundFixedRankPair n F G| ≤ fixedRankRoundL2 F*fixedRankRoundL2 G := by
  exact integral_inner_abs_le_norm_factors
    ((Smoothing.round_param n).integrable (hF.norm.pow 2))
    ((Smoothing.round_param n).integrable (hG.norm.pow 2))

theorem fixedRankHeat_weighted_dual_to_mass (hn : 0 < n)
    {F : Amb n → FixedRank n rank} (hF : ContDiff ℝ ∞ F)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {Λ l t N : ℝ} (hΛ : 0 ≤ Λ) (hl : 0 < l) (ht : 0 < t) (hN : 0 ≤ N)
    (hφG : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS φ x‖ ≤ Λ)
    (hDual : FixedRankDualBound t (exponentialFixedRank (fun x => -φ x) F) N) :
    fixedRankRoundL2 (exponentialFixedRank (fun x => -φ x) (fixedRankRotationHeat hn (Real.toNNReal l) F)) ≤
      Real.sqrt (t⁻¹+2/l+2*Λ^2)*Real.exp (2*Λ^2*l)*N := by
  let Y := exponentialFixedRank (fun x => -φ x) (fixedRankRotationHeat hn (Real.toNNReal l) F)
  let X := exponentialFixedRank (fun x => -φ x) Y
  let W := exponentialFixedRank φ (fixedRankRotationHeat hn (Real.toNNReal l) X)
  let K := Real.sqrt (t⁻¹+2/l+2*Λ^2)*Real.exp (2*Λ^2*l)
  have hK : 0 ≤ K := by unfold K; positivity
  have hY : ContDiff ℝ ∞ Y := exponentialFixedRank_smooth hφ.neg (fixedRankRotationHeat_contDiff hn _ hF)
  have hX : ContDiff ℝ ∞ X := exponentialFixedRank_smooth hφ.neg hY
  have hW : ContDiff ℝ ∞ W := exponentialFixedRank_smooth hφ (fixedRankRotationHeat_contDiff hn _ hX)
  have hBound := fixedRankRoundH1_weighted_heat hn hX hφ hΛ hl ht hφG
  change fixedRankRoundH1 t W ≤ K * fixedRankRoundL2 (exponentialFixedRank φ X) at hBound
  rw [show exponentialFixedRank φ X = Y from exponentialFixedRank_neg_cancel φ Y] at hBound
  have hp : (fixedRankRoundL2 Y)^2 = roundFixedRankPair n (exponentialFixedRank (fun x => -φ x) F) W := by
    rw [fixedRankRoundL2_sq]
    calc
      roundFixedRankPair n Y Y =
          roundFixedRankPair n (fixedRankRotationHeat hn (Real.toNNReal l) F) X := roundFixedRankPair_exp_move _ _ _
      _ = roundFixedRankPair n F (fixedRankRotationHeat hn (Real.toNNReal l) X) := by
        exact (roundFixedRankPair_heat_selfAdjoint hn _ hF hX).symm
      _ = _ := by
        rw [roundFixedRankPair_exp_move,show exponentialFixedRank (fun x => -φ x) W =
          fixedRankRotationHeat hn (Real.toNNReal l) X from exponentialFixedRank_cancel_neg φ _]
  have h := (le_abs_self (roundFixedRankPair n (exponentialFixedRank (fun x => -φ x) F) W)).trans
    ((hDual W hW).trans (mul_le_mul_of_nonneg_left hBound hN))
  rw [← hp] at h
  change fixedRankRoundL2 Y ≤ K*N
  by_cases hY₀ : fixedRankRoundL2 Y = 0
  · rw [hY₀]
    exact mul_nonneg hK hN
  have hPos := lt_of_le_of_ne (fixedRankRoundL2_nonneg Y) (Ne.symm hY₀)
  apply le_of_mul_le_mul_right _ hPos
  calc
    _ = (fixedRankRoundL2 Y)^2 := (pow_two _).symm
    _ ≤ N*(K*fixedRankRoundL2 Y) := h
    _ = _ := by ring

end YauGap.Selection

end
end
