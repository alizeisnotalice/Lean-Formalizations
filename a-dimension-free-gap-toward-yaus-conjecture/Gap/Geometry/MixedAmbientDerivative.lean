module

public import Gap.Geometry.RoundRoughSemigroup
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Commuting two partial derivatives of smooth ambient tensor families -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

section Product

variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_prod_left_apply {W : E × G → F} (hW : ContDiff ℝ ∞ W)
    (x u : E) (y : G) :
    fderiv ℝ (fun a => W (a,y)) x u = fderiv ℝ W (x,y) (u,0) := by
  have h := ((hW.differentiable (by simp) (x,y)).hasFDerivAt).comp x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
  change HasFDerivAt (fun a => W (a,y)) _ x at h
  rw [h.fderiv]
  rfl

theorem fderiv_prod_right_apply {W : E × G → F} (hW : ContDiff ℝ ∞ W)
    (x : E) (y v : G) :
    fderiv ℝ (fun b => W (x,b)) y v = fderiv ℝ W (x,y) (0,v) := by
  have h := ((hW.differentiable (by simp) (x,y)).hasFDerivAt).comp y
    ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  change HasFDerivAt (fun b => W (x,b)) _ y at h
  rw [h.fderiv]
  rfl

theorem fderiv_fderiv_prod_comm {W : E × G → F} (hW : ContDiff ℝ ∞ W)
    (x u : E) (y v : G) :
    fderiv ℝ (fun b => fderiv ℝ (fun a => W (a,b)) x u) y v =
      fderiv ℝ (fun a => fderiv ℝ (fun b => W (a,b)) y v) x u := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ W) := hW.fderiv_right (by simp)
  let evL := ContinuousLinearMap.apply ℝ F ((u,0) : E × G)
  let evR := ContinuousLinearMap.apply ℝ F ((0,v) : E × G)
  have hL : ContDiff ℝ ∞ (fun p : E × G => (fderiv ℝ W p) (u,0)) := evL.contDiff.comp hD
  have hR : ContDiff ℝ ∞ (fun p : E × G => (fderiv ℝ W p) (0,v)) := evR.contDiff.comp hD
  have hL' := evL.hasFDerivAt.comp (x,y) ((hD.differentiable (by simp) (x,y)).hasFDerivAt)
  have hR' := evR.hasFDerivAt.comp (x,y) ((hD.differentiable (by simp) (x,y)).hasFDerivAt)
  change HasFDerivAt (fun p : E × G => (fderiv ℝ W p) (u,0)) _ (x,y) at hL'
  change HasFDerivAt (fun p : E × G => (fderiv ℝ W p) (0,v)) _ (x,y) at hR'
  simp_rw [fderiv_prod_left_apply hW, fderiv_prod_right_apply hW]
  rw [fderiv_prod_right_apply hL, fderiv_prod_left_apply hR, hL'.fderiv, hR'.fderiv]
  exact hW.contDiffAt.isSymmSndFDerivAt (by simp) (0,v) (u,0)

theorem contDiff_fderiv_prod_left {W : E × G → F} (hW : ContDiff ℝ ∞ W) (x : E) :
    ContDiff ℝ ∞ (fun b => fderiv ℝ (fun a => W (a,b)) x) := by
  have h : ContDiffOn ℝ (∞+1) (Function.uncurry (fun a b => W (a,b)))
      ((univ : Set E) ×ˢ (univ : Set G)) := hW.contDiffOn
  have hh : ContDiff ℝ ∞ (fun p : E × G => fderiv ℝ (fun a => W (a,p.2)) p.1) := by
    apply contDiffOn_univ.mp
    simpa only [univ_prod_univ, Function.uncurry] using h.fderiv_left (n := ∞) isOpen_univ
  exact hh.comp (contDiff_const.prodMk contDiff_id)

theorem fderiv_fderiv_prod_comm_clm {W : E × G → F} (hW : ContDiff ℝ ∞ W)
    (x : E) (y v : G) :
    fderiv ℝ (fun b => fderiv ℝ (fun a => W (a,b)) x) y v =
      fderiv ℝ (fun a => fderiv ℝ (fun b => W (a,b)) y v) x := by
  let Z : G → E →L[ℝ] F := fun b => fderiv ℝ (fun a => W (a,b)) x
  have hZ : ContDiff ℝ ∞ Z := contDiff_fderiv_prod_left hW x
  ext1 u
  let ev := ContinuousLinearMap.apply ℝ F u
  have hr := ev.hasFDerivAt.comp y ((hZ.differentiable (by simp) y).hasFDerivAt)
  change HasFDerivAt (fun b => fderiv ℝ (fun a => W (a,b)) x u) _ y at hr
  rw [← fderiv_fderiv_prod_comm hW x u y v, hr.fderiv]
  rfl

end Product

end YauGap.Geometry
