module
public import R604.ActualHLSliceProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
namespace R604
open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace
noncomputable section

/-- Unit vector of the first coordinate, in the actual ambient
Euclidean norm. -/
def firstAxis (n:ℕ):Ambient (n+1) :=
  WithLp.toLp 2 (fun i:Fin (n+1)=>if i=0 then 1 else 0)

theorem firstAxis_norm (n:ℕ):‖firstAxis n‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [firstAxis]

/-- Real product chart for the first coordinate, preserving exactly
the Euclidean Lebesgue measure. -/
def axisSliceEquiv (n:ℕ) : (ℝ × (Fin n→ℝ)) ≃ᵐ Ambient (n+1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) 0).symm.trans
    (MeasurableEquiv.toLp 2 (Fin (n+1)→ℝ))

theorem axisSliceEquiv_measurePreserving (n:ℕ):MeasurePreserving (axisSliceEquiv n) :=
  (PiLp.volume_preserving_toLp (Fin (n+1))).comp
    (volume_preserving_piFinSuccAbove (fun _:Fin (n+1)=>ℝ) 0).symm

theorem axisSliceEquiv_zero (n:ℕ) (a:ℝ) (z:Fin n→ℝ) :
    axisSliceEquiv n (a,z) 0=a := by
  simp [axisSliceEquiv]

theorem axisSliceEquiv_succ (n:ℕ) (a:ℝ) (z:Fin n→ℝ) (i:Fin n) :
    axisSliceEquiv n (a,z) i.succ=z i := by
  have h:(0:Fin (n+1)).succAbove i=i.succ:=congrFun Fin.succAbove_zero i
  rw [←h]
  simp [axisSliceEquiv]

theorem axisSliceEquiv_shift (n:ℕ) (a t:ℝ) (z:Fin n→ℝ) :
    axisSliceEquiv n (a-t,z)=axisSliceEquiv n (a,z)-t • firstAxis n := by
  ext i
  induction i using Fin.cases with
  | zero=>simp [axisSliceEquiv_zero,firstAxis,PiLp.smul_apply]
  | succ i=>simp [axisSliceEquiv_succ,firstAxis,PiLp.smul_apply]

/-- An actual orthogonal reflection sends the first unit axis to
any given unit direction. No coordinate chart assumption. -/
def directionReflection (n:ℕ) (u:Ambient (n+1)):Ambient (n+1)≃ₗᵢ[ℝ] Ambient (n+1) :=
  (ℝ ∙ (firstAxis n-u))ᗮ.reflection

theorem directionReflection_axis (n:ℕ) {u:Ambient (n+1)} (hu:‖u‖=1) :
    directionReflection n u (firstAxis n)=u :=
  Submodule.reflection_sub (by rw [firstAxis_norm,hu])

def directionSliceEquiv (n:ℕ) (u:Ambient (n+1)):
    (ℝ × (Fin n→ℝ)) ≃ᵐ Ambient (n+1) :=
  (axisSliceEquiv n).trans (directionReflection n u).toHomeomorph.toMeasurableEquiv

theorem directionSliceEquiv_measurePreserving (n:ℕ) (u:Ambient (n+1)) :
    MeasurePreserving (directionSliceEquiv n u) :=
  (directionReflection n u).measurePreserving.comp (axisSliceEquiv_measurePreserving n)

theorem directionSliceEquiv_shift (n:ℕ) {u:Ambient (n+1)} (hu:‖u‖=1)
    (a t:ℝ) (z:Fin n→ℝ) :
    directionSliceEquiv n u (a-t,z)=directionSliceEquiv n u (a,z)-t • u := by
  change directionReflection n u (axisSliceEquiv n (a-t,z))=
    directionReflection n u (axisSliceEquiv n (a,z))-t • u
  rw [axisSliceEquiv_shift,map_sub,map_smul,directionReflection_axis n hu]

end
end R604
