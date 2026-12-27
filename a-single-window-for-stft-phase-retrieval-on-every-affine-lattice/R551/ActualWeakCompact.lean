module
public import R551.ActualL2SampleContinuity
public import Mathlib.Analysis.InnerProductSpace.Adjoint
@[expose] public section
noncomputable section
namespace R551
open Set Filter Topology Metric
open scoped InnerProductSpace NNReal

def weakBoundSet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (r : ℝ≥0) :
    Set (E→ℂ) := ((↑) : (E→L[ℂ]ℂ)→E→ℂ) '' closedBall 0 r

abbrev WeakBound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (r : ℝ≥0) :=
  ↥(weakBoundSet E r)

instance weakBound_compact (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (r : ℝ≥0) :
    CompactSpace (WeakBound E r) :=
  isCompact_iff_compactSpace.mp (ContinuousLinearMap.isCompact_image_coe_closedBall
    (0 : E→L[ℂ]ℂ) r)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {r : ℝ≥0}

def weakBoundPoint (x : E) (hx : ‖x‖≤(r:ℝ)) : WeakBound E r :=
  ⟨InnerProductSpace.toDual ℂ E x,⟨InnerProductSpace.toDual ℂ E x,by simpa [mem_closedBall,dist_zero_right] using hx,rfl⟩⟩

theorem weakBoundPoint_surjective (p : WeakBound E r) :
    ∃ (x : E) (hx : ‖x‖≤(r:ℝ)), weakBoundPoint x hx=p := by
  obtain ⟨ℓ,hℓ,heq⟩ := p.property
  let x := (InnerProductSpace.toDual ℂ E).symm ℓ
  have hx : ‖x‖≤(r:ℝ) := by simpa [x] using (show ‖ℓ‖≤(r:ℝ) by
    simpa [mem_closedBall,dist_zero_right] using hℓ)
  exact ⟨x,hx,Subtype.ext (by simpa [weakBoundPoint,x] using heq)⟩

def weakBoundEval (u : E) (p : WeakBound E r) : ℂ := star (p.val u)

theorem weakBoundEval_point (u x : E) (hx : ‖x‖≤(r:ℝ)) :
    weakBoundEval u (weakBoundPoint x hx)=⟪u,x⟫_ℂ := by
  simp only [weakBoundEval,weakBoundPoint]
  exact inner_conj_symm _ _

theorem weakBoundEval_continuous (u : E) : Continuous (weakBoundEval u : WeakBound E r→ℂ) :=
  Complex.continuous_conj.comp ((continuous_apply u).comp continuous_subtype_val)

theorem weakBoundEval_lipschitz (p : WeakBound E r) :
    LipschitzWith r (fun u : E=>weakBoundEval u p) := by
  obtain ⟨x,hx,rfl⟩ := weakBoundPoint_surjective p
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm,dist_eq_norm,weakBoundEval_point,weakBoundEval_point,←inner_sub_left]
  rw [mul_comm (r:ℝ)]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

theorem weakBoundEval_joint : Continuous (fun p : E×WeakBound E r=>weakBoundEval p.1 p.2) :=
  continuous_prod_of_continuous_lipschitzWith _ r weakBoundEval_continuous weakBoundEval_lipschitz

theorem norm_le_iff_all_inner (x : F) (c : ℝ) (hc : 0≤c) :
    ‖x‖≤c ↔ ∀ u : F, ‖⟪u,x⟫_ℂ‖≤‖u‖*c := by
  constructor
  · intro hx u
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  · intro h
    have h' := h x
    rw [inner_self_eq_norm_sq_to_K,norm_pow] at h'
    change ‖(‖x‖:ℂ)‖ ^ 2 ≤ ‖x‖*c at h'
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at h'
    nlinarith

def weakOperatorConstraint (T : E→L[ℂ]F) (c : ℝ) : Set (WeakBound E r) :=
  ⋂ u : F, {p | ‖weakBoundEval (T.adjoint u) p‖≤‖u‖*c}

theorem weakOperatorConstraint_closed (T : E→L[ℂ]F) (c : ℝ) :
    IsClosed (weakOperatorConstraint (r:=r) T c) :=
  isClosed_iInter (fun _=>isClosed_le (weakBoundEval_continuous _).norm continuous_const)

theorem weakOperatorConstraint_point (T : E→L[ℂ]F) (c : ℝ) (hc : 0≤c)
    (x : E) (hx : ‖x‖≤(r:ℝ)) :
    weakBoundPoint x hx∈weakOperatorConstraint T c ↔ ‖T x‖≤c := by
  rw [norm_le_iff_all_inner (T x) c hc]
  simp [weakOperatorConstraint,weakBoundEval_point,T.adjoint_inner_left]

end R551
