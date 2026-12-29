module
public import R532.ShortInteriorLogSlope

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorPartial {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](F:ℝ×ℝ→E)(z:ℝ×ℝ):E:=
  fderiv ℝ F z (0,1)

theorem shortInteriorPartial_eq {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {F:ℝ×ℝ→E}(hF:Differentiable ℝ F)(a v:ℝ):
    deriv (fun t=>F (a,t)) v=shortInteriorPartial F (a,v):=by
  have H:HasDerivAt (fun t:ℝ=>(a,t)) (0,1) v:=(hasDerivAt_const v a).prodMk (hasDerivAt_id v)
  exact ((hF (a,v)).hasFDerivAt.comp_hasDerivAt v H).deriv

theorem shortInteriorPartial_smooth {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {F:ℝ×ℝ→E}(hF:ContDiff ℝ ∞ F):
    ContDiff ℝ ∞ (shortInteriorPartial F):=by
  unfold shortInteriorPartial
  exact (hF.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem shortInteriorParametric_bounds {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (F:ℝ×ℝ→E)(hF:ContDiff ℝ ∞ F)(a₀ a₁ v₀ v₁:ℝ):
    ∃C>0,∀a∈Icc a₀ a₁,∀v∈Icc v₀ v₁,‖F (a,v)‖≤C∧
      ‖deriv (fun t=>F (a,t)) v‖≤C∧‖deriv (deriv (fun t=>F (a,t))) v‖≤C:=by
  let K:=Icc a₀ a₁ ×ˢ Icc v₀ v₁
  have hK:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  let D:=shortInteriorPartial F
  let DD:=shortInteriorPartial D
  have hD:ContDiff ℝ ∞ D:=shortInteriorPartial_smooth hF
  have hDD:ContDiff ℝ ∞ DD:=shortInteriorPartial_smooth hD
  obtain ⟨C,hC⟩:=hK.bddAbove_image (f:=fun z=>‖F z‖+‖D z‖+‖DD z‖)
    ((hF.continuous.norm.add hD.continuous.norm).add hDD.continuous.norm).continuousOn
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro a ha v hv
  have H: ‖F (a,v)‖+‖D (a,v)‖+‖DD (a,v)‖≤max 1 C:=(hC (mem_image_of_mem _ (show (a,v)∈K from ⟨ha,hv⟩))).trans (le_max_right _ _)
  have h1:(deriv (fun t=>F (a,t)))=fun t=>D (a,t):=funext (shortInteriorPartial_eq (hF.differentiable (by simp)) a)
  rw [h1,shortInteriorPartial_eq (hD.differentiable (by simp))]
  change ‖F (a,v)‖≤max 1 C∧‖D (a,v)‖≤max 1 C∧‖DD (a,v)‖≤max 1 C
  exact ⟨by linarith [norm_nonneg (D (a,v)),norm_nonneg (DD (a,v))],
    by linarith [norm_nonneg (F (a,v)),norm_nonneg (DD (a,v))],
    by linarith [norm_nonneg (F (a,v)),norm_nonneg (D (a,v))]⟩

end
end R532
