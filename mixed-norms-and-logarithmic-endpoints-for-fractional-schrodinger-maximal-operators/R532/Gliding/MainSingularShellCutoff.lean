module
public import R532.Gliding.MainSingularApproxIdentity

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def mainSingularShellCutoff (ε R y:ℝ):ℝ:=glideCutoff (y/R)*(1-glideCutoff (y/ε))

theorem mainSingularShellCutoff_bounds (ε R y:ℝ):
    0≤mainSingularShellCutoff ε R y ∧ mainSingularShellCutoff ε R y≤1:=by
  unfold mainSingularShellCutoff
  have H:=glideCutoff_bounds (y/R)
  have J:=glideCutoff_bounds (y/ε)
  exact ⟨mul_nonneg H.1 (sub_nonneg.mpr J.2),by calc
    _≤1*(1-glideCutoff (y/ε)):=mul_le_mul_of_nonneg_right H.2 (sub_nonneg.mpr J.2)
    _≤1:=by rw [one_mul];linarith [J.1]⟩

theorem mainSingularShellCutoff_inner_zero {ε R y:ℝ}(hε:0<ε)(hy:|y|≤ε):
    mainSingularShellCutoff ε R y=0:=by
  unfold mainSingularShellCutoff
  rw [glideCutoff_one (x:=y/ε) (by rw [abs_div,abs_of_pos hε];exact (div_le_one hε).mpr hy),sub_self,mul_zero]

theorem mainSingularShellCutoff_outer_zero {ε R y:ℝ}(hR:0<R)(hy:2*R≤|y|):
    mainSingularShellCutoff ε R y=0:=by
  unfold mainSingularShellCutoff
  rw [glideCutoff_zero (by rw [abs_div,abs_of_pos hR];exact (le_div_iff₀ hR).mpr hy),zero_mul]

theorem mainSingularShellCutoff_one {ε R y:ℝ}(hε:0<ε)(hR:0<R)(hy:2*ε≤|y|)(hy':|y|≤R):
    mainSingularShellCutoff ε R y=1:=by
  unfold mainSingularShellCutoff
  rw [glideCutoff_one (by rw [abs_div,abs_of_pos hR];exact (div_le_one hR).mpr hy'),
      glideCutoff_zero (by rw [abs_div,abs_of_pos hε];exact (le_div_iff₀ hε).mpr hy),sub_zero,mul_one]

theorem mainSingularShellCutoff_smooth (ε R:ℝ):ContDiff ℝ (∞:ℕ∞ω) (mainSingularShellCutoff ε R):=by
  unfold mainSingularShellCutoff
  exact (glideCutoff_smooth.comp (contDiff_id.div_const _)).mul (contDiff_const.sub (glideCutoff_smooth.comp (contDiff_id.div_const _)))

theorem mainSingularShellProduct_smooth (ε R:ℝ)(g:GlideSchwartz):
    ContDiff ℝ (∞:ℕ∞ω) (fun y=>(mainSingularShellCutoff ε R y:ℂ)*g y):=
  (Complex.ofRealCLM.contDiff.comp (mainSingularShellCutoff_smooth ε R)).mul g.smooth'

theorem mainSingularShellProduct_compact {ε R:ℝ}(hR:0<R)(g:GlideSchwartz):
    HasCompactSupport (fun y=>(mainSingularShellCutoff ε R y:ℂ)*g y):=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:= -2*R) (b:=2*R))
  intro y hy
  by_contra h
  have H:2*R≤|y|:=by
    by_cases h':y< -2*R
    · rw [abs_of_neg (by linarith)];linarith
    · have H':y>2*R:=lt_of_not_ge (fun H=>h ⟨le_of_not_gt h',H⟩)
      exact H'.le.trans (le_abs_self _)
  exact hy (by simp [mainSingularShellCutoff_outer_zero hR H])

def mainSingularShellProduct (ε R:ℝ)(hR:0<R)(g:GlideSchwartz):GlideSchwartz:=
  (mainSingularShellProduct_compact (ε:=ε) hR g).toSchwartzMap (mainSingularShellProduct_smooth ε R g)

theorem mainSingularShellProduct_apply (ε R:ℝ)(hR:0<R)(g:GlideSchwartz)(y:ℝ):
    mainSingularShellProduct ε R hR g y=(mainSingularShellCutoff ε R y:ℂ)*g y:=rfl

theorem mainSingularShellProduct_norm (ε R:ℝ)(hR:0<R)(g:GlideSchwartz)(p:ℝ≥0∞):
    eLpNorm (mainSingularShellProduct ε R hR g) p volume≤eLpNorm g p volume:=by
  apply eLpNorm_mono (mainSingularShellProduct ε R hR g).continuous.aestronglyMeasurable
  intro y
  rw [mainSingularShellProduct_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mainSingularShellCutoff_bounds ε R y).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (mainSingularShellCutoff_bounds ε R y).2

end
end R532
