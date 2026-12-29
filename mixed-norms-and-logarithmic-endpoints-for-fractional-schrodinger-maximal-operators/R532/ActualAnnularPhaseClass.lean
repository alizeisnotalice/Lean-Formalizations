module
public import R532.ActualAnnularParabolicGraph

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter
open scoped ContDiff
noncomputable section

theorem phaseIcc_inside : Icc (-2:ℝ) 2⊆phaseDomain:=by intro x hx;exact ⟨by linarith[hx.1],by linarith[hx.2]⟩

/-- The actual second derivative cannot change sign on the working
interval, by IVT and the true nondegenerate curvature premise. -/
theorem phase_curvature_sign (C:ℕ→ℝ)(c:ℝ)(φ:ℝ→ℝ)(hc:0<c)
    (hφ:ActualCFJLZPhaseClass C c φ):
    (∀ξ∈Icc (-2:ℝ) 2,c≤deriv (deriv φ) ξ)∨
    (∀ξ∈Icc (-2:ℝ) 2,deriv (deriv φ) ξ≤ -c):=by
  have hOpen:IsOpen phaseDomain:=isOpen_Ioo
  have hD1:ContDiffOn ℝ ∞ (deriv φ) phaseDomain:=hφ.smooth.deriv_of_isOpen hOpen (by simp)
  have hD2:ContDiffOn ℝ ∞ (deriv (deriv φ)) phaseDomain:=hD1.deriv_of_isOpen hOpen (by simp)
  have hCont:=hD2.continuousOn.mono phaseIcc_inside
  have hAbs:∀ξ∈Icc (-2:ℝ) 2,c≤|deriv (deriv φ) ξ|:=by
    intro ξ hξ
    have H:=hφ.nondegenerate ξ (phaseIcc_inside hξ)
    simpa [iteratedDeriv_succ,iteratedDeriv_one] using H
  have H0:=hAbs 0 (by norm_num)
  have hNZ:∀ξ∈Icc (-2:ℝ) 2,deriv (deriv φ) ξ≠0:=fun ξ hξ h=>by have H:=hAbs ξ hξ;rw[h,abs_zero] at H;linarith
  have hNo(x y:ℝ)(hx:x∈Icc (-2:ℝ) 2)(hy:y∈Icc (-2:ℝ) 2)
      (hX:deriv (deriv φ) x<0)(hY:0<deriv (deriv φ) y):False:=by
    by_cases hxy:x≤y
    · have H:=intermediate_value_Icc hxy (hCont.mono (Icc_subset_Icc hx.1 hy.2))
      obtain ⟨z,hz,h⟩:=H (show (0:ℝ)∈Icc (deriv (deriv φ) x) (deriv (deriv φ) y) from ⟨hX.le,hY.le⟩)
      exact hNZ z (⟨hx.1.trans hz.1,hz.2.trans hy.2⟩) h
    · have hyx:y≤x:=le_of_not_ge hxy
      have H:=intermediate_value_Icc' hyx (hCont.mono (Icc_subset_Icc hy.1 hx.2))
      obtain ⟨z,hz,h⟩:=H (show (0:ℝ)∈Icc (deriv (deriv φ) x) (deriv (deriv φ) y) from ⟨hX.le,hY.le⟩)
      exact hNZ z (⟨hy.1.trans hz.1,hz.2.trans hx.2⟩) h
  by_cases h0:0≤deriv (deriv φ) 0
  · left
    intro ξ hξ
    have h1:0≤deriv (deriv φ) ξ:=le_of_not_gt (fun h=>hNo ξ 0 hξ (by norm_num)
      h (lt_of_le_of_ne h0 (Ne.symm (hNZ 0 (by norm_num)))))
    simpa only [abs_of_nonneg h1] using hAbs ξ hξ
  · right
    intro ξ hξ
    have h1:deriv (deriv φ) ξ≤0:=le_of_not_gt (fun h=>hNo 0 ξ (by norm_num) hξ (lt_of_not_ge h0) h)
    have H:=hAbs ξ hξ
    rw[abs_of_nonpos h1] at H
    linarith

/-- Uniform annular kernel phase from the actual physical phase class. -/
def annularPhaseOfClass (C:ℕ→ℝ)(c:ℝ)(φ:ℝ→ℝ)(hc:0<c)(hφ:ActualCFJLZPhaseClass C c φ):AnnularPhase (-2) 2 where
  phi:=φ
  dphi:=deriv φ
  ddphi:=deriv (deriv φ)
  M:=max 1 (C 1)
  c:=c
  hM:=le_max_left _ _
  hc:=hc
  hphi:=hφ.smooth.continuousOn.mono phaseIcc_inside
  hdphi:=(hφ.smooth.deriv_of_isOpen isOpen_Ioo (show (∞:WithTop ℕ∞)+1≤∞ by simp)).continuousOn.mono phaseIcc_inside
  hddphi:=((hφ.smooth.deriv_of_isOpen isOpen_Ioo (show (∞:WithTop ℕ∞)+1≤∞ by simp)).deriv_of_isOpen isOpen_Ioo (show (∞:WithTop ℕ∞)+1≤∞ by simp)).continuousOn.mono phaseIcc_inside
  hD:=fun x hx=>((hφ.smooth.differentiableOn (by simp)) x (phaseIcc_inside hx)).differentiableAt (isOpen_Ioo.mem_nhds (phaseIcc_inside hx)) |>.hasDerivAt
  hDD:=fun x hx=>(((hφ.smooth.deriv_of_isOpen isOpen_Ioo (show (∞:WithTop ℕ∞)+1≤∞ by simp)).differentiableOn (by simp)) x (phaseIcc_inside hx)).differentiableAt (isOpen_Ioo.mem_nhds (phaseIcc_inside hx)) |>.hasDerivAt
  hFirst:=fun x hx=>(by simpa [iteratedDeriv_one] using hφ.bounds 1 x (phaseIcc_inside hx) : |deriv φ x|≤C 1).trans (le_max_right _ _)
  hCurv:=phase_curvature_sign C c φ hc hφ
end
end R532.CFJLZSelection
