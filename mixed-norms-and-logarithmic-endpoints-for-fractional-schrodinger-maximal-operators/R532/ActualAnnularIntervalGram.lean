module
public import R532.ActualAnnularIntervalTests

@[expose] public section
namespace R532
open Set MeasureTheory Function
open scoped ENNReal NNReal Interval ComplexConjugate
noncomputable section

namespace AnnularPhase
variable {a b:ℝ} {E:Set ℝ}

/-- Actual mixed Gram interval intersection. This is the uniform
off-square estimate needed for the Hilbert greedy localization. -/
theorem intervalTest_gram_decay (P:AnnularPhase a b)(G:AnnularGraph E)(χ dA:ℝ→ℂ)
    (hab:a≤b)(hLen:b-a≤4)
    (hA:ContinuousOn (cutoffSquare χ) (Icc a b))(hdA:ContinuousOn dA (Icc a b))
    (hDA:∀x∈Icc a b,HasDerivAt (cutoffSquare χ) (dA x) x)
    (B:ℝ)(hB:0≤B)(hSup:∀x∈Icc a b,‖cutoffSquare χ x‖≤B ∧ ‖dA x‖≤B)
    (lo hi lo' hi':ℝ→ℝ)(u v:ℝ)
    (hl:a≤lo u)(hh:hi u≤b)(hl':a≤lo' v)(hh':hi' v≤b)
    (hDist:1≤G.distance u v):
    ‖∫ξ in Ioc a b,P.intervalTest G χ lo hi u ξ*conj (P.intervalTest G χ lo' hi' v ξ)‖≤
      ((16+10*Real.sqrt ((2*P.M+1)/P.c))*5*B)/Real.sqrt (G.distance u v):=by
  let s:=max (lo u) (lo' v)
  let t:=min (hi u) (hi' v)
  let F:=fun x=>cutoffSquare χ x*actualPhaseExp (P.phase (G.X u-G.X v) (G.T u-G.T v)) x
  have hS:Ioc s t⊆Ioc a b:=fun x hx=>⟨(hl.trans (le_max_left _ _)).trans_lt hx.1,hx.2.trans ((min_le_left _ _).trans hh)⟩
  have hE:(∫ξ in Ioc a b,P.intervalTest G χ lo hi u ξ*conj (P.intervalTest G χ lo' hi' v ξ))=
      ∫ξ in Ioc s t,F ξ:=by
    simp_rw[P.intervalTest_product G χ lo hi lo' hi' u v]
    rw[integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hS]
  rw[hE]
  by_cases hst:s≤t
  · have hsb:Icc s t⊆Icc a b:=fun x hx=>⟨(hl.trans (le_max_left _ _)).trans hx.1,hx.2.trans ((min_le_left _ _).trans hh)⟩
    let Q:=P.restrict s t hsb
    have hVar:variation (cutoffSquare χ) dA s t≤5*B:=by
      unfold variation
      have hI:∫x in s..t,‖dA x‖≤(t-s)*B:=by
        have H:=intervalIntegral.integral_mono_on (μ:=volume) hst ((hdA.mono hsb).norm.intervalIntegrable_of_Icc hst)
          (intervalIntegrable_const (c:=B)) (fun x hx=>(hSup x (hsb hx)).2)
        rw[intervalIntegral.integral_const,smul_eq_mul] at H
        exact H
      have hT:= (hSup t (hsb ⟨hst,le_rfl⟩)).1
      have hST:t-s≤b-a:=by
        have H:=hsb ⟨hst,le_rfl⟩
        have H':=hsb ⟨le_rfl,hst⟩
        linarith [H.2,H'.1]
      nlinarith only [hI,hT,mul_le_mul_of_nonneg_right (hST.trans hLen) hB]
    rw[←intervalIntegral.integral_of_le hst]
    have H:=Q.integral_decay hst (cutoffSquare χ) dA (hA.mono hsb) (hdA.mono hsb)
      (fun x hx=>hDA x (hsb hx)) (G.X u-G.X v) (G.T u-G.T v) hDist
    change ‖∫ξ in s..t,F ξ‖≤(16+10*Real.sqrt ((2*P.M+1)/P.c))*variation (cutoffSquare χ) dA s t/
      Real.sqrt (G.distance u v) at H
    exact H.trans (div_le_div_of_nonneg_right (by
      calc
        _≤(16+10*Real.sqrt ((2*P.M+1)/P.c))*(5*B):=mul_le_mul_of_nonneg_left hVar (by positivity)
        _=_:=by ring) (Real.sqrt_nonneg _))
  · rw[Ioc_eq_empty (fun h=>hst h.le),setIntegral_empty,norm_zero]
    positivity

end AnnularPhase
end
end R532
