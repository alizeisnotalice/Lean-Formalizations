module
public import R532.ActualAnnularCrossGram

@[expose] public section
namespace R532
open Set MeasureTheory Function
open scoped ENNReal NNReal Interval ComplexConjugate
noncomputable section

namespace AnnularPhase
variable {a b:ℝ} {E:Set ℝ}

def restrict (P:AnnularPhase a b)(s t:ℝ)(hsub:Icc s t⊆Icc a b):AnnularPhase s t where
  phi:=P.phi
  dphi:=P.dphi
  ddphi:=P.ddphi
  M:=P.M
  c:=P.c
  hM:=P.hM
  hc:=P.hc
  hphi:=P.hphi.mono hsub
  hdphi:=P.hdphi.mono hsub
  hddphi:=P.hddphi.mono hsub
  hD:=fun x hx=>P.hD x (hsub hx)
  hDD:=fun x hx=>P.hDD x (hsub hx)
  hFirst:=fun x hx=>P.hFirst x (hsub hx)
  hCurv:=P.hCurv.imp (fun h x hx=>h x (hsub hx)) (fun h x hx=>h x (hsub hx))

/-- The actual selected interval at each graph point can change
measurably; full cutoff is the choice (a,b). -/
def intervalTest (P:AnnularPhase a b)(G:AnnularGraph E)(χ:ℝ→ℂ)(lo hi:ℝ→ℝ)(w ξ:ℝ):ℂ:=
  (Ioc (lo w) (hi w)).indicator (P.frequencyKernel G χ w) ξ

theorem intervalTest_measurable (P:AnnularPhase a b)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (lo hi:ℝ→ℝ)(hχ:Measurable χ)(hφ:Measurable P.phi)(hlo:Measurable lo)(hhi:Measurable hi):
    Measurable (uncurry (P.intervalTest G χ lo hi)):=by
  let S:Set (ℝ×ℝ):={p|lo p.1<p.2 ∧ p.2≤hi p.1}
  have hS:MeasurableSet S:=(measurableSet_lt (hlo.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (hhi.comp measurable_fst))
  have he:uncurry (P.intervalTest G χ lo hi)=S.indicator (uncurry (P.frequencyKernel G χ)):=by
    funext p
    simp [uncurry,intervalTest,S,indicator]
  rw[he]
  exact (P.frequencyKernel_measurable G χ hχ hφ).indicator hS

theorem intervalTest_bound (P:AnnularPhase a b)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (lo hi:ℝ→ℝ)(B:ℝ)(hB:0≤B)(hχ:∀ξ,‖χ ξ‖≤B)(u ξ:ℝ):
    ‖P.intervalTest G χ lo hi u ξ‖≤B:=by
  by_cases h:ξ∈Ioc (lo u) (hi u)
  · rw[intervalTest,indicator_of_mem h,frequencyKernel_norm];exact hχ ξ
  · rw[intervalTest,indicator_of_notMem h,norm_zero];exact hB

theorem intervalTest_product (P:AnnularPhase a b)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (lo hi lo' hi':ℝ→ℝ)(u v ξ:ℝ):
    P.intervalTest G χ lo hi u ξ*conj (P.intervalTest G χ lo' hi' v ξ)=
      (Ioc (max (lo u) (lo' v)) (min (hi u) (hi' v))).indicator
        (fun x=>cutoffSquare χ x*actualPhaseExp (P.phase (G.X u-G.X v) (G.T u-G.T v)) x) ξ:=by
  have hI:ξ∈Ioc (max (lo u) (lo' v)) (min (hi u) (hi' v))↔
      ξ∈Ioc (lo u) (hi u)∧ξ∈Ioc (lo' v) (hi' v):=by
    simp only [mem_Ioc,max_lt_iff,le_min_iff]
    tauto
  by_cases h₁:ξ∈Ioc (lo u) (hi u) <;> by_cases h₂:ξ∈Ioc (lo' v) (hi' v)
  · rw[intervalTest,intervalTest,indicator_of_mem h₁,indicator_of_mem h₂,indicator_of_mem (hI.mpr ⟨h₁,h₂⟩)]
    unfold frequencyKernel cutoffSquare actualPhaseExp phase
    rw[map_mul,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
    rw[show ((↑((G.X u-G.X v)*ξ+(G.T u-G.T v)*P.phi ξ):ℂ)*Complex.I)=
      (↑(G.X u*ξ+G.T u*P.phi ξ):ℂ)*Complex.I+
        (↑(G.X v*ξ+G.T v*P.phi ξ):ℂ)*(-Complex.I) by push_cast;ring,
      Complex.exp_add]
    ring
  · rw[intervalTest,intervalTest,indicator_of_mem h₁,indicator_of_notMem h₂,map_zero,mul_zero,
      indicator_of_notMem (fun h=>h₂ (hI.mp h).2)]
  · rw[intervalTest,indicator_of_notMem h₁,zero_mul,
      indicator_of_notMem (fun h=>h₁ (hI.mp h).1)]
  · rw[intervalTest,indicator_of_notMem h₁,zero_mul,
      indicator_of_notMem (fun h=>h₁ (hI.mp h).1)]

end AnnularPhase
end
end R532
