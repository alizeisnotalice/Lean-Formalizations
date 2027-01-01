module

public import Gap.Moving.RoundLoad
public import Gap.Geometry.ProjectionFacts
public import Mathlib.Analysis.Convex.Deriv

@[expose] public noncomputable section

open Filter Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Hodge YauGap.Moving YauGap.Limit

/-- A twice continuously differentiable function has nonpositive second
directional derivative at an actual local maximum. Proof uses strict
convexity on a real line segment if the second derivative were positive. -/
theorem ambient_second_nonpos_of_local_max {n:ℕ}{f:E n→ℝ}{x:E n}
    (hf:ContDiffAt ℝ 2 f x)(hmax:IsLocalMax f x)(v:E n):
    fderiv ℝ (fderiv ℝ f) x v v≤0:=by
  let A:ℝ→L[ℝ] E n:=(ContinuousLinearMap.id ℝ ℝ).smulRight v
  let J:ℝ→E n:=fun t=>x+A t
  let g:=f∘J
  have hJ (t:ℝ):HasFDerivAt J A t:=A.hasFDerivAt.const_add x
  have hJ0:J 0=x:=by simp[J]
  have hg:ContDiffAt ℝ 2 g 0:=by
    have hc:ContDiffAt ℝ 2 J 0:=contDiffAt_const.add A.contDiff.contDiffAt
    exact (hJ0.symm ▸ hf).comp 0 hc
  have hgmax:IsLocalMax g 0:=by
    change ∀ᶠ t in 𝓝 (0:ℝ),g t≤g 0
    have h:=((hJ 0).continuousAt.tendsto.eventually (show ∀ᶠ y in 𝓝 (J 0),f y≤f x from hJ0.symm ▸ hmax))
    exact h.mono (fun t ht=>by simpa[g,hJ0] using ht)
  have he:deriv g=ᶠ[𝓝 (0:ℝ)] fun t=>fderiv ℝ f (J t) v:=by
    have hn:∀ᶠ t in 𝓝 (0:ℝ),ContDiffAt ℝ 1 f (J t):=
      (hJ 0).continuousAt.tendsto.eventually (hJ0.symm ▸ ((hf.eventually (by decide)).mono (fun _ h=>h.of_le (by decide))))
    filter_upwards[hn] with t ht
    rw[←fderiv_apply_one_eq_deriv,show g=f∘J by rfl,
      fderiv_comp t (ht.differentiableAt (by decide)) (hJ t).differentiableAt,(hJ t).fderiv]
    simp[A]
  have hDer:deriv (deriv g) 0=fderiv ℝ (fderiv ℝ f) x v v:=by
    rw[he.deriv_eq]
    have hF:HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (J 0):=by
      rw[hJ0]
      exact ((hf.fderiv_right (m:=1) (by decide)).differentiableAt_one).hasFDerivAt
    have h:=((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp 0 (hF.comp 0 (hJ 0))).fderiv
    rw[←fderiv_apply_one_eq_deriv]
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v)∘fderiv ℝ f∘J) 0 1=_
    rw[h]
    simp[A]
  by_contra h
  have h2:0<deriv (deriv g) 0:=by rw[hDer];exact lt_of_not_ge h
  have hCont:ContinuousAt (deriv (deriv g)) 0:=
    (show ContDiffAt ℝ 0 (deriv (deriv g)) 0 from
      (show ContDiffAt ℝ 1 (deriv g) 0 from hg.derivWithin (by decide)).derivWithin (by decide)).continuousAt
  have hNear:∀ᶠ t in 𝓝 (0:ℝ),0<deriv (deriv g) t:=
    hCont (lt_mem_nhds h2)
  have hgc:∀ᶠ t in 𝓝 (0:ℝ),ContinuousAt g t:=
    (hg.eventually (by decide: (2:ℕ∞ω)≠(∞:ℕ∞ω))).mono fun _ h=>h.continuousAt
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (hNear.and (hgc.and hgmax))
  let I:=Icc (-r/2) (r/2)
  have hI:I⊆ball (0:ℝ) r:=by
    intro t ht
    rw[mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith[ht.1,ht.2]
  have hStrict:StrictConvexOn ℝ I g:=strictConvexOn_of_deriv2_pos' (convex_Icc _ _)
    (fun t ht=>(hball (hI ht)).2.1.continuousWithinAt)
    (fun t ht=>(hball (hI ht)).1)
  have ha:(-r/2)∈I:=⟨le_rfl,by linarith⟩
  have hb:(r/2)∈I:=⟨by linarith,le_rfl⟩
  have hh:=hStrict.2 ha hb (by linarith) (by norm_num:0<(1/2:ℝ)) (by norm_num:0<(1/2:ℝ)) (by norm_num:(1/2:ℝ)+1/2=1)
  have hmid:(1/2:ℝ) • (-r/2)+(1/2:ℝ) • (r/2)=0:=by simp[smul_eq_mul];ring
  rw[hmid,smul_eq_mul,smul_eq_mul] at hh
  linarith[(hball (hI ha)).2.2,(hball (hI hb)).2.2]


/-- The intrinsic Laplacian of an ambient smooth test is nonpositive at
a maximum of its restriction to the actual unit sphere. -/
theorem round_laplacian_nonpos_of_max {n : ℕ} {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (q : RoundSphere n)
    (hm : ∀ y : RoundSphere n, f y.val ≤ f q.val) :
    roundLaplacian f q.val ≤ 0 := by
  have hq : ‖q.val‖ = 1 := by simp
  have hq₀ : q.val ≠ 0 := by
    intro he
    simp [he] at hq
  let F := radialExtension f
  have hF (x : Amb n) (hx : x ≠ 0) : ContDiffAt ℝ ∞ F x :=
    hf.contDiffAt.comp x (contDiffAt_radialRetraction hx)
  have hFmax : IsLocalMax F q.val := by
    have hnear : ∀ᶠ y in 𝓝 q.val, y ≠ 0 :=
      IsOpen.eventually_mem isOpen_compl_singleton hq₀
    filter_upwards [hnear] with y hy
    let yr : RoundSphere n := ⟨radialRetraction y, by
      rw [mem_sphere, dist_zero_right]
      exact norm_radialRetraction hy⟩
    change f (radialRetraction y) ≤ f (radialRetraction q.val)
    rw [radialRetraction_eq_self_of_norm_eq_one hq]
    exact hm yr
  have hG : DifferentiableAt ℝ (gradient F) q.val :=
    (contDiffAt_sphereGradient_of_contDiffAt (hF q.val hq₀)).differentiableAt (by simp)
  have hT : DifferentiableAt ℝ (roundGradient f) q.val :=
    (contDiffAt_sphereProjectedGradient_of_contDiffAt hf.contDiffAt).differentiableAt (by simp)
  have hEq : ∀ᶠ y in 𝓝 q.val, ‖y‖ = 1 → gradient F y - roundGradient f y = 0 := by
    filter_upwards with y hy
    rw [gradient_radialExtension_eq_sphereProjectedGradient hy (hf.differentiable (by simp) y)]
    exact sub_self _
  have hDiv := sphereDivergence_eq_zero_of_eventually_eq_zero_on_unitSphere hq
    (show DifferentiableAt ℝ (fun y => gradient F y - roundGradient f y) q.val from hG.sub hT) hEq
  rw [sphereDivergence_sub hG hT, sub_eq_zero, ← roundLaplacian] at hDiv
  rw [← hDiv, ← unitDivergence_eq_sphereDivergence, unitDivergence,
    ← trace_unitProj_comp_unitProj hq]
  change LinearMap.trace ℝ (Amb n)
      ((unitProj q.val).comp ((fderiv ℝ (gradient F) q.val).comp (unitProj q.val))).toLinearMap ≤ 0
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  rw [trace_in_orthonormal_basis b]
  apply Finset.sum_nonpos
  intro i _
  let u := unitProj q.val (b i)
  change ⟪b i, unitProj q.val (fderiv ℝ (gradient F) q.val u)⟫_ℝ ≤ 0
  rw [real_inner_comm (unitProj q.val (fderiv ℝ (gradient F) q.val u)) (b i)]
  have hself (a b : Amb n) : ⟪unitProj q.val a, b⟫_ℝ = ⟪a, unitProj q.val b⟫_ℝ := by
    rw [unitProj_apply, unitProj_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm a q.val]
    ring
  rw [hself, inner_fderiv_gradient_eq_second ((hF _ hq₀).of_le (by simp))]
  exact ambient_second_nonpos_of_local_max ((hF _ hq₀).of_le (by simp)) hFmax u

end YauGap.Selection
