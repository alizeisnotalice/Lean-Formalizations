module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology

/-- The finite-interval monotone potential substitutes for improper signed derivative integrals. -/
theorem smallFiniteEnergyReceiver
    (E R U g J L : ℝ→ℝ) (B A M E₀ Etop L₀ : ℝ)
    (hB:0≤B) (hA:0≤A)
    (hDiff:∀ x : ℝ, 0 < x → DifferentiableAt ℝ E x ∧ DifferentiableAt ℝ R x ∧ DifferentiableAt ℝ U x ∧
      DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ J x ∧ DifferentiableAt ℝ L x)
    (hEd:∀ x : ℝ, 0 < x → (1+B)*(1-R x)*deriv U x - A*deriv J x≤2*deriv E x)
    (hU:∀ x : ℝ, 0 < x →g x≤U x) (hR:∀ x : ℝ, 0 < x →0≤deriv R x)
    (hL:∀ x : ℝ, 0 < x →deriv L x≤(1-R x)*deriv g x)
    (hE0:Tendsto E (𝓝[>] 0) (𝓝 E₀)) (hEtop:Tendsto E atTop (𝓝 Etop))
    (hV0:Tendsto (fun x=>(1-R x)*(U x-g x)) (𝓝[>] 0) (𝓝 0))
    (hVtop:Tendsto (fun x=>(1-R x)*(U x-g x)) atTop (𝓝 0))
    (hJ0:Tendsto J (𝓝[>] 0) (𝓝 0)) (hJ:∀ x : ℝ, 0 < x →J x≤M)
    (hL0:Tendsto L (𝓝[>] 0) (𝓝 L₀))
    (hLtop:Tendsto L atTop (𝓝 0)) : 2*E₀-(1+B)*L₀≤2*Etop+A*M := by
  let Q (x:ℝ):=2*E x-(1+B)*((1-R x)*(U x-g x))+A*J x-(1+B)*L x
  have hQ (x:ℝ) (hx:0<x) : HasDerivAt Q
    (2*deriv E x-(1+B)*((-deriv R x)*(U x-g x)+(1-R x)*(deriv U x-deriv g x))+
        A*deriv J x-(1+B)*deriv L x) x := by
    obtain ⟨he,hr,hu,hg,hj,hl⟩:=hDiff x hx
    have H:=(((he.hasDerivAt.const_mul 2).sub
      (((hr.hasDerivAt.const_sub 1).mul (hu.hasDerivAt.sub hg.hasDerivAt)).const_mul (1+B))).add
      (hj.hasDerivAt.const_mul A)).sub (hl.hasDerivAt.const_mul (1+B))
    convert H using 1 <;> simp [Q,Pi.sub_apply,Pi.add_apply] <;> ring
  have hMono : MonotoneOn Q (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun x hx=>(hQ x hx).continuousAt.continuousWithinAt
    · exact fun x hx=>(hQ x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hQ x hx).deriv]
      have h1:=hEd x hx
      have h2:=mul_le_mul_of_nonneg_left (hL x hx) (show 0≤1+B by linarith)
      have h3:=mul_nonneg (hR x hx) (sub_nonneg.mpr (hU x hx))
      have h4:=mul_nonneg (show 0≤1+B by linarith) h3
      linarith
  have hQ0 : Tendsto Q (𝓝[>] 0) (𝓝 (2*E₀-(1+B)*L₀)) := by
    convert (((hE0.const_mul 2).sub (hV0.const_mul (1+B))).add (hJ0.const_mul A)).sub (hL0.const_mul (1+B)) using 1 <;> simp [Q] <;> ring
  have hT (x:ℝ) (hx:0<x) : 2*E₀-(1+B)*L₀≤Q x := by
    apply le_of_tendsto hQ0
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)] with y hy hyx
    exact hMono hy hx hyx.le
  have H := (((hEtop.const_mul 2).sub (hVtop.const_mul (1+B))).add (tendsto_const_nhds (x:=A*M))).sub (hLtop.const_mul (1+B))
  have htop : Tendsto (fun x=>2*E x-(1+B)*((1-R x)*(U x-g x))+A*M-(1+B)*L x) atTop (𝓝 (2*Etop+A*M)) := by
    convert H using 1 <;> ring
  apply ge_of_tendsto htop
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hx' := mul_le_mul_of_nonneg_left (hJ x hx) hA
  unfold Q at hT
  linarith [hT x hx]
end R552
