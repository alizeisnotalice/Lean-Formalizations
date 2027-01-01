module
public import Gap.Core.Components.Dense
public import Gap.Selection.DenseHilbertDual
public import Gap.Geometry.TensorBorelM15

@[expose] public noncomputable section
namespace YauGap.Components
open MeasureTheory Filter Set InnerProductSpace Geometry Selection Moving
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n:ℕ}
abbrev SmoothScalarFields (n:ℕ):Submodule ℝ (Amb n→ℝ) where
  carrier:={f|ContDiff ℝ ∞ f}
  add_mem' := by
    intro V W hV hW
    change ContDiff ℝ ∞ V at hV
    change ContDiff ℝ ∞ W at hW
    exact hV.add hW
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : Amb n => (0:ℝ))
    exact contDiff_const
  smul_mem' := by
    intro a V hV
    change ContDiff ℝ ∞ V at hV
    exact hV.const_smul a

theorem smoothScalar (F:SmoothScalarFields n):ContDiff ℝ ∞ F.val:=by exact F.property

def tensorScalarExtract (n:ℕ):SmoothTensorFields n→ₗ[ℝ] SmoothScalarFields n where
  toFun V:=⟨scalarPart n ∘ V.val,by change ContDiff ℝ ∞ _;exact (scalarPart n).contDiff.comp (smoothTensor V)⟩
  map_add' U V:=by
    apply Subtype.ext
    funext x
    exact map_add (scalarPart n) (U.val x) (V.val x)
  map_smul' a V:=by
    apply Subtype.ext
    funext x
    exact map_smul (scalarPart n) a (V.val x)

def scalarIdentityTest (n:ℕ)(F:SmoothScalarFields n):SmoothTensorFields n:=
  ⟨lift F.val,lift_smooth (smoothScalar F)⟩

theorem tensorScalarExtract_identity (F:SmoothScalarFields n):
    tensorScalarExtract n (scalarIdentityTest n F)=F:=by
  apply Subtype.ext
  exact funext (scalarPart_lift F.val)

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every bounded scalar distribution on the smooth scalar tests admits
the actual tensor Riesz representative, with the identical bound, on the
one-dimensional normalized identity summand. No L² density assumption. -/
theorem exists_scalarDistribution_lift (hn:0<n){t N:ℝ}(ht:0<t)(hN:0≤N)
    (Y:SmoothScalarFields n→ₗ[ℝ] ℝ)
    (hY:∀ F:SmoothScalarFields n,|Y F|≤N*Real.sqrt (scalarFirstEnergy t F.val)):
    ∃ Z:tensorSobolevSpace n t,‖Z‖≤N ∧
      ∀ V:SmoothTensorFields n,⟪Z,tensorSobolevJet n t V⟫_ℝ=Y (tensorScalarExtract n V):=by
  let J:=tensorSobolevJet n t
  let F:=Y.comp (tensorScalarExtract n)
  have hB(V:SmoothTensorFields n):|F V|≤N*‖J V‖:=by
    change |Y (tensorScalarExtract n V)|≤N*‖tensorSobolevJet n t V‖
    rw [tensorSobolevJet_norm ht.le]
    exact (hY _).trans (mul_le_mul_of_nonneg_left (contraction hn ht.le (smoothTensor V)) hN)
  obtain ⟨Z,hZ,hV⟩:= exists_denseHilbert_dual (D:=SmoothTensorFields n) (H:=tensorSobolevSpace n t)
    J (tensorSobolevJet_dense n t) F hN hB
  refine ⟨Z,hZ,?_⟩
  intro V
  have hEq:=hV V
  change ⟪Z,tensorSobolevJet n t V⟫_ℝ=Y (tensorScalarExtract n V) at hEq
  exact hEq

set_option maxHeartbeats 1500000 in
theorem scalarDistribution_lift_supported {t:ℝ}{Y:SmoothScalarFields n→ₗ[ℝ] ℝ}
    {Z:tensorSobolevSpace n t}{S:Set (Amb n)}
    (hZ:∀ V:SmoothTensorFields n,⟪Z,tensorSobolevJet n t V⟫_ℝ=Y (tensorScalarExtract n V))
    (hY:∀ F:SmoothScalarFields n,(∀ x∈S,F.val=ᶠ[𝓝[Metric.sphere (0:Amb n) (Real.sqrt n)] x] 0)→Y F=0):
    TensorDistributionSupported Z S:=by
  intro V hV
  rw [hZ]
  apply hY
  intro x hx
  filter_upwards [hV x hx] with y hy
  change scalarPart n (V.val y)=0
  rw [show V.val y=0 from hy,map_zero]

theorem scalarDistribution_lift_smooth_heat (hn:0<n){t L:ℝ}(ht:0<t)(hL:0≤L)
    {Y:SmoothScalarFields n→ₗ[ℝ] ℝ}{Z:tensorSobolevSpace n t}{g:Amb n→ℝ}(hg:ContDiff ℝ ∞ g)
    (hY:∀F:SmoothScalarFields n,Y F=∫x,g x*F.val x∂round n)
    (hZ:∀ V:SmoothTensorFields n,⟪Z,tensorSobolevJet n t V⟫_ℝ=Y (tensorScalarExtract n V)):
    tensorDistributionPrimitive hn ht hL Z=
      tensorSobolevJet n t (scalarIdentityTest n ⟨primitive hn L g,by change ContDiff ℝ ∞ _;exact primitive_smooth hn hL hg⟩):=by
  have hLoad:TensorDistributionLoad Z (lift g):=by
    intro V
    rw [hZ,hY]
    unfold roundTensorPair lift
    simp_rw [map_smul,real_inner_smul_left]
    rfl
  rw [tensorDistributionPrimitive_load hn ht hL (lift_smooth hg) hLoad]
  congr 1
  apply Subtype.ext
  exact primitive_lift hn L g

end YauGap.Components
