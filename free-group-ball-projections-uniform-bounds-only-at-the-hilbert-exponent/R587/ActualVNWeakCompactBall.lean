module
public import R587.ActualTracialVNColumn
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Compactness.Compact
@[expose] public section
noncomputable section
namespace R587
open Set Filter
open scoped Topology ComplexInnerProductSpace
universe u
variable {H:Type u}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]

/-- A bounded sequence of actual operators has an actual bounded weak
operator limit along an ultrafilter refining atTop. The proof uses
compact scalar balls and genuine Hilbert Riesz representation, not
a normality/compactness axiom for von Neumann algebras. The limit
remains in the actual bicommutant. -/
theorem exists_weak_operator_cluster (M:VonNeumannAlgebra H)(A:ℕ→VNOp H)(hA:∀n,A n∈M)
    {C:ℝ}(hC:0≤C)(hB:∀n,‖A n‖≤C):
    ∃u:Ultrafilter ℕ, (u:Filter ℕ)≤atTop ∧ ∃B:VNOp H,B∈M ∧ ‖B‖≤C ∧
      ∀x y:H,Tendsto (fun n=>⟪A n x,y⟫) (u:Filter ℕ) (𝓝 ⟪B x,y⟫):=by
  classical
  obtain ⟨u,hu⟩:=Filter.exists_ultrafilter_le (atTop:Filter ℕ)
  have hBound (x y:H)(n:ℕ):‖⟪A n x,y⟫‖≤C*‖x‖*‖y‖:=by
    exact (norm_inner_le_norm (𝕜:=ℂ) _ _).trans
      (mul_le_mul_of_nonneg_right (((A n).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _))) (norm_nonneg _))
  have hLimit:∀x y:H,∃c:ℂ,‖c‖≤C*‖x‖*‖y‖ ∧
      Tendsto (fun n=>⟪A n x,y⟫) (u:Filter ℕ) (𝓝 c):=by
    intro x y
    let f:=fun n:ℕ=>⟪A n x,y⟫
    have hmem:(u.map f:Filter ℂ)≤𝓟 (Metric.closedBall (0:ℂ) (C*‖x‖*‖y‖)):=by
      rw [Ultrafilter.coe_map,le_principal_iff]
      change f ⁻¹' Metric.closedBall (0:ℂ) (C*‖x‖*‖y‖) ∈ (u:Filter ℕ)
      exact Eventually.of_forall (fun n=>by simpa [f,Metric.mem_closedBall,dist_eq_norm] using hBound x y n)
    obtain ⟨c,hc,hlim⟩:=(isCompact_closedBall (0:ℂ) (C*‖x‖*‖y‖)).ultrafilter_le_nhds (u.map f) hmem
    refine ⟨c,by simpa [Metric.mem_closedBall,dist_eq_norm] using hc,?_⟩
    exact hlim
  choose c hc hlim using hLimit
  let φlin:=fun x:H=>
    (show H→ₗ[ℂ]ℂ from
      {toFun:=c x
       map_add':=fun y z=>tendsto_nhds_unique (hlim x (y+z)) (by
         simpa only [inner_add_right] using (hlim x y).add (hlim x z))
       map_smul':=fun a y=>tendsto_nhds_unique (hlim x (a•y)) (by
         simpa only [inner_smul_right,smul_eq_mul,RingHom.id_apply] using tendsto_const_nhds.mul (hlim x y))})
  let φ:=fun x:H=>(φlin x).mkContinuous (C*‖x‖) (hc x)
  let Bfun:=fun x:H=>(InnerProductSpace.toDual ℂ H).symm (φ x)
  have hInner (x y:H):⟪Bfun x,y⟫=c x y:=InnerProductSpace.toDual_symm_apply
  have hNorm (x:H):‖Bfun x‖≤C*‖x‖:=by
    change ‖(InnerProductSpace.toDual ℂ H).symm (φ x)‖≤_
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hC (norm_nonneg _)) (hc x)
  let Blinear:H→ₗ[ℂ]H:=
    {toFun:=Bfun
     map_add':=by
       intro x z
       apply (InnerProductSpace.toDual ℂ H).injective
       ext y
       change ⟪Bfun (x+z),y⟫=⟪Bfun x+Bfun z,y⟫
       rw [inner_add_left,hInner,hInner,hInner]
       exact tendsto_nhds_unique (hlim (x+z) y) (by
         simpa only [map_add,inner_add_left] using (hlim x y).add (hlim z y))
     map_smul':=by
       intro a x
       simp only [RingHom.id_apply]
       apply (InnerProductSpace.toDual ℂ H).injective
       ext y
       change ⟪Bfun (a•x),y⟫=⟪a•Bfun x,y⟫
       rw [inner_smul_left,hInner,hInner]
       exact tendsto_nhds_unique (hlim (a•x) y) (by
         simpa only [map_smul,inner_smul_left] using
          (tendsto_const_nhds (x:=(starRingEnd ℂ) a)).mul (hlim x y))}
  let B:=Blinear.mkContinuous C hNorm
  have hWeak (x y:H):Tendsto (fun n=>⟪A n x,y⟫) (u:Filter ℕ) (𝓝 ⟪B x,y⟫):=by
    change Tendsto _ _ (𝓝 ⟪Bfun x,y⟫)
    rw [hInner]
    exact hlim x y
  have hM:B∈M:=by
    change B∈M.carrier
    rw [←M.centralizer_centralizer']
    apply Set.mem_centralizer_iff.mpr
    intro T hT
    apply ContinuousLinearMap.ext
    intro x
    change T (B x)=B (T x)
    apply (InnerProductSpace.toDual ℂ H).injective
    ext y
    change ⟪T (B x),y⟫=⟪B (T x),y⟫
    rw [←ContinuousLinearMap.adjoint_inner_right]
    have hleft:=hWeak x (T.adjoint y)
    have hright:=hWeak (T x) y
    have he (n:ℕ):⟪A n x,T.adjoint y⟫=⟪A n (T x),y⟫:=by
      rw [ContinuousLinearMap.adjoint_inner_right]
      have hcomm:=Set.mem_centralizer_iff.mp hT (A n) (hA n)
      rw [show T (A n x)=A n (T x) from congrArg (fun Q:VNOp H=>Q x) hcomm.symm]
    simp_rw [he] at hleft
    exact tendsto_nhds_unique hleft hright
  exact ⟨u,hu,B,hM,LinearMap.mkContinuous_norm_le _ hC hNorm,hWeak⟩

end R587
