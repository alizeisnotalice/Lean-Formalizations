module
public import R604.ActualWallGraphDimension
public import Mathlib.Topology.Separation.Connected

@[expose] public section
namespace R604
open Set Filter Polynomial MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 2000000

def wallPrefix {m n:ℕ}(z:Ambient (m+n)):Ambient m:=
  WithLp.toLp 2 (fun i=>z (Fin.castAdd n i))

/-- An actual triangular CAD cell with finite fibers over an initial
coordinate block cannot have a free suffix coordinate. Varying such a
coordinate continuously preserves each earlier coordinate, because
each nonfree predecessor has only finitely many roots of its same
nonzero polynomial. This produces a forbidden infinite fiber. -/
theorem actual_triangular_finite_fiber_free_prefix {m n D:ℕ}{S:Set (Ambient (m+n))}
    (A:CADTriangularChart S D)
    (hFin:∀y:Ambient m,Set.Finite {z∈S|wallPrefix z=y}):
    ∀i:Fin A.chart.m,(A.chart.e i).val<m:=by
  intro i
  by_contra! hi
  obtain ⟨x,hx⟩:=A.chart.nonemptyU
  let v:Ambient A.chart.m:=ambientCoordinateUnit i
  let p:ℝ→Ambient A.chart.m:=fun t=>x+t•v
  let g:ℝ→Ambient (m+n):=A.chart.f ∘ p
  have hp:Continuous p:=by dsimp [p];fun_prop
  have hOpen:IsOpen (p⁻¹' A.chart.U):=A.chart.openU.preimage hp
  have h0:(0:ℝ)∈p⁻¹' A.chart.U:=by simpa [p] using hx
  obtain ⟨ε,hε,hBall⟩:=Metric.isOpen_iff.mp hOpen 0 h0
  let J:=Ioo (-ε) ε
  have hJ0:(0:ℝ)∈J:=⟨by linarith,hε⟩
  have hPJ:∀t∈J,p t∈A.chart.U:=by
    intro t ht
    apply hBall
    simpa [Real.dist_eq,abs_lt] using And.intro ht.1 ht.2
  have hG:ContinuousOn g J:=A.chart.continuousOn.comp hp.continuousOn hPJ
  have hgS:∀t∈J,g t∈S:=fun t ht=>A.chart.mapsTo (hPJ t ht)
  have hCord:∀t∈J,∀j:Fin A.chart.m,g t (A.chart.e j)=p t j:=by
    intro t ht j
    exact congrArg (fun z:Ambient A.chart.m=>z j) (A.chart.inverse_coordinates (p t) (hPJ t ht))
  have hConst:∀k:ℕ,k<m→∀j:Fin (m+n),j.val=k→∀t∈J,g t j=g 0 j:=by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih=>
      intro hk j hj t ht
      by_cases hfree:j∈range A.chart.e
      · obtain ⟨l,rfl⟩:=hfree
        have hli:l≠i:=by intro H;rw [H] at hj;omega
        rw [hCord t ht,hCord 0 hJ0]
        simp [p,v,ambientCoordinateUnit_eval,hli]
      · have hPrefix:∀u∈J,cadPrefixBefore j (g u)=cadPrefixBefore j (g 0):=by
          intro u hu
          ext l
          exact ih l.val (by omega) (by omega) ⟨l.val,l.isLt.trans j.isLt⟩ rfl u hu
        let P:=cadEquationFiber j (A.eqn j) (g 0)
        have hP:P≠0:=by
          intro h
          have H:=(A.simple_owned j hfree _ (hgS 0 hJ0)).2
          change P.derivative.eval (g 0 j)≠0 at H
          rw [h,Polynomial.derivative_zero,Polynomial.eval_zero] at H
          exact H rfl
        have hRoot:∀u∈J,P.eval (g u j)=0:=by
          intro u hu
          have H:=(A.simple_owned j hfree _ (hgS u hu)).1
          unfold cadEquationFiber at H
          rw [hPrefix u hu] at H
          exact H
        let Z:=(fun u=>g u j) '' J
        have hZ:Z.Finite:=(Polynomial.finite_setOfPred_isRoot hP).subset (by
          rintro y ⟨u,hu,rfl⟩
          exact hRoot u hu)
        have hZc:IsPreconnected Z:=isPreconnected_Ioo.image _ ((ambientCoordCLM j).continuous.comp_continuousOn hG)
        by_contra h
        exact (hZc.infinite_of_nontrivial ⟨g t j,⟨t,ht,rfl⟩,g 0 j,⟨0,hJ0,rfl⟩,h⟩) hZ
  let Z:=g '' J
  have hZ:Z.Finite:=(hFin (wallPrefix (g 0))).subset (by
    rintro z ⟨t,ht,rfl⟩
    refine ⟨hgS t ht,?_⟩
    ext l
    exact hConst l.val l.isLt (Fin.castAdd n l) rfl t ht)
  have hZc:IsPreconnected Z:=isPreconnected_Ioo.image _ hG
  let t:=ε/2
  have ht:t∈J:=by exact ⟨by dsimp [t];linarith,by dsimp [t];linarith⟩
  have hne:g t≠g 0:=by
    intro H
    have HH:=congrArg (fun z:Ambient (m+n)=>z (A.chart.e i)) H
    rw [hCord t ht,hCord 0 hJ0] at HH
    dsimp [p,v] at HH
    simp [ambientCoordinateUnit_eval] at HH
    dsimp [t] at HH
    linarith
  exact (hZc.infinite_of_nontrivial ⟨g t,⟨t,ht,rfl⟩,g 0,⟨0,hJ0,rfl⟩,hne⟩) hZ

theorem actual_semialgebraic_finite_fiber_dimH {m n D:ℕ}{S:Set (Ambient (m+n))}
    (hS:SemialgebraicComplexity D S)
    (hFin:∀y:Ambient m,Set.Finite {z∈S|wallPrefix z=y}):
    dimH S≤(m:ℝ≥0∞):=by
  have hDim:realDimensionLE S (m+n):=by
    intro j hj
    rintro ⟨e,_⟩
    have H:j≤m+n:=by simpa using Fintype.card_le_of_injective e e.injective
    omega
  obtain ⟨L,hL,hProp,hCov,hUnique⟩:=actual_cad_triangular_partition_preparation hS hDim
  have hEq:S=⋃A∈L,A.denotation:=by
    ext x
    constructor
    · intro hx;obtain ⟨A,hA,hxA⟩:=hCov x hx;exact mem_iUnion₂.mpr ⟨A,hA,hxA⟩
    · intro hx;obtain ⟨A,hA,hxA⟩:=mem_iUnion₂.mp hx;exact (hProp A hA).1 hxA
  rw [hEq]
  change dimH (⋃ A ∈ (L:Set (SAExpr (m+n))), A.denotation)≤_
  rw [dimH_bUnion L.finite_toSet.countable]
  refine iSup₂_le fun B hB=>?_
  obtain ⟨hBSub,hNon,hConn,hBS,hBD,A,hAm,hU⟩:=hProp B hB
  have hf:∀y:Ambient m,Set.Finite {z∈B.denotation|wallPrefix z=y}:=
    fun y=>(hFin y).subset (fun z hz=>⟨hBSub hz.1,hz.2⟩)
  have hA:=actual_triangular_finite_fiber_free_prefix A hf
  let e:Fin A.chart.m↪Fin m:=⟨fun i=>⟨(A.chart.e i).val,hA i⟩,
    fun i j h=>A.chart.e.injective (Fin.ext (congrArg (fun z:Fin m=>z.val) h))⟩
  have hM:A.chart.m≤m:=by simpa using Fintype.card_le_of_injective e e.injective
  rw [←A.chart.range_eq]
  apply A.chart.analyticOnNhd.differentiableOn.dimH_image_le.trans
  apply (dimH_mono (subset_univ _)).trans
  rw [Real.dimH_univ_eq_finrank,ambient_finrank]
  exact_mod_cast hM

end
end R604
