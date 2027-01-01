module
public import R604.ActualSmallRegularValues
public import R604.ActualOpenSemialgebraicWall

@[expose] public section
namespace R604
open Set Filter MvPolynomial MeasureTheory
open scoped Classical Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

theorem SAExpr.cutPolynomial_closure_frontier {n:ℕ}(a:SAExpr n)(x:Ambient n)
    (hx:x∈closure a.denotation)(hNo:x∉a.denotation):
    saEval a.cutPolynomial x=0:=by
  by_contra h
  have hp:∀p∈a.atoms,p≠0→saEval p x≠0:=fun p hp hn=>a.cutPolynomial_nonzero_atoms x h p hp hn
  have H:=a.eventually_same_of_nonzero x hp
  have H':∀ᶠ y in 𝓝 x,y∉a.denotation:=H.mono (fun y hy hyA=>hNo (hy.mp hyA))
  letI:NeBot (𝓝[a.denotation] x):=mem_closure_iff_nhdsWithin_neBot.mp hx
  have HH:∀ᶠ y in 𝓝[a.denotation] x,y∉a.denotation:=H'.filter_mono nhdsWithin_le_nhds
  have Hbad:∀ᶠ y in 𝓝[a.denotation] x,False:=by
    filter_upwards [HH,self_mem_nhdsWithin] with y hy hy'
    exact hy hy'
  exact Hbad.exists.choose_spec

def cadCoordinateLiftPolynomial {n m:ℕ}(e:Fin m↪Fin n)
    (p:MvPolynomial (Fin m) ℝ):MvPolynomial (Fin n) ℝ:=MvPolynomial.rename e p

theorem cadCoordinateLiftPolynomial_eval {n m:ℕ}(e:Fin m↪Fin n)
    (p:MvPolynomial (Fin m) ℝ)(x:Ambient n):
    saEval (cadCoordinateLiftPolynomial e p) x=saEval p (coordinateProjection e x):=by
  unfold saEval cadCoordinateLiftPolynomial
  rw [MvPolynomial.eval_rename]
  rfl

theorem cadCoordinateLiftPolynomial_degree {n m:ℕ}(e:Fin m↪Fin n)
    (p:MvPolynomial (Fin m) ℝ):
    (cadCoordinateLiftPolynomial e p).totalDegree≤p.totalDegree:=MvPolynomial.totalDegree_rename_le _ _

theorem CADFreeChart.projection_image_subset {n:ℕ}{S:Set (Ambient n)}(A:CADFreeChart S)
    {V:Set (Ambient A.m)}(hV:V⊆A.U):
    coordinateProjection A.e '' (A.f '' V)=V:=by
  rw [Set.image_image]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change coordinateProjection A.e (A.f x)∈V
    rw [A.inverse_coordinates x (hV hx)]
    exact hx
  · intro hy
    exact ⟨y,hy,A.inverse_coordinates y (hV hy)⟩

theorem CADFreeChart.graph_closure_projection {n:ℕ}{S:Set (Ambient n)}(A:CADFreeChart S)
    {V:Set (Ambient A.m)}(hV:V⊆A.U){x:Ambient n}(hx:x∈closure (A.f '' V)):
    coordinateProjection A.e x∈closure V:=by
  obtain ⟨seq,hSeq,hLim⟩:=mem_closure_iff_seq_limit.mp hx
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨fun j=>coordinateProjection A.e (seq j),?_,?_⟩
  · intro j
    have H:coordinateProjection A.e (seq j)∈coordinateProjection A.e '' (A.f '' V):=⟨seq j,hSeq j,rfl⟩
    rw [A.projection_image_subset hV] at H
    exact H
  · exact (cadFreeCoordinateCLM A.e).continuous.continuousAt.tendsto.comp hLim

theorem CADFreeChart.graph_closure_of_internal {n:ℕ}{S:Set (Ambient n)}(A:CADFreeChart S)
    {V:Set (Ambient A.m)}(hV:V⊆A.U){x:Ambient n}(hx:x∈closure (A.f '' V))
    (hInternal:coordinateProjection A.e x∈A.U):
    A.f (coordinateProjection A.e x)=x:=by
  obtain ⟨seq,hSeq,hLim⟩:=mem_closure_iff_seq_limit.mp hx
  let f:=coordinateProjection A.e
  have hMap:Continuous f:=(cadFreeCoordinateCLM A.e).continuous
  have ht:Tendsto (fun j=>f (seq j)) atTop (𝓝 (f x)):=hMap.continuousAt.tendsto.comp hLim
  have hc:ContinuousAt A.f (f x):=(A.continuousOn _ hInternal).continuousAt (A.openU.mem_nhds hInternal)
  have hLim':Tendsto (fun j=>A.f (f (seq j))) atTop (𝓝 (A.f (f x))):=hc.tendsto.comp ht
  have hEq:∀j,A.f (f (seq j))=seq j:=by
    intro j
    obtain ⟨y,hy,hyEq⟩:=hSeq j
    rw [←hyEq]
    change A.f (coordinateProjection A.e (A.f y))=A.f y
    rw [A.inverse_coordinates y (hV hy)]
  simp_rw [hEq] at hLim'
  exact tendsto_nhds_unique hLim' hLim

theorem actual_gradient_of_linearPerturb_max {n:ℕ}(f:Ambient n→ℝ)(v x:Ambient n)
    (hf:AnalyticAt ℝ f x)
    (hMax:IsLocalMax (fun y=>f y - innerSL ℝ v y) x):
    actualFreeGradient f x=v:=by
  let L:=innerSL ℝ v
  have hD:=hf.differentiableAt.hasFDerivAt.sub (L.hasFDerivAt (x:=x))
  have hZero:(fderiv ℝ f x-L)=0:=hD.fderiv.symm.trans hMax.fderiv_eq_zero
  ext i
  have H:=congrArg (fun A:Ambient n→L[ℝ]ℝ=>A (ambientCoordinateUnit i)) hZero
  change actualFreeGradient f x i=v i
  change fderiv ℝ f x (ambientCoordinateUnit i)-L (ambientCoordinateUnit i)=0 at H
  have he:ambientCoordinateUnit i=EuclideanSpace.single i 1:=rfl
  rw [he,innerSL_apply_apply,EuclideanSpace.inner_single_right] at H
  simp at H
  change fderiv ℝ f x (EuclideanSpace.single i 1)=v i
  exact sub_eq_zero.mp H

theorem CADFreeChart.wall_domain_open {n:ℕ}{S:Set (Ambient n)}(A:CADFreeChart S)
    (Q:MvPolynomial (Fin n) ℝ):
    IsOpen {y∈A.U|saEval Q (A.f y)≠0}:=by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have H:ContinuousAt (fun z=>saEval Q (A.f z)) y:=
    (saEval_continuous Q).continuousAt.comp
      ((A.continuousOn y hy.1).continuousAt (A.openU.mem_nhds hy.1))
  exact Filter.Eventually.and (A.openU.mem_nhds hy.1) (H.eventually_ne hy.2)

theorem CADFreeChart.wall_projection_image {n:ℕ}{S:Set (Ambient n)}(A:CADFreeChart S)
    (Q:MvPolynomial (Fin n) ℝ):
    A.f '' {y∈A.U|saEval Q (A.f y)≠0}={x∈S|saEval Q x≠0}:=by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨A.mapsTo hy.1,hy.2⟩
  · intro hx
    have H:x∈A.f '' A.U:=Eq.mpr (congrArg (fun T:Set (Ambient n)=>x∈T) A.range_eq) hx.1
    obtain ⟨y,hy,rfl⟩:=H
    exact ⟨y,⟨hy,hx.2⟩,rfl⟩

theorem actual_continuousOn_image_components_le {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
    (f:X→Y)(S:Set X)(hf:ContinuousOn f S)(hFin:Finite (actualTopologicalComponents S)):
    Finite (actualTopologicalComponents (f '' S))∧
      Nat.card (actualTopologicalComponents (f '' S))≤Nat.card (actualTopologicalComponents S):=by
  let C:=actualTopologicalComponents (f '' S)
  have hRep:∀K:C,∃x∈S,K.val=connectedComponentIn (f '' S) (f x):=by
    intro K
    obtain ⟨y,hy,hK⟩:=K.property
    obtain ⟨x,hx,rfl⟩:=hy
    exact ⟨x,hx,hK⟩
  choose r hr hR using hRep
  let g:C→actualTopologicalComponents S:=fun K=>⟨connectedComponentIn S (r K),r K,hr K,rfl⟩
  have hg:Function.Injective g:=by
    intro K K' h
    apply Subtype.ext
    rw [hR K,hR K']
    have H:connectedComponentIn S (r K)=connectedComponentIn S (r K'):=congrArg Subtype.val h
    have H':r K'∈connectedComponentIn S (r K):=H.symm ▸ mem_connectedComponentIn (hr K')
    have H'' :f (r K')∈connectedComponentIn (f '' S) (f (r K)):=
      (hf.image_connectedComponentIn_subset (hr K)) ⟨r K',H',rfl⟩
    exact connectedComponentIn_eq H''
  haveI:Finite (actualTopologicalComponents S):=hFin
  exact ⟨Finite.of_injective g hg,Nat.card_le_card_of_injective g hg⟩

end
end R604
