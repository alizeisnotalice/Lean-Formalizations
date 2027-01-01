module
public import R604.ActualCurveDirectionCover

@[expose] public section
namespace R604
open Set
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3000000

def FiberChainData.restrict {n:ℕ}{a c a' c':ℝ}(D:FiberChainData n a c)
    (hI:Ioo a' c'⊆Ioo a c):FiberChainData n a' c' where
  b:=D.b
  X:=D.X
  w:=D.w
  pivot:=D.pivot
  sign:=D.sign
  sign_unit:=D.sign_unit
  pivot_value:=fun j hj t ht=>D.pivot_value j hj t (hI ht)
  coordinate_bound:=fun j hj t ht=>D.coordinate_bound j hj t (hI ht)
  weight_pos:=fun j hj t ht=>D.weight_pos j hj t (hI ht)
  weight_cont:=fun j hj=>(D.weight_cont j hj).mono hI
  deriv_eq:=fun j hj t ht=>D.deriv_eq j hj t (hI ht)
  last_constant:=by obtain ⟨V,hV⟩:=D.last_constant;exact ⟨V,fun t ht=>hV t (hI ht)⟩

def JointCurvePiece {n s:ℕ}{α:Type*}(E:Finset α)(t:α→ℝ)(v:ℝ→Fin s→Ambient n):Prop:=
  (∃w:Fin s→Ambient n,∀z∈E,v (t z)=w)∨
  ∃a c:ℝ,a<c∧
    ∃Q:Fin s→FiberChainData n a c,∃scale:ℝ→Fin s→ℝ,
      (∀z∈E,t z∈Ioo a c)∧
      ∀z∈E,∀i,v (t z) i=scale (t z) i • (Q i).X 0 (t z)

theorem actual_joint_curve_piece {n s:ℕ}{α:Type*}(E:Finset α)(t:α→ℝ)(v:ℝ→Fin s→Ambient n)
    (h:∀i,CurveDirectionPiece E t (fun u=>v u i)):JointCurvePiece E t v:=by
  by_cases hE:E.Nonempty
  · obtain ⟨z,hz⟩:=hE
    by_cases hS:0<s
    · by_cases hSame:∃u:ℝ,∀z∈E,t z=u
      · obtain ⟨u,hu⟩:=hSame
        exact Or.inl ⟨v u,fun z hz=>by rw [hu z hz]⟩
      · have H:∀i:Fin s,∃a c:ℝ,a<c∧∃Q:FiberChainData n a c,∃scale:ℝ→ℝ,
          (∀u∈Ioo a c,v u i=scale u • Q.X 0 u)∧∀z∈E,t z∈Ioo a c:=by
          intro i
          exact (h i).resolve_left hSame
        choose a c hac Q scale hQ hT using H
        let F:Finset ℝ:=(Finset.univ:Finset (Fin s)).image a
        let G:Finset ℝ:=(Finset.univ:Finset (Fin s)).image c
        let i₀:Fin s:=⟨0,hS⟩
        have hF:F.Nonempty:=⟨a i₀,Finset.mem_image.mpr ⟨i₀,Finset.mem_univ _,rfl⟩⟩
        have hG:G.Nonempty:=⟨c i₀,Finset.mem_image.mpr ⟨i₀,Finset.mem_univ _,rfl⟩⟩
        let A:=F.max' hF
        let C:=G.min' hG
        have hI:∀i,Ioo A C⊆Ioo (a i) (c i):=by
          intro i u hu
          exact ⟨(F.le_max' _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).trans_lt hu.1,
            hu.2.trans_le (G.min'_le _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))⟩
        have hJ:∀z∈E,t z∈Ioo A C:=by
          intro z hz
          obtain ⟨i,_,hi⟩:=Finset.mem_image.mp (F.max'_mem hF)
          obtain ⟨j,_,hj⟩:=Finset.mem_image.mp (G.min'_mem hG)
          refine ⟨?_,?_⟩
          · change F.max' hF<t z
            rw [←hi];exact (hT i z hz).1
          · change t z<G.min' hG
            rw [←hj];exact (hT j z hz).2
        exact Or.inr ⟨A,C,(hJ z hz).1.trans (hJ z hz).2,
          fun i=>(Q i).restrict (hI i),fun u i=>scale i u,hJ,
          fun z hz i=>hQ i (t z) (hI i (hJ z hz))⟩
    · left
      exact ⟨v (t z),fun z' hz'=>by funext i;exact (Nat.not_lt_zero i.val (by omega)).elim⟩
  · exact Or.inl ⟨v 0,fun z hz=>(hE ⟨z,hz⟩).elim⟩

/-- Joint refinement preserves every original label. The number of
pieces is bounded by the product of the individual quantitative
chain-cover bounds, independent of the number of original labels. -/
theorem actual_joint_curve_cover {n s D:ℕ}(hn:0<n){α:Type*}
    (E:Finset α)(t:α→ℝ){S:Set ℝ}(v:ℝ→Fin s→Ambient n)(ht:∀z∈E,t z∈S)
    (A:Fin s→Fin n→SAExpr 2)(hAS:∀j i,(A j i).size≤D)(hAD:∀j i,(A j i).degree≤D)
    (hA:∀j i,CurveScalarFormula S (fun u=>v u j i) (A j i)):
    ∃F:Finset (Finset α),F.card≤(curveDirectionCoverBudget n D)^s∧
      F.biUnion id=E∧∀J∈F,JointCurvePiece J t v:=by
  have H:∀i:Fin s,∃F:Finset (Finset α),F.card≤curveDirectionCoverBudget n D∧
      F.biUnion id=E∧∀J∈F,CurveDirectionPiece J t (fun u=>v u i):=by
    intro i
    obtain ⟨F,hF,hCov,hJ⟩:=actual_curve_direction_cover hn E t (fun j u=>v u i j) ht
      (A i) (hAS i) (hAD i) (hA i)
    have hEq:curveCoordVector (fun j u=>v u i j)=fun u=>v u i:=by
      funext u;ext j;rfl
    rw [hEq] at hJ
    exact ⟨F,hF,hCov,hJ⟩
  choose B hB hCov hJ using H
  -- Each tuple of pieces yields its exact intersection, even when empty.
  let W:((i:Fin s)→{J // J∈B i})→Finset α:=fun q=>E.filter (fun z=>∀i,z∈(q i).val)
  let F:Finset (Finset α):=Finset.univ.image W
  refine ⟨F,?_,?_,?_⟩
  · calc
      _≤(Finset.univ:Finset ((i:Fin s)→{J // J∈B i})).card:=Finset.card_image_le
      _=∏i:Fin s,(B i).card:=by simp [Fintype.card_pi]
      _≤∏_:Fin s,curveDirectionCoverBudget n D:=Finset.prod_le_prod' fun i _=>hB i
      _=_:=by simp
  · ext z
    constructor
    · intro hz
      obtain ⟨J,hJ,hzJ⟩:=Finset.mem_biUnion.mp hz
      obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp hJ
      exact (Finset.mem_filter.mp hzJ).1
    · intro hz
      have hEach:∀i:Fin s,∃J∈B i,z∈J:=by
        intro i
        have H:z∈(B i).biUnion id:=by rw [hCov i];exact hz
        exact Finset.mem_biUnion.mp H
      choose J hJB hzJ using hEach
      let q: (i:Fin s)→{J // J∈B i}:=fun i=>⟨J i,hJB i⟩
      exact Finset.mem_biUnion.mpr ⟨W q,Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩,
        Finset.mem_filter.mpr ⟨hz,hzJ⟩⟩
  · intro J hJF
    obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp hJF
    apply actual_joint_curve_piece
    intro i
    have hSub:W q⊆(q i).val:=fun _ hz=>(Finset.mem_filter.mp hz).2 i
    rcases hJ i (q i).val (q i).property with H|⟨a,c,hac,Q,scale,hQ,hT⟩
    · obtain ⟨u,hu⟩:=H
      exact Or.inl ⟨u,fun z hz=>hu z (hSub hz)⟩
    · exact Or.inr ⟨a,c,hac,Q,scale,hQ,fun z hz=>hT z (hSub hz)⟩

end
end R604
