module
public import R604.ActualCurveChainCover

@[expose] public section
namespace R604
open Set
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3000000

def curveDirectionCoverBudget (n D:ℕ):ℕ:=
  2*(curvePivotCutBudget n D+1)*(curveChainCoverBudget n n (curveRatioBudget D)+1)

def CurveDirectionPiece {n:ℕ}{α:Type*}(E:Finset α)(t:α→ℝ)(v:ℝ→Ambient n):Prop:=
  (∃u:ℝ,∀z∈E,t z=u)∨
  ∃a c:ℝ,a<c∧
    ∃Q:FiberChainData n a c,∃scale:ℝ→ℝ,
      (∀u∈Ioo a c,v u=scale u • Q.X 0 u)∧∀z∈E,t z∈Ioo a c

/-- All original labels of an arbitrary semialgebraic curve column
are covered by uniformly boundedly many genuine derivative chains,
up to exact scalar factors. A zero column is represented by zero
times a fixed constant unit coordinate, not omitted. -/
theorem actual_curve_direction_cover {n D:ℕ}(hn:0<n){α:Type*}
    (E:Finset α)(t:α→ℝ){S:Set ℝ}(f:Fin n→ℝ→ℝ)(ht:∀z∈E,t z∈S)
    (A:Fin n→SAExpr 2)(hAS:∀i,(A i).size≤D)(hAD:∀i,(A i).degree≤D)
    (hA:∀i,CurveScalarFormula S (f i) (A i)):
    ∃F:Finset (Finset α),F.card≤curveDirectionCoverBudget n D∧
      F.biUnion id=E∧∀J∈F,CurveDirectionPiece J t (curveCoordVector f):=by
  obtain ⟨T,hTC,hT⟩:=actual_curve_pivot_cuts hn f A hAS hAD hA
  let g:=fun z=>cutLabel T (t z)
  obtain ⟨hCount,hCover⟩:=actual_curve_finite_cut_cover E t T Set.univ isOpen_univ
    (fun _ _=>Set.mem_univ _) (fun _ _ _ _ _ _ _ _=>Set.mem_univ _)
  change (E.image g).card≤2*(T.card+1) at hCount
  have hEach:∀B∈E.image g,∃F:Finset (Finset α),
      F.card≤curveChainCoverBudget n n (curveRatioBudget D)+1∧
      F.biUnion id=comparisonGroup g E B∧
      ∀J∈F,CurveDirectionPiece J t (curveCoordVector f):=by
    intro B hB
    let J:=comparisonGroup g E B
    rcases hCover B hB with hSame|⟨a,c,hac,_,hNo,hT'⟩
    · refine ⟨{J},by simp,by simp [J],?_⟩
      intro J' hJ'
      rw [Finset.mem_singleton.mp hJ']
      exact Or.inl hSame
    · have hMeet:∃u∈Ioo a c,u∈S:=by
        obtain ⟨z,hz,hBz⟩:=Finset.mem_image.mp hB
        exact ⟨t z,hT' z (Finset.mem_filter.mpr ⟨hz,hBz⟩),ht z hz⟩
      obtain ⟨hSub,hPrep,hPivot⟩:=hT a c hac hMeet hNo
      rcases hPivot with hZero|⟨i,σ,hσ,hMax⟩
      · let i₀:Fin n:=⟨0,hn⟩
        let V:Ambient n:=flatCoordinate i₀
        have hP:∀u∈Ioo a c,V i₀=1:=by intro u hu;simp [V,flatCoordinate]
        have hB:∀u∈Ioo a c,∀j,|V j|≤1:=by
          intro u hu j
          by_cases h:j=i₀ <;> simp [V,flatCoordinate,h]
        let P:=CurveChainPrefix.initial (fun _=>V) i₀ 1 (by norm_num) hP hB
        let Q:=P.finish ⟨V,fun _ _=>rfl⟩
        refine ⟨{J},by simp,by simp [J],?_⟩
        intro J' hJ'
        rw [Finset.mem_singleton.mp hJ']
        refine Or.inr ⟨a,c,hac,Q,fun _=>0,?_,hT'⟩
        intro u hu
        rw [zero_smul]
        ext j
        exact hZero u hu j
      · have hNZ:∀u∈Ioo a c,f i u≠0:=by
          intro u hu hZ
          have H:0<σ*f i u:=(hMax u hu).1
          rw [hZ,mul_zero] at H
          exact (lt_irrefl _ H)
        obtain ⟨C,hCS,hCD,hC,hCP,hCB,hCA,hCScale⟩:=
          actual_curve_normalized_column f A hAS hAD hA hSub i 1 (by norm_num) hNZ (fun u hu=>(hMax u hu).2)
            (fun j u hu=>(hPrep j).1 u hu)
        let Y:=curveCoordVector (curveNormalizedColumn f i 1)
        let P:=CurveChainPrefix.initial Y i 1 (by norm_num) hCP hCB
        have hYX:curvePrefixCoordinate P=curveNormalizedColumn f i 1:=rfl
        let G:CurvePrefixGraph P (curveRatioBudget D):=⟨C,hCS,hCD,by rw [hYX];exact hC,by rw [hYX];exact hCA⟩
        obtain ⟨F,hF,hFcov,hFJ⟩:=actual_curve_chain_finite_cover hn n P G hac (by omega) J t hT'
        refine ⟨F,hF.trans (Nat.le_succ _),hFcov,?_⟩
        intro K hK
        rcases hFJ K hK with H|⟨a',c',hac',hSub',Q,hQX,hQT⟩
        · exact Or.inl H
        · refine Or.inr ⟨a',c',hac',Q,f i,?_,hQT⟩
          intro u hu
          rw [hQX]
          simpa [P,CurveChainPrefix.initial,Y] using hCScale u (hSub' hu)
  classical
  choose F hFCount hFcov hFJ using hEach
  let H:Finset (Finset α):=(E.image g).attach.biUnion (fun B=>F B.val B.property)
  refine ⟨H,?_,?_,?_⟩
  · calc
      _≤∑B:↥(E.image g), (F B.val B.property).card:=Finset.card_biUnion_le
      _≤∑_:↥(E.image g),(curveChainCoverBudget n n (curveRatioBudget D)+1):=
        Finset.sum_le_sum fun B _=>hFCount B.val B.property
      _=(E.image g).card*(curveChainCoverBudget n n (curveRatioBudget D)+1):=by simp
      _≤2*(curvePivotCutBudget n D+1)*(curveChainCoverBudget n n (curveRatioBudget D)+1):=
        Nat.mul_le_mul_right _ (hCount.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hTC _)))
      _=_:=rfl
  · ext z
    constructor
    · intro hz
      obtain ⟨J,hJ,hzJ⟩:=Finset.mem_biUnion.mp hz
      obtain ⟨B,hB,hJF⟩:=Finset.mem_biUnion.mp hJ
      have hZ:z∈(F B.val B.property).biUnion id:=Finset.mem_biUnion.mpr ⟨J,hJF,hzJ⟩
      rw [hFcov B.val B.property] at hZ
      exact (Finset.mem_filter.mp hZ).1
    · intro hz
      have hB:g z∈E.image g:=Finset.mem_image.mpr ⟨z,hz,rfl⟩
      let B:(E.image g):=⟨g z,hB⟩
      have hZ:z∈(F B.val B.property).biUnion id:=by
        rw [hFcov B.val B.property]
        exact Finset.mem_filter.mpr ⟨hz,rfl⟩
      obtain ⟨J,hJ,hzJ⟩:=Finset.mem_biUnion.mp hZ
      exact Finset.mem_biUnion.mpr ⟨J,Finset.mem_biUnion.mpr ⟨B,Finset.mem_attach _ _,hJ⟩,hzJ⟩
  · intro J hJ
    obtain ⟨B,hB,hJF⟩:=Finset.mem_biUnion.mp hJ
    exact hFJ B.val B.property J hJF

end
end R604
