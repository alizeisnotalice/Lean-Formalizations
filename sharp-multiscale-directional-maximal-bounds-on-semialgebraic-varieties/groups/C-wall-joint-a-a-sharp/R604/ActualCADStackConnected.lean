module
public import R604.ActualCADStackFormula

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section

def cadFiberStackSet (T:Finset ℝ)(k:ℕ)(b:Bool):Set ℝ:=
  {t | realRootRank T t=k∧decide (t∈T)=b}

theorem cadFiberStackSet_ordConnected (T:Finset ℝ)(k:ℕ)(b:Bool):
    (cadFiberStackSet T k b).OrdConnected:=by
  constructor
  intro a ha b' hb t ht
  have hR:realRootRank T a=realRootRank T b':=ha.1.trans hb.1.symm
  have hLabel:cutLabel T a=cutLabel T b':=by
    apply Prod.ext
    · exact Fin.ext hR
    · exact ha.2.trans hb.2.symm
  rcases lt_or_eq_of_le (ht.1.trans ht.2) with hlt|he
  · have hNo:=cutLabel_equal_no_root hlt hLabel
    have hA:a∉T:=hNo a ⟨le_rfl,hlt.le⟩
    have hB: b=false:=by simpa [hA] using ha.2.symm
    have hRt:realRootRank T t=k:=le_antisymm
      ((rootRank_mono T ht.2).trans_eq hb.1) (ha.1.symm ▸ rootRank_mono T ht.1)
    refine ⟨hRt,?_⟩
    simp [hNo t ht,hB]
  · have hTa:t=a:=le_antisymm (ht.2.trans_eq he.symm) ht.1
    exact hTa.symm▸ha

theorem cadFiberStackSet_sample_mem (T:Finset ℝ)(k:ℕ)(b:Bool)
    (hk:CADValidStackLabel T.card k b):
    cadFiberStackSample T k b∈cadFiberStackSet T k b:=by
  have H:=cadFiberStackSample_spec T k b hk
  refine ⟨H.1,?_⟩
  cases b <;> simp_all

theorem continuous_concatAmbient_scalar {X:Type*}[TopologicalSpace X]
    {n:ℕ}(y:X→Ambient n)(t:X→ℝ)(hy:Continuous y)(ht:Continuous t):
    Continuous fun x=>concatAmbient (y x) (scalarPoint (t x)):=by
  unfold concatAmbient
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+1)=>ℝ)).comp
  apply continuous_pi
  intro i
  induction i using Fin.addCases with
  | left j=>
    simp only [Fin.addCases_left]
    exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin n=>ℝ)).comp hy)
  | right j=>
    simp [scalarPoint]
    exact ht

def cadStackSet {n s D:ℕ}(F:Fin s→MvPolynomial (Fin (n+1)) ℝ)
    (C:Set (Ambient n))(k:ℕ)(b:Bool):Set (Ambient (n+1)):=
  ⋃x:C,(fun t=>concatAmbient x.val (scalarPoint t))''
    (cadFiberStackSet (cadRealRootUnion (D:=D) F x.val) k b)

theorem cadStackSet_preconnected {n s D N:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (C:Set (Ambient n))(hC:∀x∈C,∀y∈C,CADSameProjectionZeroPattern (D:=D) F x y)
    (hN:∀x:C,(cadRealRootUnion (D:=D) F x.val).card=N)(hConn:IsPreconnected C)
    (k:ℕ)(b:Bool)(hk:CADValidStackLabel N k b):
    IsPreconnected (cadStackSet (D:=D) F C k b):=by
  by_cases hE:C.Nonempty
  · letI:PreconnectedSpace C:=isPreconnected_iff_preconnectedSpace.mp hConn
    let G:C→Ambient (n+1):=fun x=>concatAmbient x.val
      (scalarPoint (cadStackSample (D:=D) F k b x.val))
    let S:=Set.range G
    have hS:IsPreconnected S:=by
      unfold S
      rw [←Set.image_univ]
      exact isPreconnected_univ.image _ (continuous_concatAmbient_scalar _ _
        continuous_subtype_val (cadStackSample_continuous F hF C hC hN k b)).continuousOn
    let V: C→Set (Ambient (n+1)):=fun x=>(fun t=>concatAmbient x.val (scalarPoint t))''
      (cadFiberStackSet (cadRealRootUnion (D:=D) F x.val) k b)
    have hV:∀x,IsPreconnected (V x):=fun x=>
      (cadFiberStackSet_ordConnected _ _ _).isPreconnected.image _
        (continuous_concatAmbient_scalar _ _ continuous_const continuous_id).continuousOn
    have hMem:∀x:C,G x∈V x:=by
      intro x
      refine ⟨cadStackSample (D:=D) F k b x.val,?_ ,rfl⟩
      exact cadFiberStackSet_sample_mem _ _ _ (by rw [hN x];exact hk)
    have hSV:S⊆⋃x,V x:=by
      rintro z ⟨x,rfl⟩
      exact Set.mem_iUnion.mpr ⟨x,hMem x⟩
    have hEq:cadStackSet (D:=D) F C k b=⋃x:C,S∪V x:=by
      ext z
      constructor
      · intro hz
        obtain ⟨x,hx⟩:=Set.mem_iUnion.mp hz
        exact Set.mem_iUnion.mpr ⟨x,Or.inr hx⟩
      · intro hz
        obtain ⟨x,hx⟩:=Set.mem_iUnion.mp hz
        rcases hx with hx|hx
        · exact hSV hx
        · exact Set.mem_iUnion.mpr ⟨x,hx⟩
    rw [hEq]
    apply isPreconnected_iUnion
    · obtain ⟨x,hx⟩:=hE
      refine ⟨G ⟨x,hx⟩,Set.mem_iInter.mpr (fun _=>Or.inl ⟨⟨x,hx⟩,rfl⟩)⟩
    · intro x
      exact IsPreconnected.union' ⟨G x,⟨⟨x,rfl⟩,hMem x⟩⟩ hS (hV x)
  · have H:cadStackSet (D:=D) F C k b=∅:=by
      ext z
      constructor
      · intro hz
        obtain ⟨x,hx⟩:=Set.mem_iUnion.mp hz
        exact False.elim (hE ⟨x.val,x.property⟩)
      · simp
    rw [H]
    exact isPreconnected_empty

end
end R604
