module
public import R604.ActualCADRealRootUnion

@[expose] public section
namespace R604
open Polynomial Set Filter
open scoped Classical Topology
noncomputable section

/-- An order-preserving transport of the actual union of real roots, with
each individual derivative's membership preserved. This is enough to construct
the cylindrical sections and sectors by their order rank. -/
def CADOrderedRootTransport {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(x y:Ambient n)(ε:ℝ):Prop:=
  ∃g:ℝ→ℝ,
    (∀r∈cadRealRootUnion (D:=D) F x,abs (r-g r)<ε)∧
    (∀l∈cadRealRootUnion (D:=D) F x,∀r∈cadRealRootUnion (D:=D) F x,l<r→g l<g r)∧
    (∀r:ℝ,r∈cadRealRootUnion (D:=D) F y↔∃l∈cadRealRootUnion (D:=D) F x,r=g l)∧
    (∀i:CADDerivativeIndex s D,∀r∈cadRealRootUnion (D:=D) F x,
      r∈(cadSpecializedRealPolynomial F i x).roots.toFinset↔
        g r∈(cadSpecializedRealPolynomial F i y).roots.toFinset)

theorem orderedRootTransport_of_joint_matching {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (x y:Ambient n)(h:CADSameProjectionZeroPattern (D:=D) F x y)
    (ε:ℝ)(hm:CADJointRealRootMatching (D:=D) F x y ε):
    CADOrderedRootTransport (D:=D) F x y ε:=by
  obtain ⟨u,v,hu,hv,hD,hE,hR,hO⟩:=hm
  let X:=cadRealRootUnion (D:=D) F x
  let Y:=cadRealRootUnion (D:=D) F y
  let I:=CADNonzeroDerivative (D:=D) F x
  have h0:∀i:CADDerivativeIndex s D,
      cadSpecializedRealPolynomial F i x=0↔cadSpecializedRealPolynomial F i y=0:=
    fun i=>(cadProjectedDerivative_degree_constancy F hF h i).1
  have hX:∀r:ℝ,r∈X↔∃i:I,∃k,u i k=(r:ℂ):=
    cadRootUnion_exhaustion F x x (fun _=>Iff.rfl) u hu
  have hY:∀r:ℝ,r∈Y↔∃i:I,∃k,v i k=(r:ℂ):=
    cadRootUnion_exhaustion F x y h0 v hv
  let g:ℝ→ℝ:=fun r=>
    if h:∃i:I,∃k,u i k=(r:ℂ) then (v h.choose h.choose_spec.choose).re else 0
  have hg:∀i k,(u i k).im=0→g ((u i k).re)=(v i k).re:=by
    intro i k hi
    have hU:u i k=((u i k).re:ℂ):=Complex.ext (by simp) (by simpa)
    have H:∃j:I,∃l,u j l=((u i k).re:ℂ):=⟨i,k,hU⟩
    have he:u H.choose H.choose_spec.choose=u i k:=
      H.choose_spec.choose_spec.trans hU.symm
    have Hv: v H.choose H.choose_spec.choose=v i k:=(hE _ _ _ _).mp he
    unfold g
    rw [dif_pos H,Hv]
  have hvReal:∀i k,(u i k).im=0→v i k=((v i k).re:ℂ):=by
    intro i k hi
    exact Complex.ext (by simp) (by simpa using (hR i k).mp hi)
  have huReal:∀i k,(v i k).im=0→u i k=((u i k).re:ℂ):=by
    intro i k hi
    exact Complex.ext (by simp) (by simpa using (hR i k).mpr hi)
  refine ⟨g,?_,?_,?_,?_⟩
  · intro r hr
    obtain ⟨i,k,hk⟩:=(hX r).mp hr
    have hi:(u i k).im=0:=by rw [hk];simp
    have he:(u i k).re=r:=by rw [hk];simp
    have hh:=hg i k hi
    rw [he] at hh
    have H:abs ((u i k).re-(v i k).re)<ε:=
      (complex_abs_re_sub_le_dist _ _).trans_lt (hD i k)
    rw [he,←hh] at H
    exact H
  · intro l hl r hr hlt
    obtain ⟨i,k,hk⟩:=(hX l).mp hl
    obtain ⟨j,t,ht⟩:=(hX r).mp hr
    have hi:(u i k).im=0:=by rw [hk];simp
    have hj:(u j t).im=0:=by rw [ht];simp
    have hi':(u i k).re=l:=by rw [hk];simp
    have hj':(u j t).re=r:=by rw [ht];simp
    have H:=hO i j k t hi hj
    rw [hi',hj'] at H
    have H1:=hg i k hi
    have H2:=hg j t hj
    rw [hi'] at H1
    rw [hj'] at H2
    rw [H1,H2]
    exact H.mp hlt
  · intro r
    constructor
    · intro hr
      obtain ⟨i,k,hk⟩:=(hY r).mp hr
      have hi:(v i k).im=0:=by rw [hk];simp
      have hU:=huReal i k hi
      refine ⟨(u i k).re,(hX _).mpr ⟨i,k,hU⟩,?_⟩
      rw [hg i k ((hR i k).mpr hi),hk]
      simp
    · rintro ⟨l,hl,rfl⟩
      obtain ⟨i,k,hk⟩:=(hX l).mp hl
      have hi:(u i k).im=0:=by rw [hk];simp
      have hi':(u i k).re=l:=by rw [hk];simp
      have H:=hg i k hi
      rw [hi'] at H
      exact (hY _).mpr ⟨i,k,by rw [H];exact hvReal i k hi⟩
  · intro i r hr
    by_cases hpi:cadSpecializedRealPolynomial F i x=0
    · simp [hpi,(h0 i).mp hpi]
    let j:I:=⟨i,hpi⟩
    have hpj:cadSpecializedRealPolynomial F i y≠0:=fun H=>hpi ((h0 i).mpr H)
    constructor
    · intro hri
      obtain ⟨k,hk⟩:=(real_root_mem_roster _ hpi (u j) (hu j) r).mp hri
      have hi:(u j k).im=0:=by rw [hk];simp
      have hi':(u j k).re=r:=by rw [hk];simp
      have H:=hg j k hi
      rw [hi'] at H
      exact (real_root_mem_roster _ hpj (v j) (hv j) (g r)).mpr
        ⟨k,by rw [H];exact hvReal j k hi⟩
    · intro hri
      obtain ⟨k,hk⟩:=(real_root_mem_roster _ hpj (v j) (hv j) (g r)).mp hri
      obtain ⟨t,l,hl⟩:=(hX r).mp hr
      have ht:(u t l).im=0:=by rw [hl];simp
      have ht':(u t l).re=r:=by rw [hl];simp
      have H:=hg t l ht
      rw [ht'] at H
      have hV:v j k=v t l:=by rw [hk,H];exact (hvReal t l ht).symm
      have hU: u j k=u t l:=(hE j t k l).mpr hV
      exact (real_root_mem_roster _ hpi (u j) (hu j) r).mpr ⟨k,hU.trans hl⟩

theorem actual_cad_ordered_root_transport_local {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (C:Set (Ambient n))(hC:∀x∈C,∀y∈C,CADSameProjectionZeroPattern (D:=D) F x y)
    (x:C)(ε:ℝ)(hε:0<ε):
    ∀ᶠy:C in 𝓝 x,CADOrderedRootTransport (D:=D) F x.val y.val ε:=by
  filter_upwards [actual_cad_joint_real_root_matching_arbitrarily_close F hF C hC x ε hε] with y hy
  exact orderedRootTransport_of_joint_matching F hF _ _ (hC x.val x.property y.val y.property) ε hy

end
end R604
