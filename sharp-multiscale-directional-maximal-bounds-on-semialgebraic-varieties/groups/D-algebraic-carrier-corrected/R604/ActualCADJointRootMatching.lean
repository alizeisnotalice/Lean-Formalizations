module
public import R604.ActualCADRootMatchingSeparation

@[expose] public section
namespace R604
open Polynomial Set Filter
open scoped Classical Topology
noncomputable section

abbrev CADNonzeroDerivative {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(x:Ambient n):=
  {i:CADDerivativeIndex s D //
    parameterPolynomialSpecialize (cadProjectedDerivative F i) x≠0}

def cadJointRootUnion {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(x:Ambient n):Finset ℂ :=
  Finset.univ.biUnion fun i:CADDerivativeIndex s D=>
    (cadSpecializedComplexPolynomial F i x).roots.toFinset

def CADJointRootMatching {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(x y:Ambient n)(ε:ℝ):Prop :=
  ∃u v:(i:CADNonzeroDerivative (D:=D) F x)→
      Fin ((cadSpecializedComplexPolynomial F i.val x).natDegree)→ℂ,
    (∀i,ComplexRootRoster (cadSpecializedComplexPolynomial F i.val x) (u i))∧
    (∀i,ComplexRootRoster (cadSpecializedComplexPolynomial F i.val y) (v i))∧
    (∀i k,dist (u i k) (v i k)<ε)∧
    ∀i j k l,u i k=u j l↔v i k=v j l

/-- Actual local root-equality arrangement for all nonzero derivative
fibers on the projection region. All repeated roots and all cross-polynomial
coincidences are preserved. Zero fibers are excluded by actual evaluation
rather than an extra genericity assumption. -/
theorem actual_cad_joint_root_matching {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (C:Set (Ambient n))(hC:∀x∈C,∀y∈C,CADSameProjectionZeroPattern (D:=D) F x y)
    (x:C)(ε:ℝ)(hε:0<ε)
    (hSep:∀z∈cadJointRootUnion (D:=D) F x.val,
      ∀w∈cadJointRootUnion (D:=D) F x.val,z≠w→2*ε<dist z w):
    ∀ᶠy:C in 𝓝 x,CADJointRootMatching (D:=D) F x.val y.val ε:=by
  let I:=CADNonzeroDerivative (D:=D) F x.val
  have H:∀i:I,∀ᶠy:C in 𝓝 x,ComplexRootMatching
    (d:=(cadSpecializedComplexPolynomial F i.val x.val).natDegree)
    (cadSpecializedComplexPolynomial F i.val x.val)
    (cadSpecializedComplexPolynomial F i.val y.val) ε:=
    fun i=>cadRootMatching_on_projection_region F hF C hC i.val x i.property ε hε
  filter_upwards [Filter.eventually_all.mpr H] with y hy
  unfold ComplexRootMatching at hy
  choose u v hu hv hdist using hy
  refine ⟨u,v,hu,hv,hdist,?_⟩
  intro i j
  have hxy:=hC x.val x.property y.val y.property
  have hxi : cadSpecializedComplexPolynomial F i.val x.val≠0:=fun H=>
    i.property ((cadSpecializedComplexPolynomial_zero_iff F i.val x.val).mp H)
  have hxj : cadSpecializedComplexPolynomial F j.val x.val≠0:=fun H=>
    j.property ((cadSpecializedComplexPolynomial_zero_iff F j.val x.val).mp H)
  have hyi : cadSpecializedComplexPolynomial F i.val y.val≠0:=fun H=>
    i.property ((cadProjectedDerivative_degree_constancy F hF hxy i.val).1.mpr
      ((cadSpecializedComplexPolynomial_zero_iff F i.val y.val).mp H))
  have hyj : cadSpecializedComplexPolynomial F j.val y.val≠0:=fun H=>
    j.property ((cadProjectedDerivative_degree_constancy F hF hxy j.val).1.mpr
      ((cadSpecializedComplexPolynomial_zero_iff F j.val y.val).mp H))
  have Hui : (cadSpecializedComplexPolynomial F i.val x.val).roots=rosterMultiset (u i):=
    complexRootRoster_roots (hu i) hxi
  have Hvj : (cadSpecializedComplexPolynomial F j.val y.val).roots=rosterMultiset (v j):=
    complexRootRoster_roots (hv j) hyj
  have Huj : (cadSpecializedComplexPolynomial F j.val x.val).roots=rosterMultiset (u j):=
    complexRootRoster_roots (hu j) hxj
  have Hvi : (cadSpecializedComplexPolynomial F i.val y.val).roots=rosterMultiset (v i):=
    complexRootRoster_roots (hv i) hyi
  have hiMem:∀k,u i k∈cadJointRootUnion (D:=D) F x.val:=by
    intro k
    apply Finset.mem_biUnion.mpr
    refine ⟨i.val,Finset.mem_univ _,?_⟩
    rw [Hui,Multiset.mem_toFinset,rosterMultiset_mem]
    exact ⟨k,rfl⟩
  have hjMem:∀k,u j k∈cadJointRootUnion (D:=D) F x.val:=by
    intro k
    apply Finset.mem_biUnion.mpr
    refine ⟨j.val,Finset.mem_univ _,?_⟩
    rw [Huj,Multiset.mem_toFinset,rosterMultiset_mem]
    exact ⟨k,rfl⟩
  have hDi:=cadComplexRoot_distinctCard_constancy F hF hxy i.val
  have hDj:=cadComplexRoot_distinctCard_constancy F hF hxy j.val
  have hI:=cadComplexRoot_interCard_constancy F hF hxy i.val j.val i.property j.property
  rw [Hui,Hvi] at hDi
  rw [Huj,Hvj] at hDj
  rw [Hui,Hvi,Huj,Hvj] at hI
  exact (separated_roster_cross_equality (u i) (v i) (u j) (v j)
    (cadJointRootUnion (D:=D) F x.val) ε hiMem hjMem hSep (hdist i) (hdist j)
    hDi hDj hI).2.2

end
end R604
