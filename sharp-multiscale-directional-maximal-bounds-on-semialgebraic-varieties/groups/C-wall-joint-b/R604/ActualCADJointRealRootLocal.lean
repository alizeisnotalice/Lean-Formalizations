module
public import R604.ActualCADRealRootMatching
public import R604.ActualRootRankTransport

@[expose] public section
namespace R604
open Polynomial Set Filter
open scoped Classical Topology
noncomputable section

def CADJointRealRootMatching {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(x y:Ambient n)(ε:ℝ):Prop :=
  ∃u v:(i:CADNonzeroDerivative (D:=D) F x)→
      Fin ((cadSpecializedComplexPolynomial F i.val x).natDegree)→ℂ,
    (∀i,ComplexRootRoster (cadSpecializedComplexPolynomial F i.val x) (u i))∧
    (∀i,ComplexRootRoster (cadSpecializedComplexPolynomial F i.val y) (v i))∧
    (∀i k,dist (u i k) (v i k)<ε)∧
    (∀i j k l,u i k=u j l↔v i k=v j l)∧
    (∀i k,(u i k).im=0↔(v i k).im=0)∧
    ∀i j k l,(u i k).im=0→(u j l).im=0→
      ((u i k).re<(u j l).re↔(v i k).re<(v j l).re)

/-- Both realness and order are locally constant under the actual simultaneous
root matching. This is the core delineability assertion for all input fibers,
with full repeated-root and cross-polynomial coincidence preservation. -/
theorem actual_cad_joint_real_root_matching {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (C:Set (Ambient n))(hC:∀x∈C,∀y∈C,CADSameProjectionZeroPattern (D:=D) F x y)
    (x:C)(ε:ℝ)(hε:0<ε)
    (hSep:∀z∈cadJointRootUnion (D:=D) F x.val,
      ∀w∈cadJointRootUnion (D:=D) F x.val,z≠w→2*ε<dist z w)
    (hIm:∀z∈cadJointRootUnion (D:=D) F x.val,z.im≠0→2*ε<abs z.im):
    ∀ᶠy:C in 𝓝 x,CADJointRealRootMatching (D:=D) F x.val y.val ε:=by
  filter_upwards [actual_cad_joint_root_matching F hF C hC x ε hε hSep] with y hy
  obtain ⟨u,v,hu,hv,hDist,hEq⟩:=hy
  let Z:=cadJointRootUnion (D:=D) F x.val
  have hxy:=hC x.val x.property y.val y.property
  have hU:∀i k,u i k∈Z:=by
    intro i k
    have hxi:cadSpecializedComplexPolynomial F i.val x.val≠0:=fun H=>
      i.property ((cadSpecializedComplexPolynomial_zero_iff F i.val x.val).mp H)
    apply Finset.mem_biUnion.mpr
    refine ⟨i.val,Finset.mem_univ _,?_⟩
    rw [complexRootRoster_roots (hu i) hxi,Multiset.mem_toFinset]
    exact (rosterMultiset_mem (u i) _).mpr ⟨k,rfl⟩
  refine ⟨u,v,hu,hv,hDist,hEq,?_,?_⟩
  · intro i
    have hqi:parameterPolynomialSpecialize (cadProjectedDerivative F i.val) y.val≠0:=
      fun H=>i.property ((cadProjectedDerivative_degree_constancy F hF hxy i.val).1.mpr H)
    exact matched_roster_realness _ hqi (u i) (v i) Z ε hε
      (hv i) (hU i) (hDist i) hSep hIm (hEq i i)
  · intro i j k l hi hj
    exact separated_real_roster_order (u i) (v i) (u j) (v j) Z ε (hU i) (hU j)
      hSep (hDist i) (hDist j) (hEq i j) k l hi hj

theorem actual_cad_joint_real_root_matching_arbitrarily_close {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (C:Set (Ambient n))(hC:∀x∈C,∀y∈C,CADSameProjectionZeroPattern (D:=D) F x y)
    (x:C)(ε:ℝ)(hε:0<ε):
    ∀ᶠy:C in 𝓝 x,CADJointRealRootMatching (D:=D) F x.val y.val ε:=by
  obtain ⟨r,hr,hs,hi⟩:=finite_complex_root_separation (cadJointRootUnion (D:=D) F x.val)
  let δ:=min r ε
  have hδ:0<δ:=lt_min hr hε
  have hδr:δ≤r:=min_le_left _ _
  have hδε:δ≤ε:=min_le_right _ _
  have hSδ:∀z∈cadJointRootUnion (D:=D) F x.val,∀w∈cadJointRootUnion (D:=D) F x.val,
    z≠w→2*δ<dist z w:=by
    intro z hz w hw hn
    exact (mul_le_mul_of_nonneg_left hδr (by norm_num)).trans_lt (hs z hz w hw hn)
  have hIδ:∀z∈cadJointRootUnion (D:=D) F x.val,z.im≠0→2*δ<abs z.im:=by
    intro z hz hn
    exact (mul_le_mul_of_nonneg_left hδr (by norm_num)).trans_lt (hi z hz hn)
  filter_upwards [actual_cad_joint_real_root_matching F hF C hC x δ hδ hSδ hIδ] with y hy
  obtain ⟨u,v,hu,hv,hD,hE,hR,hO⟩:=hy
  exact ⟨u,v,hu,hv,fun i k=>(hD i k).trans_le hδε,hE,hR,hO⟩

end
end R604
