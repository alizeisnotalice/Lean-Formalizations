module
public import R532.ActualBSGLengthThree

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

variable {G:Type*}[AddCommGroup G]

def bsgRestrictedSum (A B:Finset G)(E:G → G → Prop):Finset G:=
  ((A ×ˢ B).filter (fun p=>E p.1 p.2)).image (fun p=>p.1+p.2)

def bsgPathSums (a b:G)(p:G × G):G × (G × G):=(a+p.2,(p.1+p.2,p.1+b))

theorem bsgPathSums_injective (a b:G):Function.Injective (bsgPathSums a b):=by
  intro p q h
  apply Prod.ext
  · exact add_right_cancel (congrArg (fun z:G × (G × G)=>z.2.2) h)
  · exact add_left_cancel (congrArg Prod.fst h)

theorem bsgPathSums_value (a b:G)(p:G × G):
    (bsgPathSums a b p).1-(bsgPathSums a b p).2.1+(bsgPathSums a b p).2.2=a+b:=by
  dsimp[bsgPathSums]
  abel

theorem bsgPathSums_mem (A B U:Finset G)(E:G → G → Prop)(τ:ℝ)
    (hU:U ⊆ A){a b:G}(ha:a∈A)(hb:b∈B)
    {p:G × G}(hp:p∈bsgPaths U B E τ a b):
    bsgPathSums a b p∈bsgRestrictedSum A B E ×ˢ (bsgRestrictedSum A B E ×ˢ bsgRestrictedSum A B E):=by
  have H:=bsgPath_membership U B E τ a b p hp
  exact Finset.mem_product.mpr
    ⟨Finset.mem_image.mpr ⟨(a,p.2),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,H.2.1⟩,H.2.2.1⟩,rfl⟩,
    Finset.mem_product.mpr
    ⟨Finset.mem_image.mpr ⟨(p.1,p.2),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hU H.1,H.2.1⟩,H.2.2.2.1⟩,rfl⟩,
     Finset.mem_image.mpr ⟨(p.1,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hU H.1,hb⟩,H.2.2.2.2⟩,rfl⟩⟩⟩

/-- Actual size estimate for the unrestricted sumset of two
selected subsets, using injected path triples and their true
sum/difference values. -/
theorem bsgPathSums_bound (A B U A' B':Finset G)(E:G → G → Prop){τ:ℝ}(hτ:0 ≤ τ)
    (hU:U ⊆ A)(hA':A' ⊆ U)(hB':B' ⊆ B)
    (hBad:∀a∈A',((bsgBadDegree U B E τ a).card:ℝ) ≤ τ*(U.card:ℝ)/8)
    (hNbr:∀b∈B',τ*(U.card:ℝ)/4 ≤ ((bsgNbrA U E b).card:ℝ)):
    ((A'+B').card:ℝ)*(τ^2*(U.card:ℝ)*(B.card:ℝ)/8) ≤ ((bsgRestrictedSum A B E).card:ℝ)^3:=by
  let S:=A'+B'
  let C:=bsgRestrictedSum A B E
  have hExist:∀z∈S,∃a∈A',∃b∈B',a+b=z:=fun z hz=>Finset.mem_add.mp hz
  choose a ha b hb he using hExist
  let T:G → Finset (G × (G × G)):=fun z=>if hz:z∈S then
    (bsgPaths U B E τ (a z hz) (b z hz)).image (bsgPathSums (a z hz) (b z hz)) else ∅
  have hTC:∀z∈S,T z ⊆ C ×ˢ (C ×ˢ C):=by
    intro z hz p hp
    have H:p∈(bsgPaths U B E τ (a z hz) (b z hz)).image (bsgPathSums (a z hz) (b z hz)):=by simpa [T,hz] using hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp H
    exact bsgPathSums_mem A B U E τ hU (hU (hA' (ha z hz))) (hB' (hb z hz)) hq
  have hTvalue:∀z∈S,∀p∈T z,p.1-p.2.1+p.2.2=z:=by
    intro z hz p hp
    have H:p∈(bsgPaths U B E τ (a z hz) (b z hz)).image (bsgPathSums (a z hz) (b z hz)):=by simpa [T,hz] using hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp H
    exact (bsgPathSums_value _ _ _).trans (he z hz)
  have hDis:∀i∈S,∀j∈S,i≠j → Disjoint (T i) (T j):=by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hij ((hTvalue i hi p hp).symm.trans (hTvalue j hj p hq))
  have hCard:(S.biUnion T).card=∑z∈S,(T z).card:=Finset.card_biUnion hDis
  have hUcard:(S.biUnion T).card ≤ (C ×ˢ (C ×ˢ C)).card:=by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨z,hz,ht⟩:=Finset.mem_biUnion.mp hp
    exact hTC z hz ht
  have hTL:∀z∈S,τ^2*(U.card:ℝ)*(B.card:ℝ)/8 ≤ ((T z).card:ℝ):=by
    intro z hz
    have ht:T z=(bsgPaths U B E τ (a z hz) (b z hz)).image (bsgPathSums (a z hz) (b z hz)):=by simp [T,hz]
    rw [ht,Finset.card_image_of_injective _ (bsgPathSums_injective _ _)]
    exact bsgLengthThree_count U B E hτ _ _ (hBad _ (ha z hz)) (hNbr _ (hb z hz))
  calc
    _ = ∑_z∈S,τ^2*(U.card:ℝ)*(B.card:ℝ)/8:=by simp [S,nsmul_eq_mul]
    _  ≤  ∑z∈S,((T z).card:ℝ):=Finset.sum_le_sum hTL
    _ = ((S.biUnion T).card:ℝ):=by rw [hCard,Nat.cast_sum]
    _  ≤  ((C ×ˢ (C ×ˢ C)).card:ℝ):=by exact_mod_cast hUcard
    _ = _:=by simp [C,Finset.card_product,Nat.cast_mul];ring

/-- Genuine asymmetric restricted-sumset Balog-Szemerédi-Gowers
with explicit polynomial loss, for arbitrary abelian groups.
All sizes are actual finite cardinalities; no energy or
small-doubling conclusion is postulated. -/
theorem bsgRestrictedSum_actual (A B:Finset G)(E:G → G → Prop)
    (hA:A.Nonempty)(hB:B.Nonempty){d:ℝ}(hd:0<d)(hd1:d ≤ 1)
    (hDense:d*(A.card:ℝ)*(B.card:ℝ) ≤ bsgEdgeCount A B E):
    ∃A' B':Finset G,A' ⊆ A∧B' ⊆ B∧d^2*(A.card:ℝ)/4 ≤ (A'.card:ℝ)∧
      d^4*(B.card:ℝ)/256 ≤ (B'.card:ℝ)∧
      ((A'+B').card:ℝ)*(d^10*(A.card:ℝ)*(B.card:ℝ)/65536) ≤ ((bsgRestrictedSum A B E).card:ℝ)^3:=by
  obtain ⟨U,hU,hUc,hBad⟩:=bsgDependentChoice A B E hA hB hd hd1 hDense
  let τ:ℝ:=d^4/64
  have hτ:0<τ:=by dsimp[τ];positivity
  have hτ1:τ ≤ 1:=by dsimp[τ];have H:=pow_le_pow_left₀ hd.le hd1 4;norm_num at H;linarith
  have ha:0<(A.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr hA
  have hu:0<(U.card:ℝ):=(by positivity : 0<d^2*(A.card:ℝ)/2).trans_le hUc
  have hUne:U.Nonempty:=Finset.card_pos.mp (by exact_mod_cast hu)
  obtain ⟨A',B',hAs,hBs,hAl,hBl,hAdeg,hBdeg⟩:=bsgGoodSubsets U B E hUne hB hτ hτ1 hBad
  have hAlo:d^2*(A.card:ℝ)/4 ≤ (A'.card:ℝ):=by linarith only [hUc,hAl]
  have hBlo:d^4*(B.card:ℝ)/256 ≤ (B'.card:ℝ):=by dsimp[τ] at hBl;linarith only [hBl]
  have hSum:=bsgPathSums_bound A B U A' B' E hτ.le hU hAs hBs hAdeg hBdeg
  have H:d^10*(A.card:ℝ)*(B.card:ℝ)/65536 ≤ τ^2*(U.card:ℝ)*(B.card:ℝ)/8:=by
    have H:=mul_le_mul_of_nonneg_left hUc (show 0 ≤ τ^2*(B.card:ℝ)/8 by positivity)
    dsimp[τ] at H ⊢
    nlinarith only [H]
  exact ⟨A',B',hAs.trans hU,hBs,hAlo,hBlo,
    (mul_le_mul_of_nonneg_left H (by positivity)).trans hSum⟩

end
end R532
