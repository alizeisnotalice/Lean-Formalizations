module
public import R532.ActualWWUniformFamily
public import R532.ActualWWUniformDyadic

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def wwBranchAt {M N:ℕ}(g:wwBranchProfile M N)(k:ℕ):ℕ:=
  if h:k<N then (g ⟨k,h⟩).val else 0

def wwLeafProduct {M N:ℕ}(g:wwBranchProfile M N)(k:ℕ):ℕ:=
  ∏ l∈Finset.range k,2^(wwBranchAt g l)

theorem wwLeafProduct_pos {M N:ℕ}(g:wwBranchProfile M N)(k:ℕ):0<wwLeafProduct g k:=by
  unfold wwLeafProduct
  exact Finset.prod_pos (fun _ _=>by positivity)

theorem wwProfileLeafCard {M N:ℕ}{S:Finset ℕ}{g:wwBranchProfile M N}(hReg:wwHasProfile M N S g):
    ∀ k≤N,∀p∈wwNodeSet M S k,(S.filter (fun i=>i/M^k=p)).card=wwLeafProduct g k:=by
  intro k
  induction k with
  | zero=>
    intro hk p hp
    rw [wwNodeSet_zero] at hp
    have he:S.filter (fun i=>i/M^0=p)={p}:=by
      ext i
      simp only [pow_zero,Nat.div_one,Finset.mem_filter,Finset.mem_singleton]
      exact ⟨fun h=>h.2,fun h=>⟨h.symm ▸ hp,h⟩⟩
    rw [he,Finset.card_singleton]
    simp [wwLeafProduct]
  | succ k ih=>
    intro hk p hp
    have hK:k<N:=by omega
    let a:=wwLeafProduct g k
    let b:=2^(g ⟨k,hK⟩).val
    let R:=S.filter (fun i=>i/M^(k+1)=p)
    let J:=(wwNodeSet M S k).filter (fun j=>j/M=p)
    let f(i:ℕ):ℕ:=i/M^k
    have hIm:R.image f=J:=by
      ext j
      constructor
      · intro hj
        obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
        obtain ⟨hiS,hiP⟩:=Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hiS,by rw [←wwNode_parent_eq];exact hiP⟩
      · intro hj
        obtain ⟨hjS,hjP⟩:=Finset.mem_filter.mp hj
        obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hjS
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,by rw [wwNode_parent_eq,he];exact hjP⟩,he⟩
    have hFib(j:ℕ)(hj:j∈J):(R.filter (fun i=>f i=j)).card=a:=by
      obtain ⟨hjS,hjP⟩:=Finset.mem_filter.mp hj
      have he:R.filter (fun i=>f i=j)=S.filter (fun i=>f i=j):=by
        ext i
        simp only [R,Finset.mem_filter]
        constructor
        · rintro ⟨⟨hi,_⟩,hij⟩;exact ⟨hi,hij⟩
        · rintro ⟨hi,hij⟩
          exact ⟨⟨hi,by rw [wwNode_parent_eq];change f i/M=p;rw [hij];exact hjP⟩,hij⟩
      rw [he];exact ih (by omega) j hjS
    change R.card=_
    have hJ:J.card=b:=hReg ⟨k,hK⟩ p hp
    rw [Finset.card_eq_sum_card_image f R,hIm,Finset.sum_const_nat hFib,hJ,Nat.mul_comm]
    change wwLeafProduct g k*2^(g ⟨k,hK⟩).val=wwLeafProduct g (k+1)
    unfold wwLeafProduct
    rw [Finset.prod_range_succ,wwBranchAt,dif_pos hK]

/-- Actual physical dyadic grid family, simultaneously refined to
the same exact nonempty-square leaf counts at every coarser level.
The arbitrary small loss exponent concerns the total actual points
across the retained family, which is the quantitative uniformization
input rather than a hypothetical common branching function. -/
theorem ww_uniform_planar_family {I:Type*}[DecidableEq I]{ε:ℝ}(hε:0<ε):
    ∃M₀:ℕ,∀m:ℕ,M₀≤4^m→∀N:ℕ,∀J:Finset I,∀S:I→Finset ℕ,∀z:I→ℕ→ℝ×ℝ,
      (∀a∈J,∀i∈S a,i<4^(m*N)∧z a i∈cfjlzGridCell (m*N) i)→
      ∃J'⊆J,∃T:I→Finset ℕ,∃g:wwBranchProfile (4^m) N,
      (∀a∈J',T a⊆S a)∧
      (∑ a∈J,((S a).card:ℝ))≤(cfjlzGridSide (m*N))^(-ε)*(∑ a∈J',((T a).card:ℝ))∧
      ∀a∈J',∀k≤N,∀p<4^(m*(N-k)),
        ((T a).filter (fun i=>z a i∈cfjlzGridCell (m*(N-k)) p)).card=0∨
        ((T a).filter (fun i=>z a i∈cfjlzGridCell (m*(N-k)) p)).card=wwLeafProduct g k:=by
  obtain ⟨M₀,hM₀,hUniform⟩:=ww_uniform_family_subpower (I:=I) (show 0<ε/2 by positivity)
  refine ⟨M₀,?_⟩
  intro m hm N J S z hz
  obtain ⟨J',hJ',T,g,hReg,hMass⟩:=hUniform (4^m) hm N J S
  rw [ww_dyadic_loss_identity] at hMass
  refine ⟨J',hJ',T,g,fun a ha=>(hReg a ha).1,hMass,?_⟩
  intro a ha k hk p hp
  have he:(T a).filter (fun i=>z a i∈cfjlzGridCell (m*(N-k)) p)=
      (T a).filter (fun i=>i/(4^m)^k=p):=by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · intro h
      have hZ:=hz a (hJ' ha) i ((hReg a ha).1 h.1)
      exact ⟨h.1,(ww_dyadicPhysical_ancestor_iff hk hZ.1 hp hZ.2).1 h.2⟩
    · intro h
      have hZ:=hz a (hJ' ha) i ((hReg a ha).1 h.1)
      exact ⟨h.1,(ww_dyadicPhysical_ancestor_iff hk hZ.1 hp hZ.2).2 h.2⟩
  rw [he]
  by_cases h:p∈wwNodeSet (4^m) (T a) k
  · exact Or.inr (wwProfileLeafCard (hReg a ha).2 k hk p h)
  · left
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact h (Finset.mem_image.mpr ⟨i,(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩)

end
end R532
