module
public import R532.ActualWWUniformTreeDyadic
public import R532.ActualWWUniformSubpower

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

abbrev wwBranchProfile (M N:ℕ):Type:=Fin N→Fin (Nat.log 2 M+1)

def wwHasProfile (M N:ℕ)(S:Finset ℕ)(g:wwBranchProfile M N):Prop:=
  ∀ k:Fin N,∀p∈wwNodeSet M S (k+1),
    ((wwNodeSet M S k).filter (fun i=>i/M=p)).card=2^(g k).val

theorem wwRegularDyadic_hasProfile {M N:ℕ}{S:Finset ℕ}(h:wwRegularDyadicTree M N S):
    ∃g:wwBranchProfile M N,wwHasProfile M N S g:=by
  let n(k:Fin N):ℕ:=(h k k.isLt).choose
  have hn(k:Fin N):n k≤Nat.log 2 M:=(h k k.isLt).choose_spec.1
  let g:wwBranchProfile M N:=fun k=>⟨n k,Nat.lt_succ_of_le (hn k)⟩
  exact ⟨g,fun k p hp=>(h k k.isLt).choose_spec.2 p hp⟩

theorem wwBranchProfile_card (M N:ℕ):Fintype.card (wwBranchProfile M N)=(Nat.log 2 M+1)^N:=by
  simp [wwBranchProfile,Fintype.card_fun]

/-- Uniformization simultaneously across all members of a genuine finite
family, retaining one common dyadic branching profile. The loss is only
the square of the logarithmic branching factor at each level, with
weighted counting of the actual leaves, not an assumption of common
profile. -/
theorem ww_uniform_family_dyadic {I:Type*}[DecidableEq I]{M:ℕ}(hM:0<M)(N:ℕ)
    (J:Finset I)(S:I→Finset ℕ):
    ∃J'⊆J,∃T:I→Finset ℕ,∃g:wwBranchProfile M N,
      (∀i∈J',T i⊆S i∧wwHasProfile M N (T i) g)∧
      (∑ i∈J,(S i).card)≤(2*(Nat.log 2 M+1)^2)^N*(∑ i∈J',(T i).card):=by
  choose T hT hReg hMass using (fun i:I=>ww_uniform_tree_dyadic hM N (S i))
  choose g hg using (fun i:I=>wwRegularDyadic_hasProfile (hReg i))
  let W:Finset (wwBranchProfile M N):=Finset.univ
  let w(p:wwBranchProfile M N):ℕ:=∑ i∈J.filter (fun i=>g i=p),(T i).card
  have hW:W.Nonempty:=Finset.univ_nonempty
  have hSum:(∑ i∈J,(T i).card)=∑ p∈W,w p:=
    (Finset.sum_fiberwise_of_maps_to (fun i hi=>Finset.mem_univ (g i)) (fun i=>(T i).card)).symm
  obtain ⟨p,hp,hP⟩:=ww_weighted_pigeonhole W hW w
  let J':=J.filter (fun i=>g i=p)
  have hCard:W.card=(Nat.log 2 M+1)^N:=by unfold W;rw [Finset.card_univ,wwBranchProfile_card]
  have hFirst:(∑ i∈J,(S i).card)≤(2*(Nat.log 2 M+1))^N*(∑ i∈J,(T i).card):=by
    calc
      _≤∑ i∈J,(2*(Nat.log 2 M+1))^N*(T i).card:=Finset.sum_le_sum (fun i hi=>hMass i)
      _=_:=by rw [Finset.mul_sum]
  rw [←hSum,hCard] at hP
  refine ⟨J',Finset.filter_subset _ _,T,p,?_,?_⟩
  · intro i hi
    obtain ⟨hiJ,hig⟩:=Finset.mem_filter.mp hi
    exact ⟨hT i,hig ▸ hg i⟩
  · have H:=hFirst.trans (Nat.mul_le_mul_left ((2*(Nat.log 2 M+1))^N) hP)
    change _≤(2*(Nat.log 2 M+1))^N*((Nat.log 2 M+1)^N*(∑ i∈J',(T i).card)) at H
    convert H using 1
    rw [←mul_assoc,←mul_pow]
    congr 2
    ring

theorem ww_uniform_family_subpower {I:Type*}[DecidableEq I]{ε:ℝ}(hε:0<ε):
    ∃M₀:ℕ,1≤M₀∧∀M≥M₀,∀N:ℕ,∀J:Finset I,∀S:I→Finset ℕ,
      ∃J'⊆J,∃T:I→Finset ℕ,∃g:wwBranchProfile M N,
        (∀i∈J',T i⊆S i∧wwHasProfile M N (T i) g)∧
        (∑ i∈J,((S i).card:ℝ))≤(M:ℝ)^(ε*(N:ℝ))*(∑ i∈J',((T i).card:ℝ)):=by
  obtain ⟨M₀,hM₀,hSub⟩:=ww_uniform_branching_subpower (show 0<ε/2 by positivity)
  refine ⟨M₀,hM₀,?_⟩
  intro M hM N J S
  have hMpos:0<M:=by omega
  obtain ⟨J',hJ',T,g,hT,hLoss⟩:=ww_uniform_family_dyadic hMpos N J S
  refine ⟨J',hJ',T,g,hT,?_⟩
  have H:(∑ i∈J,((S i).card:ℝ))≤(2*((Nat.log 2 M:ℝ)+1)^2)^N*(∑ i∈J',((T i).card:ℝ)):=by exact_mod_cast hLoss
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _=>by positivity))
  rw [Real.rpow_mul_natCast (by positivity)]
  apply pow_le_pow_left₀ (by positivity)
  have hK:0≤(Nat.log 2 M:ℝ)+1:=by positivity
  have hB:=hSub M hM
  rw [show (M:ℝ)^ε=((M:ℝ)^(ε/2))^2 by rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)];congr 1;ring]
  have hP:=mul_le_mul hB hB (show 0≤2*((Nat.log 2 M:ℝ)+1) by positivity)
    (Real.rpow_nonneg (by positivity : 0≤(M:ℝ)) _)
  nlinarith only [hP,sq_nonneg ((Nat.log 2 M:ℝ)+1)]

end
end R532
