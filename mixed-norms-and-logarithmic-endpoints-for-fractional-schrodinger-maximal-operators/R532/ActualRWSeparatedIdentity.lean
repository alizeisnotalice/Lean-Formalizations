module
public import R532.ActualRWSeparatedEnergy

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwTubePointWeight (v:ℤ×ℤ→ℝ)(δ:ℝ)(t p:ℤ×ℤ):ℝ:=
  if rwClosedSixIncidence δ δ p t then v p else 0

def rwTubeCoarseMass (P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(δ:ℝ)(S:ℕ)(t q:ℤ×ℤ):ℝ:=
  rwWeightedParentMass P (rwTubePointWeight v δ t) S q

def rwRichCoarseCells (P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(δ:ℝ)(S:ℕ)(b:ℝ)(t:ℤ×ℤ):Finset (ℤ×ℤ):=
  (P.image (rwParent S)).filter (fun q=>b≤rwTubeCoarseMass P v δ S t q)

theorem rwTubeCoarseMass_nonneg (P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(δ:ℝ)(S:ℕ)(t q:ℤ×ℤ)
    (hv:∀p∈P,0≤v p):0≤rwTubeCoarseMass P v δ S t q:=by
  unfold rwTubeCoarseMass rwWeightedParentMass
  exact Finset.sum_nonneg (fun p hp=>by
    unfold rwTubePointWeight
    split_ifs with h
    · exact hv p (Finset.mem_filter.mp hp).1
    · exact le_rfl)

theorem rwSeparate_fiber_sum {X Y:Type*}[DecidableEq X][DecidableEq Y]
    (P:Finset X)(f:X→Y)(w:X→ℝ):
    (∑p∈P,w p*∑q∈P.filter (fun q=>f q≠f p),w q)=
      ∑a∈P.image f,(∑p∈P.filter (fun p=>f p=a),w p)*
        ∑b∈(P.image f).filter (fun b=>b≠a),∑q∈P.filter (fun q=>f q=b),w q:=by
  have H(p:X):(∑q∈P.filter (fun q=>f q≠f p),w q)=
      ∑b∈(P.image f).filter (fun b=>b≠f p),∑q∈P.filter (fun q=>f q=b),w q:=by
    let U:=P.filter (fun q=>f q≠f p)
    let V:=(P.image f).filter (fun b=>b≠f p)
    have hMap:∀q∈U,f q∈V:=fun q hq=>Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hq).1,(Finset.mem_filter.mp hq).2⟩
    change (∑q∈U,w q)=_
    rw [←Finset.sum_fiberwise_of_maps_to hMap]
    apply Finset.sum_congr rfl
    intro b hb
    have he:U.filter (fun q=>f q=b)=P.filter (fun q=>f q=b):=by
      ext q
      simp only [U,Finset.mem_filter]
      exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.symm ▸ (Finset.mem_filter.mp hb).2⟩,h.2⟩⟩
    rw [he]
  simp_rw [H]
  rw [←Finset.sum_fiberwise_of_maps_to (s:=P) (t:=P.image f) (g:=f) (fun p hp=>Finset.mem_image_of_mem _ hp)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [(Finset.mem_filter.mp hp).2]

theorem rwSeparatedEnergy_eq (P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(δ:ℝ)(S:ℕ):
    rwSeparatedPairEnergy P T v δ S=
      ∑t∈T,∑a∈P.image (rwParent S),rwTubeCoarseMass P v δ S t a*
        (∑b∈(P.image (rwParent S)).filter (fun b=>b≠a),rwTubeCoarseMass P v δ S t b):=by
  let w(t p:ℤ×ℤ):ℝ:=rwTubePointWeight v δ t p
  have he(p q:ℤ×ℤ):v p*(v q*((rwClosedCommonTubes T δ p q).card:ℝ))=
      ∑t∈T,w t p*w t q:=by
    unfold rwClosedCommonTubes
    simp_rw [Finset.card_eq_sum_ones,Nat.cast_sum,Nat.cast_one,Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    unfold w rwTubePointWeight
    by_cases h₁:rwClosedSixIncidence δ δ p t <;> by_cases h₂:rwClosedSixIncidence δ δ q t <;> simp [h₁,h₂]
  unfold rwSeparatedPairEnergy
  simp_rw [Finset.mul_sum,he]
  calc
    _=∑p∈P,∑t∈T,∑q∈P.filter (fun q=>rwParent S q≠rwParent S p),w t p*w t q:=
      Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
    _=∑t∈T,∑p∈P,∑q∈P.filter (fun q=>rwParent S q≠rwParent S p),w t p*w t q:=Finset.sum_comm
    _=_:=by
      apply Finset.sum_congr rfl
      intro t ht
      simp only [←Finset.mul_sum]
      exact rwSeparate_fiber_sum P (rwParent S) (w t)

theorem rwSeparatedEnergy_rich_lower (P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(δ:ℝ)(S:ℕ)(b:ℝ)
    (hb:0≤b)(hv:∀p∈P,0≤v p)
    (ha:∀t∈T,2≤(rwRichCoarseCells P v δ S b t).card):
    b^2/2*∑t∈T,(rwRichCoarseCells P v δ S b t).card^2≤rwSeparatedPairEnergy P T v δ S:=by
  rw [rwSeparatedEnergy_eq,Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  let Q:=P.image (rwParent S)
  let V:=rwRichCoarseCells P v δ S b t
  let m:=rwTubeCoarseMass P v δ S t
  have hV:V⊆Q:=Finset.filter_subset _ _
  have hm:∀q:ℤ×ℤ,0 ≤ m q:=fun q=>rwTubeCoarseMass_nonneg P v δ S t q hv
  have hB:∀q∈V,b ≤ m q:=fun q hq=>(Finset.mem_filter.mp hq).2
  have hSub(a:ℤ×ℤ):V.erase a⊆Q.filter (fun q=>q≠a):=by
    intro q hq
    exact Finset.mem_filter.mpr ⟨hV (Finset.mem_erase.mp hq).2,(Finset.mem_erase.mp hq).1⟩
  have hSum(a:ℤ×ℤ)(ha:a∈V):(V.card-1:ℕ)*(b:ℝ)≤
      ∑q∈Q.filter (fun q=>q≠a),m q:=by
    rw [←Finset.card_erase_of_mem ha]
    calc
      _=∑q∈V.erase a,b:=by simp [nsmul_eq_mul]
      _≤∑q∈V.erase a,m q:=Finset.sum_le_sum (fun q hq=>hB q (Finset.mem_erase.mp hq).2)
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (hSub a) (fun q _ _=>hm q)
  have hA:2≤V.card:=ha t ht
  have hA':2≤(V.card:ℝ):=by exact_mod_cast hA
  have hK:(V.card-1:ℕ)=V.card-1:=rfl
  have hCount:(V.card:ℝ)-1=((V.card-1:ℕ):ℝ):=by rw [Nat.cast_sub (by omega)];norm_num
  calc
    _≤(V.card:ℝ)*b*(((V.card-1:ℕ):ℝ)*b):=by
      simp only [Nat.cast_pow]
      change b^2/2*(V.card:ℝ)^2≤_
      rw [←hCount]
      have HH:=mul_nonneg (show 0≤(V.card:ℝ)-2 by linarith) (show 0≤(V.card:ℝ)*b^2 by positivity)
      nlinarith only [HH]
    _=∑a∈V,b*(((V.card-1:ℕ):ℝ)*b):=by simp [nsmul_eq_mul,mul_assoc]
    _≤∑a∈V,m a*(∑q∈Q.filter (fun q=>q≠a),m q):=Finset.sum_le_sum (fun a ha=>
      mul_le_mul (hB a ha) (hSum a ha) (by positivity) (hm a))
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hV (fun a _ _=>mul_nonneg (hm a)
      (Finset.sum_nonneg (fun q _=>hm q)))

end
end R532
