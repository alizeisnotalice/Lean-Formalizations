module
public import R532.ActualSPAlignedScale
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem spPowDelta_refine {n m:ℕ}(h:n ≤  m):
    spPowDelta n=(2:ℝ)^(m-n)*spPowDelta m:=by
  unfold spPowDelta
  rw [show (2:ℝ)^m=(2:ℝ)^(m-n)*(2:ℝ)^n by rw [←pow_add]; congr 1;omega]
  field_simp

theorem spGrid_refinement_upper {δ Δ:ℝ}{q:ℕ}(hδ:0 < δ)(hq:0 < q)(hScale:Δ=q*δ)(X:Finset ℝ):
    spN δ X ≤ q*spN Δ X:=by
  have hΔ:0 < Δ:=by rw [hScale];positivity
  let I(z:ℤ):Finset ℤ:=(Finset.range q).image (fun r:ℕ=>z*(q:ℤ)+(r:ℤ))
  have hSub:spGrid δ X⊆(spGrid Δ X).biUnion I:=by
    intro z hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    let v:=spFloor Δ x
    have hX:=spFloor_error hΔ x
    change Δ*(v:ℝ)≤x ∧ x<Δ*((v:ℝ)+1) at hX
    have hY:=spFloor_error hδ x
    have hLo : ((v*(q:ℤ):ℤ):ℝ)  ≤  (spFloor δ x:ℝ) := by
      have H:((v*(q:ℤ):ℤ):ℝ) ≤  (x/δ) := by
        apply (le_div_iff₀ hδ).2
        rw [hScale] at hX
        push_cast
        nlinarith only [hX.1]
      exact_mod_cast (Int.le_floor.mpr (by exact_mod_cast H):v*(q:ℤ)  ≤  ⌊x/δ⌋)
    have hUp : (spFloor δ x:ℝ)  <  (((v+1)*(q:ℤ):ℤ):ℝ) := by
      have H: x/δ  <  (((v+1)*(q:ℤ):ℤ):ℝ):=by
        apply (div_lt_iff₀ hδ).2
        rw [hScale] at hX
        push_cast
        nlinarith only [hX.2]
      exact (Int.floor_le _).trans_lt H
    have hLo' : v*(q:ℤ) ≤ spFloor δ x :=by exact_mod_cast hLo
    have hUp' : spFloor δ x  <  (v+1)*(q:ℤ):=by exact_mod_cast hUp
    let r:ℤ:=spFloor δ x-v*(q:ℤ)
    have hr:0 ≤ r:=by dsimp[r];omega
    have hrq:r < q:=by dsimp[r];nlinarith only [hUp']
    have hrn:(r.toNat:ℤ)=r:=Int.toNat_of_nonneg hr
    refine Finset.mem_biUnion.mpr ⟨v,Finset.mem_image_of_mem _ hx,Finset.mem_image.mpr ⟨r.toNat,Finset.mem_range.mpr ?_,?_⟩⟩
    · exact_mod_cast (show (r.toNat:ℤ) < q by rwa [hrn])
    · rw [hrn];dsimp[r];ring
  have hI(z:ℤ):(I z).card ≤ q:=(Finset.card_image_le).trans_eq (Finset.card_range q)
  have H:(spGrid δ X).card ≤ q*(spGrid Δ X).card:=by
    apply (Finset.card_le_card hSub).trans
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑_z∈spGrid Δ X,q:=Finset.sum_le_sum (fun z _=>hI z)
      _=_:=by simp [mul_comm]
  unfold spN
  exact_mod_cast H

def spRefinedNat (q:ℕ)(A:Finset ℕ):Finset ℕ:=A.image (fun a:ℕ=>q*a)

theorem spRefinedNat_count {q:ℕ}(hq:0 < q)(A:Finset ℕ):
    (spRefinedNat q A).card=A.card:=by
  unfold spRefinedNat
  exact Finset.card_image_of_injective _ (fun _ _ h=>Nat.eq_of_mul_eq_mul_left hq h)

theorem spRefinedNat_add (q:ℕ)(A B:Finset ℕ):
    spRefinedNat q A+spRefinedNat q B=spRefinedNat q (A+B):=by
  unfold spRefinedNat
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨x+y,Finset.mem_add.mpr ⟨x,hx,y,hy,rfl⟩,by ring⟩
  · intro hz
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩:=Finset.mem_add.mp ha
    exact Finset.mem_add.mpr ⟨q*x,Finset.mem_image_of_mem _ hx,q*y,Finset.mem_image_of_mem _ hy,by ring⟩

theorem spRefinedNat_physical {δ Δ:ℝ}{q:ℕ}(hScale:Δ=q*δ)(A:Finset ℕ):
    spPhysicalGrid δ (spRefinedNat q A)=spPhysicalGrid Δ A:=by
  unfold spPhysicalGrid spRefinedNat
  rw [Finset.image_image]
  apply Finset.image_congr
  intro a ha
  simp only [Function.comp_apply,Nat.cast_mul,hScale]
  ring

theorem spRefinedNat_box {n m:ℕ}(h:n ≤ m){A:Finset ℕ}(hA:A⊆Finset.range (2^n)):
    spRefinedNat (2^(m-n)) A⊆Finset.range (2^m):=by
  intro a ha
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ha
  apply Finset.mem_range.mpr
  rw [show (2:ℕ)^m=2^(m-n)*2^n by rw [←pow_add];congr 1;omega]
  exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp (hA hx)) (by positivity)

theorem spRefinedNat_filter_count {δ Δ:ℝ}{q:ℕ}(hq:0 < q)(hScale:Δ=q*δ)(A:Finset ℕ)(x:ℕ)(r:ℝ):
    ((spRefinedNat q A).filter (fun y:ℕ=>|δ*((q*x:ℕ):ℝ)-δ*(y:ℝ)| ≤ r)).card=
    (A.filter (fun y:ℕ=>|Δ*(x:ℝ)-Δ*(y:ℝ)| ≤ r)).card:=by
  have hEq:(spRefinedNat q A).filter (fun y:ℕ=>|δ*((q*x:ℕ):ℝ)-δ*(y:ℝ)| ≤ r)=
      spRefinedNat q (A.filter (fun y:ℕ=>|Δ*(x:ℝ)-Δ*(y:ℝ)| ≤ r)):=by
    unfold spRefinedNat
    ext z
    have HH(y:ℕ):δ*((q*y:ℕ):ℝ)=Δ*y:=by push_cast;rw [hScale];ring
    constructor
    · intro hz
      obtain ⟨hzA,hzR⟩:=Finset.mem_filter.mp hz
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hzA
      rw [HH x,HH y] at hzR
      exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,hzR⟩,rfl⟩
    · intro hz
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨hyA,hyR⟩:=Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hyA,?_⟩
      rwa [HH x,HH y]
  rw [hEq,spRefinedNat_count hq]

end
end R532
