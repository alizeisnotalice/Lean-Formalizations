module
public import R532.OS29.BranchFiniteIntervals
public import Mathlib.MeasureTheory.Covering.OneDim

@[expose] public section
namespace R532.OS29
open Set Filter Finset MeasureTheory Metric
open scoped Classical Topology ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def contactInterior (f:ℝ→ℝ)(s:ℝ)(E:Set ℝ):Set ℝ:=
  {x|x∈futureContact (branchExcess f s) ∧ x∈Ioo (0:ℝ) 1 ∧ x∉E ∧ DifferentiableAt ℝ f x}

theorem contact_interior_measure {f:ℝ→ℝ}{s:ℝ}(hLip:LipschitzWith 2 f)
    (S:Finset (excursionFamily (branchExcess f s))):
    volume (contactInterior f s (⋃p∈S,Icc p.val.1 p.val.2)) =
      volume (futureContact (branchExcess f s)):=by
  let E:=⋃p∈S,Icc p.val.1 p.val.2
  let X:Finset ℝ:={0,1} ∪ S.image (fun p=>p.val.1) ∪ S.image (fun p=>p.val.2)
  have hNull:volume (↑X:Set ℝ)=0:=X.finite_toSet.measure_zero volume
  have hAE:∀ᵐ x ∂(volume:Measure ℝ),x∉(↑X:Set ℝ):=ae_iff.mpr (by simpa using hNull)
  have hDiff:∀ᵐ x ∂(volume:Measure ℝ),DifferentiableAt ℝ f x:=hLip.ae_differentiableAt_real
  apply measure_congr
  filter_upwards [hAE,hDiff] with x hx hdx
  change (x∈futureContact (branchExcess f s) ∧ x∈Ioo (0:ℝ) 1 ∧ x∉E ∧ DifferentiableAt ℝ f x) ↔ x∈futureContact (branchExcess f s)
  constructor
  · exact fun h=>h.1
  · intro hc
    have hx0:x≠0:=fun h=>hx (by simp [X,h])
    have hx1:x≠1:=fun h=>hx (by simp [X,h])
    refine ⟨hc,⟨lt_of_le_of_ne hc.1.1 hx0.symm,lt_of_le_of_ne hc.1.2 hx1⟩,?_,hdx⟩
    intro hx'
    obtain ⟨q,hq,hxq⟩:=Set.mem_iUnion₂.mp hx'
    have hL:x≠q.val.1:=fun he=>hx (by dsimp [X]; exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨q,hq,he.symm⟩)))))
    have hR:x≠q.val.2:=fun he=>hx (by dsimp [X]; exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨q,hq,he.symm⟩)))
    exact Set.disjoint_left.mp q.prop.2.2.2 ⟨lt_of_le_of_ne hxq.1 hL.symm,lt_of_le_of_ne hxq.2 hR⟩ hc

/-- Finite collection of affine intervals covering as much contact
measure as desired, disjoint from prescribed already chosen excursions. -/
structure ContactAffineFamily (f:ℝ→ℝ)(s ε:ℝ)(E:Set ℝ) where
  size:ℕ
  a : Fin size→ℝ
  b : Fin size→ℝ
  u : Fin size→ℝ
  bounds:∀i,0≤a i ∧ a i<b i ∧ b i≤1
  slopes:∀i,u i∈Icc s 2
  affine:∀i,branchAffine f (a i) (b i) (u i) ε
  disjoint:Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
  avoid:∀i,Disjoint (Icc (a i) (b i)) E
  mass:(volume (contactInterior f s E)).toReal≤ε+∑i,(b i-a i)

theorem actual_contact_affine_family {f:ℝ→ℝ}{s ε:ℝ}(hLip:LipschitzWith 2 f)(hε:0<ε)
    {E:Set ℝ}(hE:IsClosed E):Nonempty (ContactAffineFamily f s ε E):=by
  let U:=Ioo (0:ℝ) 1 \ E
  let G:=contactInterior f s E
  let V:=IsUnifLocDoublingMeasure.vitaliFamily (volume:Measure ℝ) 1
  let P:=fun x:ℝ=>{J:Set ℝ|∃r>0, J=Icc (x-r) (x+r) ∧ J⊆U ∧
    ∃u∈Icc s 2,branchAffine f (x-r) (x+r) u ε}
  have hU:IsOpen U:=isOpen_Ioo.sdiff hE
  have hFine:V.FineSubfamilyOn P G:=by
    intro x hx d hd
    change x∈futureContact (branchExcess f s) ∧ x∈Ioo (0:ℝ) 1 ∧ x∉E ∧ DifferentiableAt ℝ f x at hx
    have hxU:x∈U:=⟨hx.2.1,hx.2.2.1⟩
    obtain ⟨d',hd',hd'U⟩:=Metric.isOpen_iff.mp hU x hxU
    let u:=deriv f x
    have hf:HasDerivAt f u x:=hx.2.2.2.hasDerivAt
    have hu:u∈Icc s 2:=⟨contact_derivative_lower hx.2.1 hx.1 hf,lip_derivative_upper hLip hf⟩
    obtain ⟨R,hR,hRb⟩:=deriv_affine_near hf hε
    let r:=min d (min d' R)/2
    have hr:0<r:=by dsimp [r]; positivity
    have hrD:r≤d:=by dsimp [r]; linarith [min_le_left d (min d' R)]
    have hrD':r<d':=by dsimp [r]; linarith [min_le_right d (min d' R),min_le_left d' R]
    have hrR:r<R:=by dsimp [r]; linarith [min_le_right d (min d' R),min_le_right d' R]
    refine ⟨closedBall x r,⟨?_,?_⟩,closedBall_subset_closedBall hrD⟩
    · exact IsUnifLocDoublingMeasure.closedBall_mem_vitaliFamily_of_dist_le_mul (volume:Measure ℝ) (K:=1) (by simp [hr.le]) hr
    · refine ⟨r,hr,Real.closedBall_eq_Icc,?_,u,hu,hRb r hr hrR⟩
      exact (closedBall_subset_ball hrD').trans hd'U
  let I:=hFine.index
  have hEach:∀p:I,∃r>0,hFine.covering p.val=Icc (p.val.1-r) (p.val.1+r) ∧ hFine.covering p.val⊆U ∧
      ∃u∈Icc s 2,branchAffine f (p.val.1-r) (p.val.1+r) u ε:=fun p=>hFine.covering_mem p.prop
  choose r hr hset hsub u hu ha using hEach
  have hGfinite:volume G≠⊤:=ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono (fun x hx=>hx.1.1))
  have hMass:volume G≤∑'p:I,ENNReal.ofReal ((p.val.1+r p)-(p.val.1-r p)):=by
    apply hFine.measure_le_tsum.trans_eq
    apply tsum_congr
    intro p
    rw [hset p,Real.volume_Icc]
  obtain ⟨S,hS⟩:=finite_length_approx (fun p:I=>p.val.1-r p) (fun p:I=>p.val.1+r p)
    (fun p=>by linarith [hr p]) hGfinite hMass hε
  let e:=Fintype.equivFin (↑S)
  let k:=Fintype.card (↑S)
  let v:=fun i:Fin k=>(e.symm i).val
  refine ⟨⟨k,fun i=>(v i).val.1-r (v i),fun i=>(v i).val.1+r (v i),fun i=>u (v i),?_,?_,?_,?_,?_,?_⟩⟩
  · intro i
    have hl:=hsub (v i) (show (v i).val.1-r (v i)∈hFine.covering (v i).val by rw [hset]; exact ⟨le_rfl,by linarith [hr (v i)]⟩)
    have hb:=hsub (v i) (show (v i).val.1+r (v i)∈hFine.covering (v i).val by rw [hset]; exact ⟨by linarith [hr (v i)],le_rfl⟩)
    exact ⟨hl.1.1.le,by linarith [hr (v i)],hb.1.2.le⟩
  · exact fun i=>hu (v i)
  · exact fun i=>ha (v i)
  · intro i j hij
    have hv:v i≠v j:=fun he=>hij (e.symm.injective (Subtype.ext he))
    have h:=hFine.covering_disjoint (v i).prop (v j).prop (fun he=>hv (Subtype.ext he))
    change Disjoint (hFine.covering (v i).val) (hFine.covering (v j).val) at h
    rw [hset,hset] at h
    exact h.mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  · intro i
    rw [←hset]
    exact disjoint_left.mpr fun x hx hxe=>(hsub (v i) hx).2 hxe
  · have he:(∑i:Fin k,((v i).val.1+r (v i)-((v i).val.1-r (v i))))=
      ∑p∈S,((p.val.1+r p)-(p.val.1-r p)):=by
      calc
        _ = ∑p:↑S,(p.val.val.1+r p.val-(p.val.val.1-r p.val)) :=
          (Fintype.sum_equiv e (fun p:↑S=>p.val.val.1+r p.val-(p.val.val.1-r p.val))
            (fun i=> (v i).val.1+r (v i)-((v i).val.1-r (v i))) (fun p=>by simp [v])).symm
        _ = _ := Finset.sum_coe_sort S (fun p:I=>p.val.1+r p-(p.val.1-r p))
    rw [he]
    exact hS

end
end R532.OS29
