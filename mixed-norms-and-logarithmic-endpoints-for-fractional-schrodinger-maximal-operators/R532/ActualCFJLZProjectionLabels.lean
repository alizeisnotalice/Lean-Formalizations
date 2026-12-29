module
public import R532.ActualCFJLZProjectionOverlap

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem projectionLabel_image_finite (v:ℝ){S r R:ℝ}(hS:0<S)(hr:0<r)(hR:0 ≤ R)
    (E:Set Plane)(hBound:∀z∈E,|z.1| ≤ R ∧ |z.2| ≤ R):
    (projectionLabel v S r '' E).Finite :=by
  let W:=S^2*r
  let w:=S*r
  let u:=R+|v| *R
  have hW:0<W:=mul_pos (sq_pos_of_pos hS) hr
  have hw:0<w:=mul_pos hS hr
  let K:Finset ℤ:=Finset.Icc (axisKey 0 W (-R)) (axisKey 0 W R)
  let N:Finset ℤ:=Finset.Icc (axisKey 0 w (-u)) (axisKey 0 w u)
  have hSub:projectionLabel v S r '' E⊆↑((K×ˢK)×ˢN) :=by
    rintro p ⟨z,hz,rfl⟩
    have H:=hBound z hz
    have h1:=abs_le.mp H.1
    have h2:=abs_le.mp H.2
    have h3:|z.1+v*z.2| ≤ u:=by
      apply (abs_add_le _ _).trans
      unfold u
      rw [abs_mul]
      exact add_le_add H.1 (mul_le_mul_of_nonneg_left H.2 (abs_nonneg _))
    have h3':=abs_le.mp h3
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨axisKey_mono _ hW h1.1,axisKey_mono _ hW h1.2⟩,
      Finset.mem_Icc.mpr ⟨axisKey_mono _ hW h2.1,axisKey_mono _ hW h2.2⟩⟩,
      Finset.mem_Icc.mpr ⟨axisKey_mono _ hw h3'.1,axisKey_mono _ hw h3'.2⟩⟩
  exact ((K×ˢK)×ˢN).finite_toSet.subset hSub

theorem halfOpenSquare_abs_bound (o:Plane){K:ℝ}(hK:0 ≤ K):
    ∀z∈halfOpenSquare o K, |z.1| ≤ |o.1|+|o.2|+K ∧ |z.2| ≤ |o.1|+|o.2|+K :=by
  intro z hz
  have h1:|z.1-o.1| ≤ K:=abs_le.mpr ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
  have h2:|z.2-o.2| ≤ K:=abs_le.mpr ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩
  constructor
  · calc
      _=|(z.1-o.1)+o.1|:=by ring_nf
      _ ≤ |z.1-o.1|+|o.1|:=abs_add_le _ _
      _ ≤ _:=by linarith [abs_nonneg o.2]
  · calc
      _=|(z.2-o.2)+o.2|:=by ring_nf
      _ ≤ |z.2-o.2|+|o.2|:=abs_add_le _ _
      _ ≤ _:=by linarith [abs_nonneg o.1]

def projectionBadPoint (ν:Measure Plane)(v S r B:ℝ)(E:Set Plane):Set Plane :=
  E∩{z|B<ν.real (projectionBox v S r z)}

def projectionBadLabels (ν:Measure Plane)(v:ℝ){S r B R:ℝ}(hS:0<S)(hr:0<r)(hR:0 ≤ R)
    (E:Set Plane)(hBound:∀z∈E,|z.1| ≤ R ∧ |z.2| ≤ R):Finset ProjectionLabel :=
  (projectionLabel_image_finite v hS hr hR (projectionBadPoint ν v S r B E)
    (fun z hz=>hBound z hz.1)).toFinset

theorem projectionBadLabels_mem (ν:Measure Plane)(v:ℝ){S r B R:ℝ}(hS:0<S)(hr:0<r)(hR:0 ≤ R)
    (E:Set Plane)(hBound:∀z∈E,|z.1| ≤ R ∧ |z.2| ≤ R)(l:ProjectionLabel):
    l∈projectionBadLabels ν v (B:=B) hS hr hR E hBound ↔
      ∃z∈E,B<ν.real (projectionBox v S r z) ∧ projectionLabel v S r z=l :=by
  simp only [projectionBadLabels,Set.Finite.mem_toFinset,projectionBadPoint,Set.mem_image,Set.mem_inter_iff,Set.mem_ofPred_eq]
  aesop

/-- The exact total count of actual bad labels per frequency pair.
Each distinct label is assigned one actual witness, and all selected
boxes obey the proved overlap bound. -/
theorem projectionBadLabels_mass_budget (ν:Measure Plane)[IsFiniteMeasure ν]
    (v:ℝ){S r B V R:ℝ}(hS:1 ≤ S)(hr:0<r)(hB:0 ≤ B)(hV:|v| ≤ V)(hR:0 ≤ R)
    (E:Set Plane)(hBound:∀z∈E,|z.1| ≤ R∧|z.2| ≤ R)(m:ℕ)(hm:1+V ≤ m):
    B*((projectionBadLabels ν v (B:=B) (by linarith :0<S) hr hR E hBound).card:ℝ) ≤ 
      ((2*(m:ℝ)+1)^2*5)*ν.real univ :=by
  let hS0:0<S:=by linarith
  let L:=projectionBadLabels ν v (B:=B) hS0 hr hR E hBound
  have hWitness:∀l∈L,∃z∈E,B<ν.real (projectionBox v S r z) ∧ projectionLabel v S r z=l :=
    fun l hl=>(projectionBadLabels_mem ν v hS0 hr hR E hBound l).mp hl
  let z:=fun l=>if hl:l∈L then Classical.choose (hWitness l hl) else (0,0)
  have hz:∀l∈L, B<ν.real (projectionBox v S r (z l)) ∧ projectionLabel v S r (z l)=l :=by
    intro l hl
    simp only [z,dif_pos hl]
    exact (Classical.choose_spec (hWitness l hl)).2
  calc
    _=∑l∈L,B:=by change B*(L.card:ℝ)=_;simp [mul_comm]
    _ ≤ ∑l∈L,ν.real (projectionBox v S r (z l)):=Finset.sum_le_sum (fun l hl=>(hz l hl).1.le)
    _ ≤ _:=projectionBoxes_mass_sum ν v hS hr hV m hm L z (fun l hl=>(hz l hl).2)

end R532.CFJLZSelection
