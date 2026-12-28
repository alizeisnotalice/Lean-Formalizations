module
public import R552.ActualConformalRectangleEnergy
public import Mathlib.MeasureTheory.Measure.Real
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set MeasureTheory Filter Topology
open scoped ENNReal BigOperators

/-- A finite, genuine conformal-area comparison. Each source cut rectangle is a
compact rectangle inside the uniform channel model. Its image is expressed in
actual normalized inverse coordinates; overlaps along cut sides may be null. -/
theorem actual_capacity_cut_finite {I : Type*} [Fintype I]
    (a b c d s Dk : I→ℝ) (H D eps : ℝ) (g g' : I→ℂ→ℂ)
    (hab : ∀ i,a i≤b i) (hcd : ∀ i,c i≤d i) (hs : ∀ i,0≤s i)
    (hDer : ∀ i z,z∈complexRectangle (a i) (b i) (c i) (d i) → HasDerivAt (g i) (g' i z) z)
    (hCont : ∀ i,ContinuousOn (g' i) (complexRectangle (a i) (b i) (c i) (d i)))
    (hInj : ∀ i,InjOn (g i) (complexRectangle (a i) (b i) (c i) (d i)))
    (hDiff : ∀ i x,x∈Icc (a i) (b i) →
      H+D-2*eps≤(g i ((x:ℂ)+(d i:ℝ)*Complex.I)).im-(g i ((x:ℂ)+(c i:ℝ)*Complex.I)).im)
    (hHeight : ∀ i,s i*(d i-c i)≤H+Dk i+eps)
    (hDisj : Pairwise (fun i j=>AEDisjoint volume
      (g i '' complexRectangle (a i) (b i) (c i) (d i)) (g j '' complexRectangle (a j) (b j) (c j) (d j))))
    (hImage : ∀ i,g i '' complexRectangle (a i) (b i) (c i) (d i) ⊆
      complexRectangle 0 (∑ i,(b i-a i)*s i) 0 (H+D+eps))
    (hH : 0≤H+D+eps) :
    (∑ i,(b i-a i)*s i)*D≤(∑ i,(b i-a i)*s i*Dk i)+6*eps*(∑ i,(b i-a i)*s i) := by
  classical
  let l (i : I) := (b i-a i)*s i
  let T := ∑ i,l i
  let S (i : I) := complexRectangle (a i) (b i) (c i) (d i)
  let A (i : I) := g i '' S i
  let B := complexRectangle 0 T 0 (H+D+eps)
  have hL : ∀ i,0≤l i := fun i=>mul_nonneg (sub_nonneg.mpr (hab i)) (hs i)
  have hT : 0≤T := Finset.sum_nonneg fun i _=>hL i
  have hBfin : volume B≠∞ := (complexRectangle_compact 0 T 0 _).measure_ne_top
  have hAf (i : I) : volume (A i)≠∞ := measure_ne_top_of_subset (hImage i) hBfin
  have hAm (i : I) : MeasurableSet (A i) := by
    have hC : ContinuousOn (g i) (S i) := fun z hz=>(hDer i z hz).continuousAt.continuousWithinAt
    exact ((complexRectangle_compact (a i) (b i) (c i) (d i)).image_of_continuousOn hC).measurableSet
  have hUnion : (⋃ i : I,A i)⊆B := iUnion_subset fun i=>hImage i
  have hUnion' : (⋃ i∈(Finset.univ:Finset I),A i)⊆B := by simpa using hUnion
  have hSum : ∑ i,volume.real (A i)≤T*(H+D+eps) := by
    rw [←measureReal_biUnion_finset₀ (s:=Finset.univ)
      (fun i _ j _ hn=>hDisj hn) (fun i _=>(hAm i).nullMeasurableSet) (fun i _=>hAf i)]
    have h := measureReal_mono hUnion' hBfin
    have hvol : volume.real B=T*(H+D+eps) := by
      unfold B
      rw [complexRectangle_realVolume hT hH,sub_zero,sub_zero]
    rwa [hvol] at h
  have hLower (i : I) : l i*(H+2*D-Dk i-5*eps)≤volume.real (A i) := by
    have h := actual_conformal_rectangle_energy_lower (hab i) (hcd i) (hs i)
      (hDer i) (hCont i) (hInj i) (hDiff i)
    have Hh := mul_le_mul_of_nonneg_left (hHeight i) (hs i)
    have Hh' := mul_le_mul_of_nonneg_left Hh (sub_nonneg.mpr (hab i))
    unfold l A S
    nlinarith
  have hTotal := (Finset.sum_le_sum (fun i _=>hLower i)).trans hSum
  have he : (∑ i,l i*(H+2*D-Dk i-5*eps))=
      T*(H+2*D-5*eps)-∑ i,l i*Dk i := by
    unfold T
    rw [Finset.sum_mul]
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he] at hTotal
  change T*D≤(∑ i,l i*Dk i)+6*eps*T
  nlinarith

/-- Removing the arbitrarily small uniform upper/bottom errors is scalar. -/
theorem actual_capacity_cut_limit {I : Type*} [Fintype I] (a b s Dk : I→ℝ) (D : ℝ)
    (hab : ∀ i,a i≤b i) (hs : ∀ i,0≤s i)
    (hEvery : ∀ eps>0,∃ H : ℝ,∃ c d : I→ℝ,∃ g g' : I→ℂ→ℂ,
      (∀ i,c i≤d i) ∧
      (∀ i z,z∈complexRectangle (a i) (b i) (c i) (d i) → HasDerivAt (g i) (g' i z) z) ∧
      (∀ i,ContinuousOn (g' i) (complexRectangle (a i) (b i) (c i) (d i))) ∧
      (∀ i,InjOn (g i) (complexRectangle (a i) (b i) (c i) (d i))) ∧
      (∀ i x,x∈Icc (a i) (b i) →
        H+D-2*eps≤(g i ((x:ℂ)+(d i:ℝ)*Complex.I)).im-(g i ((x:ℂ)+(c i:ℝ)*Complex.I)).im) ∧
      (∀ i,s i*(d i-c i)≤H+Dk i+eps) ∧
      Pairwise (fun i j=>AEDisjoint volume
        (g i '' complexRectangle (a i) (b i) (c i) (d i)) (g j '' complexRectangle (a j) (b j) (c j) (d j))) ∧
      (∀ i,g i '' complexRectangle (a i) (b i) (c i) (d i) ⊆
        complexRectangle 0 (∑ i,(b i-a i)*s i) 0 (H+D+eps)) ∧ 0≤H+D+eps) :
    (∑ i,(b i-a i)*s i)*D≤∑ i,(b i-a i)*s i*Dk i := by
  let T := ∑ i,(b i-a i)*s i
  let U := ∑ i,(b i-a i)*s i*Dk i
  have hT : 0≤T := Finset.sum_nonneg fun i _=>mul_nonneg (sub_nonneg.mpr (hab i)) (hs i)
  change T*D≤U
  by_contra! h
  let eps := (T*D-U)/(6*T+1)
  have he : 0<eps := div_pos (sub_pos.mpr h) (by positivity)
  obtain ⟨H,c,d,g,g',hcd,hDer,hCont,hInj,hDiff,hHeight,hDisj,hImage,hH⟩ := hEvery eps he
  have Hh := actual_capacity_cut_finite a b c d s Dk H D eps g g' hab hcd hs hDer hCont hInj hDiff hHeight hDisj hImage hH
  change T*D≤U+6*eps*T at Hh
  have hEq : eps*(6*T+1)=T*D-U := (div_mul_cancel₀ _ (by positivity))
  nlinarith

end R552
