module

public import R136.BVStrongApproximation
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

/-- Genuine coordinate splitting of Euclidean Lebesgue measure. -/
def coordSplit {n:ℕ} (i:Fin (n+1)):BVSpace (n+1) ≃ᵐ ℝ × (Fin n→ℝ):=
  ((MeasurableEquiv.toLp 2 ((Fin (n+1)) → ℝ)).symm).trans (MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) i)

lemma coordSplit_preserving {n:ℕ} (i:Fin (n+1)):MeasurePreserving (coordSplit i):=
  (volume_preserving_piFinSuccAbove (fun _=>ℝ) i).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _)

def dropCoord {n:ℕ} (i:Fin (n+1)):BVSpace (n+1)→L[ℝ] BVSpace n:=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin n=>ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j:Fin n=> (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin (n+1)=>ℝ) (i.succAbove j)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin (n+1)=>ℝ)).toContinuousLinearMap))

lemma dropCoord_apply {n:ℕ} (i:Fin (n+1)) (x:BVSpace (n+1)) (j:Fin n):
    (dropCoord i x) j=x (i.succAbove j):=rfl

lemma coordSplit_drop {n:ℕ} (i:Fin (n+1)) (x:BVSpace (n+1)):
    (coordSplit i x).2=((MeasurableEquiv.toLp 2 ((Fin n) → ℝ)).symm) (dropCoord i x):=rfl

lemma dropCoord_quasiPreserving {n:ℕ} (i:Fin (n+1)):
    QuasiMeasurePreserving (dropCoord i) volume volume:=by
  have H:QuasiMeasurePreserving (fun x:BVSpace (n+1)=>(coordSplit i x).2) volume volume:=
    (quasiMeasurePreserving_snd (μ:=volume) (ν:=volume)).comp (coordSplit_preserving i).quasiMeasurePreserving
  have H':QuasiMeasurePreserving (((MeasurableEquiv.toLp 2 ((Fin n) → ℝ)).symm).symm ∘
      fun x:BVSpace (n+1)=>(coordSplit i x).2) volume volume:=
    (((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm _).quasiMeasurePreserving).comp H
  have he:(((MeasurableEquiv.toLp 2 ((Fin n) → ℝ)).symm).symm ∘ fun x:BVSpace (n+1)=>(coordSplit i x).2)=dropCoord i:=by
    funext x
    rw [Function.comp_apply,coordSplit_drop,MeasurableEquiv.symm_apply_apply]
  rwa [he] at H'

lemma dropCoord_null_preimage {n:ℕ} (i:Fin (n+1)) {S:Set (BVSpace n)}
    (hS:MeasurableSet S) (h0:volume S=0):
    volume (dropCoord i ⁻¹' S)=0:=
  (dropCoord_quasiPreserving i).preimage_null h0

lemma dropCoord_basis_zero {n:ℕ} (i:Fin (n+1)):
    dropCoord i (EuclideanSpace.single i (1:ℝ))=0:=by
  ext j
  rw [dropCoord_apply]
  simp [PiLp.ofLp_single,Pi.single_apply,Fin.succAbove_ne i j]

lemma dropCoord_Hausdorff_null {n:ℕ} (i:Fin (n+1)) {K:Set (BVSpace (n+1))}
    (hK:μH[(n:ℝ)] K=0):volume (dropCoord i '' K)=0:=by
  let f:BVSpace (n+1)→L[ℝ] (Fin n→ℝ):=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin n=>ℝ)).toContinuousLinearMap.comp (dropCoord i)
  have H:=f.lipschitz.hausdorffMeasure_image_le (by positivity:0≤(n:ℝ)) K
  rw [hK,mul_zero] at H
  have h0:μH[(n:ℝ)] (f '' K)=0:=le_antisymm H (zero_le)
  have hV:volume (f '' K)=0:=by
    rwa [show (n:ℝ)=Fintype.card (Fin n) by simp,hausdorffMeasure_pi_real] at h0
  have hE:((MeasurableEquiv.toLp 2 ((Fin n) → ℝ)).symm) '' (dropCoord i '' K)=f '' K:=by
    rw [Set.image_image];rfl
  have H2:volume (((MeasurableEquiv.toLp 2 ((Fin n) → ℝ)).symm) ⁻¹' (f '' K))=0:=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).quasiMeasurePreserving.preimage_null hV
  rw [←hE,((MeasurableEquiv.toLp 2 ((Fin n) → ℝ)).symm).injective.preimage_image] at H2
  exact H2

end
end R136
