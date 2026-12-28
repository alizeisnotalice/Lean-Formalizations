module
public import R529.ActualCorollary
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.NormDet

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter Matrix
open scoped BigOperators ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

abbrev Plane (n k:ℕ):= {E:Submodule ℝ (Space n)//Module.finrank ℝ E=k}

def planeProjection {n k:ℕ}(E:Plane n k):Space n→L[ℝ] Space n:=E.val.starProjection

instance planeMeasurableSpace (n k:ℕ):MeasurableSpace (Plane n k):=
  MeasurableSpace.comap (planeProjection (n:=n) (k:=k)) inferInstance

lemma planeProjection_measurable {n k:ℕ}:Measurable (planeProjection (n:=n) (k:=k)):=fun s hs=>⟨s,hs,rfl⟩

def planeBasis {n k:ℕ}(E:Plane n k):OrthonormalBasis (Fin k) ℝ E.val:=
  (stdOrthonormalBasis ℝ E.val).reindex (finCongr E.property)

def planeFrame {n k:ℕ}(E:Plane n k)(i:Fin k):Space n:=(planeBasis E i).val

lemma planeFrame_orthonormal {n k:ℕ}(E:Plane n k):Orthonormal ℝ (planeFrame E):=
  (planeBasis E).orthonormal

def frameEntries {n k:ℕ}(u v:Fin k→Space n):Matrix (Fin k) (Fin k) ℝ:=
  fun i j=>inner ℝ (u i) (v j)

def projectedGram {n k:ℕ}(E:Plane n k)(u:Fin k→Space n):Matrix (Fin k) (Fin k) ℝ:=
  Matrix.gram ℝ (fun i=>planeProjection E (u i))

def projectedDet {n k:ℕ}(E:Plane n k)(u:Fin k→Space n):ℝ:=Real.sqrt (projectedGram E u).det

lemma projectedDet_nonneg {n k:ℕ}(E:Plane n k)(u:Fin k→Space n):0≤projectedDet E u:=Real.sqrt_nonneg _

lemma projectedGram_frame {n k:ℕ}(E:Plane n k)(u:Fin k→Space n):
    projectedGram E u=frameEntries u (planeFrame E)*(frameEntries u (planeFrame E))ᵀ:=by
  ext i j
  unfold projectedGram Matrix.gram
  rw [Matrix.mul_apply]
  let p:Fin k→E.val:=fun i=>E.val.orthogonalProjectionOnto (u i)
  change inner ℝ (p i) (p j)=∑l:Fin k,inner ℝ (u i) (planeFrame E l)*inner ℝ (u j) (planeFrame E l)
  rw [←(planeBasis E).sum_inner_mul_inner]
  apply Finset.sum_congr rfl
  intro l hl
  have he(t:Fin k):inner ℝ (p t) (planeBasis E l)=inner ℝ (u t) (planeFrame E l):=by
    change inner ℝ (planeProjection E (u t)) (planeFrame E l)=_
    have H:=E.val.starProjection_inner_eq_zero (u t) (planeFrame E l) (planeBasis E l).property
    rw [inner_sub_left] at H
    exact (sub_eq_zero.mp H).symm
  rw [he i,real_inner_comm (p j) (planeBasis E l),he j]

lemma projectedDet_frame {n k:ℕ}(E:Plane n k)(u:Fin k→Space n):
    projectedDet E u=|(frameEntries u (planeFrame E)).det|:=by
  rw [projectedDet,projectedGram_frame,Matrix.det_mul,Matrix.det_transpose,←pow_two,Real.sqrt_sq_eq_abs]

lemma projectedDet_measurable {n k:ℕ}:Measurable (fun p:Plane n k×(Fin k→Space n)=>projectedDet p.1 p.2):=by
  have hproj:Measurable (fun p:Plane n k×(Fin k→Space n)=>planeProjection p.1):=planeProjection_measurable.comp measurable_fst
  have hp(i:Fin k):Measurable (fun p:Plane n k×(Fin k→Space n)=>planeProjection p.1 (p.2 i)):=
    (continuous_fst.clm_apply continuous_snd).measurable.comp (hproj.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hM:Measurable (fun p:Plane n k×(Fin k→Space n)=>projectedGram p.1 p.2):=by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    change Measurable (fun p:Plane n k×(Fin k→Space n)=>inner ℝ (planeProjection p.1 (p.2 i)) (planeProjection p.1 (p.2 j)))
    exact Measurable.inner (hp i) (hp j)
  have hd:Measurable (fun p:Plane n k×(Fin k→Space n)=>(projectedGram p.1 p.2).det):=
    (continuous_id.matrix_det:Continuous (fun A:Matrix (Fin k) (Fin k) ℝ=>A.det)).measurable.comp hM
  exact Real.continuous_sqrt.measurable.comp hd

end
end R529
