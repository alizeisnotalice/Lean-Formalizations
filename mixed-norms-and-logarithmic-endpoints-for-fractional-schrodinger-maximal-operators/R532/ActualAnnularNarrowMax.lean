module
public import R532.ActualAnnularBroadDecomposition
public import Mathlib.MeasureTheory.Order.Lattice

@[expose] public section
namespace R532.AnnularPhase
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal BigOperators Classical
noncomputable section
variable {E:Set ℝ}

def dyadicMax (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (g:AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2)))(j:ℕ)(u:ℝ):ℝ:=
  (Finset.range (2^j)).sup' (Finset.nonempty_range_iff.mpr (by positivity))
    (fun k=>‖P.dyadicForward G χ g j k u‖)

theorem dyadicMax_ge (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (g:AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2)))(j k:ℕ)(u:ℝ)(hk:k<2^j):
    ‖P.dyadicForward G χ g j k u‖≤P.dyadicMax G χ g j u:=
  Finset.le_sup' (fun k=>‖P.dyadicForward G χ g j k u‖) (Finset.mem_range.mpr hk)

theorem dyadicMax_nonneg (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (g:AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2)))(j:ℕ)(u:ℝ):0≤P.dyadicMax G χ g j u:=
  (norm_nonneg _).trans (P.dyadicMax_ge G χ g j 0 u (by positivity))

theorem dyadicMax_measurable (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (hχ:Measurable χ)(hφ:Measurable P.phi)
    (g:AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2)))(j:ℕ):
    Measurable (P.dyadicMax G χ g j):=by
  have H:=Finset.measurable_sup' (s:=Finset.range (2^j)) (Finset.nonempty_range_iff.mpr (by positivity))
    (f:=fun k u=>‖P.dyadicForward G χ g j k u‖)
    (fun k hk=>(P.intervalLpForward_measurable G χ hχ hφ _ _ measurable_const measurable_const g).norm)
  convert H using 1
  ext u
  simp [dyadicMax, Finset.sup'_apply]

def broadNarrowSum (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (g:AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2)))(K β ζ:ℝ)(N:ℕ)(u:ℝ):ℝ:=
  ∑j∈(Finset.range N).filter (fun j=>K^(-100:ℝ)≤annularFreqWidth j∧annularFreqWidth j≤K^(-β)),
    (annularFreqWidth j)^(-ζ)*P.dyadicMax G χ g j u

theorem broadNarrowSum_nonneg (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (g:AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2)))(K β ζ:ℝ)(N:ℕ)(u:ℝ):
    0≤P.broadNarrowSum G χ g K β ζ N u:=
  Finset.sum_nonneg (fun j _=>mul_nonneg (Real.rpow_nonneg (annularFreqWidth_pos _).le _) (P.dyadicMax_nonneg G χ g j u))

theorem broadNarrowSum_ge (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (g:AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2)))(K β ζ:ℝ)(N:ℕ)(u:ℝ)
    (i:ℕ×ℕ)(hi:i∈broadAdmissibleMenu K β N):
    (annularFreqWidth i.1)^(-ζ)*‖P.dyadicForward G χ g i.1 i.2 u‖≤P.broadNarrowSum G χ g K β ζ N u:=by
  obtain ⟨H,hWidth⟩:=Finset.mem_filter.mp hi
  obtain ⟨j,hj,h⟩:=Finset.mem_biUnion.mp H
  obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp h
  have hJ:j∈(Finset.range N).filter (fun j=>K^(-100:ℝ)≤annularFreqWidth j∧annularFreqWidth j≤K^(-β)):=Finset.mem_filter.mpr ⟨hj,hWidth⟩
  exact (mul_le_mul_of_nonneg_left (P.dyadicMax_ge G χ g j k u (Finset.mem_range.mp hk))
    (Real.rpow_nonneg (annularFreqWidth_pos _).le _)).trans
    (Finset.single_le_sum (f:=fun j=>(annularFreqWidth j)^(-ζ)*P.dyadicMax G χ g j u) (fun j _=>mul_nonneg (Real.rpow_nonneg (annularFreqWidth_pos _).le _) (P.dyadicMax_nonneg G χ g j u)) hJ)
end
end R532.AnnularPhase
