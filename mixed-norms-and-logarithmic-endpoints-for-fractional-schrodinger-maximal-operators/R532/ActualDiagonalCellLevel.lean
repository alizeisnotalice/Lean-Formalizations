module
public import R532.ActualDiagonalCellMassUniform
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def diagonalCellIndex (K N:ℕ)(α:ℝ):Finset (Σ _j:ℕ,ℤ):=
  (Finset.range N).sigma (fun j=>diagonalDyadicIndices K (diagonalSpatialDepth α j))

theorem diagonalCellIndex_sum (K N:ℕ)(α:ℝ)(F:(Σ _j:ℕ,ℤ)→ℝ):
    ∑ji∈diagonalCellIndex K N α,F ji=
      ∑j∈Finset.range N,∑i∈diagonalDyadicIndices K (diagonalSpatialDepth α j),F ⟨j,i⟩:=by
  unfold diagonalCellIndex
  rw[Finset.sum_sigma']

theorem diagonalCellLevel_cover {ι:Type*}(S:Finset ι)(l X M:ι→ℝ){ρ C v:ℝ}
    (hρ:0<ρ)(hC:0<C)(hv:0<v)(hL:∀i∈S,0<l i)(hM:∀i∈S,0≤M i)
    (hBound:∀i∈S,X i≤C*(ρ+(M i/l i)^v)):
    ∑i∈S.filter (fun i=>2*C*ρ<X i),l i≤(∑i∈S,M i)*ρ^(-1/v):=by
  have hEach:∀i∈S.filter (fun i=>2*C*ρ<X i),l i≤M i*ρ^(-1/v):=by
    intro i hi
    have hI: i∈S:=(Finset.mem_filter.mp hi).1
    have hX:= (Finset.mem_filter.mp hi).2
    have H:=hBound i hI
    have hPow:ρ<(M i/l i)^v:=by
      by_contra hn
      have HH:=mul_le_mul_of_nonneg_left (le_of_not_gt hn) hC.le
      nlinarith only[hX,H,HH]
    have HH:ρ^(1/v)≤M i/l i:=by
      have HH:=Real.rpow_le_rpow hρ.le hPow.le (by positivity:0≤1/v)
      rw[←Real.rpow_mul (div_nonneg (hM i hI) (hL i hI).le),show v*(1/v)=1 by field_simp,Real.rpow_one] at HH
      exact HH
    have hP:0<ρ^(1/v):=Real.rpow_pos_of_pos hρ _
    rw[show ρ^(-1/v)=(ρ^(1/v))⁻¹ by rw[←Real.rpow_neg hρ.le];congr 1;ring,←div_eq_mul_inv,le_div_iff₀ hP]
    exact (mul_comm _ _).le.trans ((le_div_iff₀ (hL i hI)).mp HH)
  refine (Finset.sum_le_sum hEach).trans ?_
  rw[←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _=>hM i hi))
    (Real.rpow_nonneg hρ.le _)

theorem diagonalCellSummation {α r v ρ C:ℝ}(hα:0<α)(hα1:α<1)
    (hr:0<r)(hv:0<v)(hGap:1/v<r)(hρ:0<ρ)(hρ1:ρ<1)(hC:0<C):
    ∃D≥0,∀(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)
      (T:ℝ→ℝ)(hT:Measurable T)(hTb:∀x,|T x|≤1)(K N:ℕ)
      (X:(Σ _j:ℕ,ℤ)→ℝ),
      let S:=diagonalCellIndex K N α
      let l:=fun ji:(Σ _j:ℕ,ℤ)=>((2:ℝ)^(diagonalSpatialDepth α ji.1))⁻¹
      (∀ji∈S,0≤X ji)→(∀ji∈S,X ji≤2*C)→
      (∀d:ℕ,∀ji∈S,X ji≤C*(ρ^d+(diagonalCellCost E T K α ji.1 d ji.2/l ji)^v))→
      ∑ji∈S,l ji*(X ji)^r≤D*volume.real E:=by
  obtain ⟨C₀,hC₀,hMass⟩:=diagonalCellCost_uniform_sum hα hα1
  obtain ⟨D,hD,hLevels⟩:=diagonalLevelSummation (ι:=Σ _j:ℕ,ℤ) hr hv hGap hρ hρ1 hC
  refine ⟨D*C₀,mul_nonneg hD hC₀,?_⟩
  intro E hE hEV T hT hTb K N X
  dsimp only
  let S:=diagonalCellIndex K N α
  let l:=fun ji:(Σ _j:ℕ,ℤ)=>((2:ℝ)^(diagonalSpatialDepth α ji.1))⁻¹
  intro hX hXb hBounds
  refine (hLevels S l X (C₀*volume.real E) (mul_nonneg hC₀ measureReal_nonneg) (fun _ _=>by positivity) hX hXb ?_).trans_eq (by ring)
  intro d
  let M:=fun ji:(Σ _j:ℕ,ℤ)=>diagonalCellCost E T K α ji.1 (d+1) ji.2
  have H:=diagonalCellLevel_cover S l X M (pow_pos hρ _) hC hv (fun _ _=>by positivity)
    (fun ji _=>diagonalCellCost_nonneg E T K α ji.1 (d+1) ji.2) (hBounds (d+1))
  refine H.trans ?_
  have hM:=hMass E hE hEV T hT hTb K N (d+1)
  rw[diagonalCellIndex_sum] at *
  refine (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg (pow_nonneg hρ.le _) _)).trans_eq ?_
  push_cast
  ring

end
end R532
