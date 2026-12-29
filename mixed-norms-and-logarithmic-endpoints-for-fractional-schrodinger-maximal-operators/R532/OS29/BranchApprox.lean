module
public import R532.OS29.BranchUniform

@[expose] public section
namespace R532.OS29
open Set Filter Finset Metric
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem branch_line_lipschitz {s:ℝ}(hs:0≤s)(hs2:s≤2):LipschitzWith 2 (fun x:ℝ=>s*x):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq,←mul_sub,abs_mul,abs_of_nonneg hs,NNReal.coe_ofNat]
  exact mul_le_mul_of_nonneg_right hs2 (abs_nonneg _)

/-- The approximate initial lower line of the manuscript, not an exact
absolute normalization: the true max with s*x is close to f, and the
finite stable compactness witness transfers without changing its intervals. -/
theorem actual_branch_uniform_approx {s ε:ℝ}(hs:0≤s)(hs2:s≤2)(hε:0<ε):
    ∃τ ζ:ℝ,0<τ∧τ≤1∧0<ζ∧∀f:ℝ→ℝ,LipschitzWith 2 f→f 0=0→
      (∀x∈Icc (0:ℝ) 1,s*x-ζ≤f x)→
      ∃D:BranchDecomposition f s ε,∀i,τ≤D.b i-D.a i:=by
  obtain ⟨τ,hτ,hτ1,hT⟩:=actual_branch_uniform hs hs2 (show 0<ε/2 by positivity)
  let ζ:=ε*τ/4
  refine ⟨τ,ζ,hτ,hτ1,by positivity,?_⟩
  intro f hf hf0 hLow
  let g:=fun x=>max (f x) (s*x)
  have hg:LipschitzWith 2 g:=by simpa [g] using hf.max (branch_line_lipschitz hs hs2)
  have hg0:g 0=0:=by simp [g,hf0]
  obtain ⟨D,hD⟩:=hT g hg hg0 (fun x _=>le_max_right _ _)
  have hClose:∀x∈Icc (0:ℝ) 1,|f x-g x|≤ε*τ/4:=by
    intro x hx
    rw [abs_of_nonpos (sub_nonpos.mpr (le_max_left _ _))]
    dsimp [g]
    rw [neg_sub]
    apply (sub_le_iff_le_add).2
    have h:=hLow x hx
    exact max_le (by linarith [mul_pos hε hτ]) (by dsimp [ζ] at h; linarith)
  exact ⟨D.transfer hε hD hClose,hD⟩

theorem BranchDecomposition.length_sum_le_one {f:ℝ→ℝ}{s ε:ℝ}(D:BranchDecomposition f s ε):
    ∑i,(D.b i-D.a i)≤1:=by
  have h:Ioo (0:ℝ) 1⊇⋃i:Fin D.size,Ioo (D.a i) (D.b i):=by
    intro x hx; obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    exact ⟨(D.bounds i).1.trans_lt hi.1,hi.2.trans_le (D.bounds i).2.2⟩
  have hh:=MeasureTheory.measure_mono (μ:=MeasureTheory.volume) h
  have he:MeasureTheory.volume (⋃i:Fin D.size,Ioo (D.a i) (D.b i))=
      ∑i,ENNReal.ofReal (D.b i-D.a i):=by
    rw [MeasureTheory.measure_iUnion]
    · simp only [Real.volume_Ioo,tsum_fintype]
    · exact D.disjoint
    · intro _; exact measurableSet_Ioo
  rw [he,←ENNReal.ofReal_sum_of_nonneg (fun i _=>sub_nonneg.mpr (D.bounds i).2.1.le),Real.volume_Ioo,sub_zero] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : 0≤(1:ℝ))).mp hh

theorem BranchDecomposition.size_le {f:ℝ→ℝ}{s ε τ:ℝ}(D:BranchDecomposition f s ε)
    (hτ:0<τ)(hD:∀i,τ≤D.b i-D.a i):(D.size:ℝ)≤1/τ:=by
  apply (le_div_iff₀ hτ).2
  calc
    _ = ∑i:Fin D.size,τ:=by simp [nsmul_eq_mul]
    _ ≤ _:= (Finset.sum_le_sum (fun i _=>hD i)).trans D.length_sum_le_one

end
end R532.OS29
