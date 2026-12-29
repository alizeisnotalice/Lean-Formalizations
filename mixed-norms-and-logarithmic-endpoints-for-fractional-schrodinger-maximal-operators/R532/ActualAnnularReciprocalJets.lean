module
public import R532.ActualAnnularParabolicIntegral

@[expose] public section
namespace R532
open Set MeasureTheory Filter
open scoped BigOperators ContDiff Topology
noncomputable section

/-- Uniform finite reciprocal derivative bounds over a genuine open
region, by the actual differentiated identity p·p⁻¹=1. -/
theorem annularReciprocal_jets (N:ℕ)(B lam:ℝ)(hB:0≤B)(hlam:0<lam):
    ∃C:ℝ,0≤C∧∀(U:Set ℝ),IsOpen U→∀p:ℝ→ℂ,ContDiffOn ℝ ∞ p U→
      (∀x∈U,lam≤‖p x‖)→(∀j≤N,∀x∈U,‖iteratedDeriv j p x‖≤B)→
      ∀j≤N,∀x∈U,‖iteratedDeriv j (fun y=>(p y)⁻¹) x‖≤C:=by
  induction N with
  | zero=>
    refine ⟨lam⁻¹,inv_nonneg.mpr hlam.le,?_⟩
    intro U hU p hp hLow hBound j hj x hx
    have h: j=0:=by omega
    subst j
    rw[iteratedDeriv_zero,norm_inv]
    exact inv_anti₀ hlam (hLow x hx)
  | succ N ih=>
    obtain ⟨C,hC,hRec⟩:=ih
    let M:=max C (lam⁻¹*((2:ℝ)^(N+1)*B*C))
    refine ⟨M,hC.trans (le_max_left _ _),?_⟩
    intro U hU p hp hLow hBound j hj x hx
    have hRec':∀k≤N,∀x∈U,‖iteratedDeriv k (fun y=>(p y)⁻¹) x‖≤C:=
      hRec U hU p hp hLow (fun k hk y hy=>hBound k (by omega) y hy)
    by_cases h:j≤N
    · exact (hRec' j h x hx).trans (le_max_left _ _)
    have hj':j=N+1:=by omega
    subst j
    let v:=fun y=>(p y)⁻¹
    have hNZ:∀y∈U,p y≠0:=fun y hy H=>by have H':=hLow y hy;rw[H,norm_zero] at H';linarith
    have hv:ContDiffOn ℝ ∞ v U:=hp.inv hNZ
    have hEq:(fun y=>p y*v y)=ᶠ[𝓝 x] (fun _=>1):=by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact mul_inv_cancel₀ (hNZ y hy)
    have hZero:iteratedDeriv (N+1) (fun y=>p y*v y) x=0:=by
      rw[hEq.iteratedDeriv_eq]
      simp[iteratedDeriv_const]
    -- Use explicit expansion with exact order.
    have hP:∑k∈Finset.range (N+2),((N+1).choose k:ℂ)*iteratedDeriv k p x*iteratedDeriv (N+1-k) v x=0:=by
      rw[←iteratedDeriv_mul (((hp x hx).contDiffAt (hU.mem_nhds hx)).of_le (by simp)) (((hv x hx).contDiffAt (hU.mem_nhds hx)).of_le (by simp))]
      exact hZero
    let term:=fun k:ℕ=>((N+1).choose k:ℂ)*iteratedDeriv k p x*iteratedDeriv (N+1-k) v x
    let S:Finset ℕ:=(Finset.range (N+2)).erase 0
    have hP':term 0+∑k∈S,term k=0:=by
      rw[add_comm,Finset.sum_erase_add _ _ (by simp)]
      exact hP
    have hHead:term 0=p x*iteratedDeriv (N+1) v x:=by simp [term,iteratedDeriv_zero]
    have hSum:p x*iteratedDeriv (N+1) v x= -(∑k∈S,term k):=by rw[hHead] at hP';exact eq_neg_of_add_eq_zero_left hP'
    have hRow(k:ℕ)(hk:k∈S):‖term k‖≤((N+1).choose k:ℝ)*B*C:=by
      have hK:=Finset.mem_erase.mp hk
      have hkN:k≤N+1:=by have H:=Finset.mem_range.mp hK.2;omega
      have hk0:0<k:=Nat.pos_of_ne_zero hK.1
      unfold term
      rw[norm_mul,norm_mul,Complex.norm_natCast]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hBound k hkN x hx) (Nat.cast_nonneg _))
        (hRec' (N+1-k) (by omega) x hx) (norm_nonneg _) (by positivity)
    have hRest:‖∑k∈S,term k‖≤(2:ℝ)^(N+1)*B*C:=by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hRow).trans ?_)
      have H:∑k∈S,((N+1).choose k:ℝ)≤(2:ℝ)^(N+1):=by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _=>Nat.cast_nonneg _)).trans_eq ?_
        rw[←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
      rw[←Finset.sum_mul,←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H hB) hC
    have H:lam*‖iteratedDeriv (N+1) v x‖≤(2:ℝ)^(N+1)*B*C:=by
      have H1:=mul_le_mul_of_nonneg_right (hLow x hx) (norm_nonneg (iteratedDeriv (N+1) v x))
      rw[←norm_mul,hSum,norm_neg] at H1
      exact H1.trans hRest
    have H':‖iteratedDeriv (N+1) v x‖≤lam⁻¹*((2:ℝ)^(N+1)*B*C):=by
      rw[←div_eq_inv_mul]
      exact (le_div_iff₀ hlam).mpr (by simpa only [mul_comm] using H)
    exact H'.trans (le_max_right _ _)
end
end R532
