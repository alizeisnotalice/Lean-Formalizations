module
public import R532.OS29.BranchMultiBridge

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def branchBlockExponent {f:ℝ→ℝ}{s ε:ℝ}{m:ℕ}(R:RoundedBranch f s ε m)(t α:ℝ)(i:Fin R.size):ℝ:=
    s-ε+(if branchHigh R t i then α/2 else 0)

theorem branch_product_gain {f:ℝ→ℝ}{s ε t α η K Q:ℝ}{m w lmax E:ℕ}
    (hK:1 ≤ K)(hQ:0 ≤ Q)(hsε:ε ≤ s)(hα:0 ≤ α)
    (R:RoundedBranch f s ε m)(S:BranchSchedule R.a R.b Finset.univ m)
    (hLen:S.L.length ≤ lmax)(hSize:R.size ≤ lmax)
    (ratio:ℕ→ℝ)(hRatio:∀j < S.L.length,1 ≤ ratio j)
    (hProd:(∏j∈Finset.range S.L.length,ratio j) ≤ K^(7*lmax)*Q)
    (hLocal:∀i,(delta (w*(R.b i-R.a i)))^(-branchBlockExponent R t α i)/K^E ≤ ratio (S.index i))
    (hTotal:(1-ε)*m≤∑i,((R.b i:ℝ)-R.a i))
    (hGood:η*m≤∑i∈Finset.univ.filter (fun i=>branchHigh R t i),((R.b i:ℝ)-R.a i)):
    (delta (w*m))^(-((s-ε)*(1-ε)+(α/2)*η)) ≤ K^((E+7)*lmax)*Q:=by
  have hKp:0 < K:=by linarith
  let F:=fun i:Fin R.size=>branchBlockExponent R t α i
  let V:=fun i:Fin R.size=>(delta (w*(R.b i-R.a i)))^(-F i)
  have hV:∀i,0 < V i:=fun i=>Real.rpow_pos_of_pos (delta_pos _) _
  have h:∏i,V i/K^E≤∏j∈Finset.range S.L.length,ratio j:=by
    calc
      _ ≤ ∏i:Fin R.size,ratio (S.index i):=Finset.prod_le_prod₀ (fun i _=>div_nonneg (hV i).le (by positivity)) (fun i _=>hLocal i)
      _ = ∏j∈Finset.univ.image S.index,ratio j:=(Finset.prod_image (fun x hx y hy h=>S.injective hx hy h)).symm
      _ ≤ _:=Finset.prod_le_prod_of_subset_of_one_le₀
        (fun j hj=>by obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj; exact Finset.mem_range.mpr (S.index_lt i hi))
        (fun j hj=>by obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj; exact (hRatio _ (S.index_lt i hi)).trans' zero_le_one)
        (fun j hj _=>hRatio _ (Finset.mem_range.mp hj))
  have hVprod:(∏i:Fin R.size,V i) ≤ K^((E+7)*lmax)*Q:=by
    change (∏i:Fin R.size,V i/K^E) ≤ _ at h
    rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,←pow_mul] at h
    have hh:= (div_le_iff₀ (show 0 < K^(E*R.size) by positivity)).mp (h.trans hProd)
    calc
      _ ≤ (K^(7*lmax)*Q)*K^(E*R.size):=hh
      _ ≤ (K^(7*lmax)*Q)*K^(E*lmax):=mul_le_mul_of_nonneg_left (pow_growth hK (Nat.mul_le_mul_left _ hSize)) (by positivity)
      _ = _:=by rw [Nat.add_mul,pow_add]; ring
  have hExp:(∑i,F i*((R.b i:ℝ)-R.a i))=
      (s-ε)*(∑i,((R.b i:ℝ)-R.a i))+
        (α/2)*(∑i∈Finset.univ.filter (fun i=>branchHigh R t i),((R.b i:ℝ)-R.a i)):=by
    simp only [F,branchBlockExponent,add_mul,Finset.sum_add_distrib,←Finset.mul_sum]
    congr 1
    rw [Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h:branchHigh R t i <;> simp [h]
  have hLB:((s-ε)*(1-ε)+(α/2)*η)*m≤∑i,F i*((R.b i:ℝ)-R.a i):=by
    rw [hExp]
    have h1:=mul_le_mul_of_nonneg_left hTotal (sub_nonneg.mpr hsε)
    have h2:=mul_le_mul_of_nonneg_left hGood (by positivity : 0 ≤ α/2)
    nlinarith only [h1,h2]
  have hVeq:(∏i:Fin R.size,V i)=(2:ℝ)^((w:ℝ)*(∑i,F i*((R.b i:ℝ)-R.a i))):=by
    rw [Finset.mul_sum,Real.rpow_sum_of_pos (by norm_num : 0 < (2:ℝ))]
    apply Finset.prod_congr rfl
    intro i hi
    dsimp [V]
    rw [delta_rpow]
    congr 1
    push_cast [Nat.cast_sub (R.bounds i).1.le]
    ring
  rw [hVeq] at hVprod
  calc
    _ = (2:ℝ)^((w:ℝ)*(((s-ε)*(1-ε)+(α/2)*η)*m)):=by rw [delta_rpow]; congr 1; push_cast; ring
    _ ≤ _:=Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hLB (by positivity))
    _ ≤ _:=hVprod

end
end R532.OS29
