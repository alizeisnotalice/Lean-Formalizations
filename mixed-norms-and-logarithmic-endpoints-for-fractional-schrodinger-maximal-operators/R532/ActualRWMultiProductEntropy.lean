module
public import R532.ActualRWMultiBlockGeometry

@[expose] public section
namespace R532.OS29
open Set Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 5000000

/-- The actual reference retention loss is polynomial at each fixed
number of selected blocks. No uncontrolled dependence on fine depth. -/
theorem rwMultiLoss_polynomial {K B:ℝ} (hK:4 ≤ K) (hB:1 ≤ B) (j:ℕ):
    rwMultiLoss K j B ≤ (K*B)^(12^(j+1)):=by
  induction j generalizing B with
  |zero=>
    have hZ:1 ≤ K*B:=by nlinarith
    rw [rwMultiLoss]
    calc
      _ ≤ K*B:=by nlinarith
      _ ≤ (K*B)^(12^(0+1)):=by
        simpa only [pow_one] using pow_le_pow_right₀ hZ (show 1 ≤ 12^(0+1) by norm_num)
  |succ j ih=>
    let Z:=K*B
    have hZ:1 ≤ Z:=by dsimp[Z];nlinarith
    have hZ2:2 ≤ Z:=by dsimp[Z];nlinarith
    have hKZ:K ≤ Z:=by dsimp[Z];nlinarith
    have hBZ:B ≤ Z:=by dsimp[Z];nlinarith
    have hB':1 ≤ 2*B*K^3:=by
      exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
    have h1:K*(2*B*K^3) ≤ Z^6:=by
      calc
        _ ≤ Z*(Z*Z*Z^3):=by gcongr
        _ = _:=by ring
    have h2:2*B*K^5 ≤ Z^7:=by
      calc
        _ ≤ Z*Z*Z^5:=by gcongr
        _ = _:=by ring
    rw [rwMultiLoss]
    let m:=12^(j+1)
    have hm:2 ≤ m:=by dsimp[m];exact (by norm_num : (2:ℕ) ≤ 12).trans (by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : 1 ≤ (12:ℕ)) (show 1 ≤ j+1 by omega))
    calc
      _ ≤ (K*(2*B*K^3))^m*(2*B*K^5):=mul_le_mul_of_nonneg_right (ih hB') (by positivity)
      _ ≤ (Z^6)^m*Z^7:=by gcongr
      _ = Z^(6*m+7):=by rw [pow_add,pow_mul]
      _ ≤ Z^(12^(j+1+1)):=pow_le_pow_right₀ hZ (by dsimp[m];rw [pow_succ];omega)
      _ = _:=rfl

/-- The sum of structured interval entropy survives the omission of
the genuine gap scales; all coefficient losses shown explicitly. -/
theorem rwMulti_entropy_exponent (F:Finset (ℕ×ℕ)) (N:ℕ) (s t ε b η:ℝ) (v:(ℕ×ℕ) → ℝ)
    (hs:0 ≤ s) (hs1:s ≤ 1) (hε:0 ≤ ε) (hεs:ε ≤ s/2) (hb:0 ≤ b)
    (hLength:(N:ℝ)-b*N ≤ ∑p∈F,((p.2:ℝ)-p.1))
    (hEntropy:t*N-η^2*N-2*b*N ≤ ∑p∈F,v p*((p.2:ℝ)-p.1)):
    (N:ℝ)*((s+t)/2-ε-2*b-η^2/2) ≤ 
      ∑p∈F,((s+v p)/2-ε)*((p.2:ℝ)-p.1):=by
  have hEq:∑p∈F,((s+v p)/2-ε)*((p.2:ℝ)-p.1)=
      (s/2-ε)*(∑p∈F,((p.2:ℝ)-p.1))+(1/2)*(∑p∈F,v p*((p.2:ℝ)-p.1)):=by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp;ring
  rw [hEq]
  have h1:=mul_le_mul_of_nonneg_left hLength (by linarith : 0 ≤ s/2-ε)
  have h2:=mul_le_mul_of_nonneg_left hEntropy (by norm_num : (0:ℝ) ≤ 1/2)
  have hC: (s/2-ε)*(b*N) ≤ b*N:=by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (by linarith : s/2-ε≤1) (by positivity : 0≤b*N)
  nlinarith only [h1,h2,hC]

/-- Exact product lower bound using the real retained ratio at each
structured interval and arbitrary genuine parents. All omitted
blocks use only the elementary ratio ≥ 1, not a hidden gain. -/
theorem rwMulti_ratio_product {F:Finset (ℕ×ℕ)}{L:List ℕ}{T N J:ℕ}
    {s t ε b η c:ℝ} (v:(ℕ×ℕ) → ℝ) (I:(ℕ×ℕ) → ℕ) (r:ℕ → ℝ)
    (hF:∀p∈F,p.1 ≤ p.2) (hI:∀p∈F,I p < L.length) (hIinj:Set.InjOn I F)
    (hCard:F.card ≤ J) (hRat:∀j < L.length,1 ≤ r j)
    (hc:0 < c) (hc1:c ≤ 1) (hs:0 ≤ s) (hs1:s ≤ 1) (hε:0 ≤ ε) (hεs:ε ≤ s/2) (hb:0 ≤ b)
    (hLength:(N:ℝ)-b*N ≤ ∑p∈F,((p.2:ℝ)-p.1))
    (hEntropy:t*N-η^2*N-2*b*N ≤ ∑p∈F,v p*((p.2:ℝ)-p.1))
    (hLower:∀p∈F,c*(delta (T*(p.2-p.1)))^(-(s+v p)/2+ε) ≤ r (I p)):
    c^J*(delta (T*N))^(-(s+t)/2+ε+2*b+η^2/2) ≤ ∏j∈Finset.range L.length,r j:=by
  let a:=fun p:ℕ×ℕ=>((s+v p)/2-ε)*((p.2:ℝ)-p.1)
  have hEntropy':(N:ℝ)*((s+t)/2-ε-2*b-η^2/2) ≤ ∑p∈F,a p:=
    rwMulti_entropy_exponent F N s t ε b η v hs hs1 hε hεs hb hLength hEntropy
  have hPowEq:∀p∈F,(delta (T*(p.2-p.1)))^(-(s+v p)/2+ε)=(2:ℝ)^((T:ℝ)*a p):=by
    intro p hp
    rw [delta_rpow,Nat.cast_mul,Nat.cast_sub (hF p hp)]
    congr 1;dsimp[a];ring
  have hProd:∏p∈F,c*(delta (T*(p.2-p.1)))^(-(s+v p)/2+ε)=
      c^F.card*(2:ℝ)^((T:ℝ)*(∑p∈F,a p)):=by
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_congr rfl hPowEq,
      ←Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2),←Finset.mul_sum]
  have hPow: (delta (T*N))^(-(s+t)/2+ε+2*b+η^2/2) ≤ (2:ℝ)^((T:ℝ)*(∑p∈F,a p)):=by
    rw [delta_rpow,Nat.cast_mul]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h:=mul_le_mul_of_nonneg_left hEntropy' (Nat.cast_nonneg T)
    convert h using 1 <;> ring
  have hC:c^J ≤ c^F.card:=pow_le_pow_of_le_one hc.le hc1 hCard
  have hFR:∏p∈F,r (I p)=∏j∈F.image I,r j:=(Finset.prod_image hIinj).symm
  have hSub:F.image I⊆Finset.range L.length:=by
    intro j hj
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (hI p hp)
  calc
    _ ≤ c^F.card*(2:ℝ)^((T:ℝ)*(∑p∈F,a p)):=mul_le_mul hC hPow (Real.rpow_nonneg (delta_pos (T*N)).le _) (pow_nonneg hc.le _)
    _ = ∏p∈F,c*(delta (T*(p.2-p.1)))^(-(s+v p)/2+ε):=hProd.symm
    _ ≤ ∏p∈F,r (I p):=Finset.prod_le_prod₀ (fun p hp=>mul_nonneg hc.le (Real.rpow_nonneg (delta_pos _).le _)) hLower
    _ = _:=hFR
    _ ≤ _:=Finset.prod_le_prod_of_subset_of_one_le₀ hSub (fun j hj=>zero_le_one.trans (hRat j (Finset.mem_range.mp (hSub hj)))) (fun j hj _=>hRat j (Finset.mem_range.mp hj))

end
end R532.OS29
