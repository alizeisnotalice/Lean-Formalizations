module
public import R532.ActualRWUniformRatio

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 4200000

theorem rwMulti_reference_base_exp (T N:ℕ)(u:ℝ):
    ((2^T:ℕ):ℝ)^(u*(N:ℝ))=(delta (T*N))^(-u):=by
  rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]
  rw [delta_rpow,Nat.cast_mul]
  congr 1;ring

/-- True uniform reference selection with upper total cardinal bound
and inherited parent density, suitable for the actual adaptive branch
profile. No actual input point count is required to be exact. -/
theorem rw_actual_uniform_reference {T N:ℕ}{t A ρ η:ℝ}
    (ht:0 < t)(ht2:t < 2)(hA:1 ≤ A)(hρ:0 < ρ)(hη:0 < η)
    (hWeight:((2*(2*T+1):ℕ):ℝ) ≤ (delta T)^(-ρ))
    (hNCcost:113400*A*(delta (T*N))^(-ρ) ≤ (delta (T*N))^(-η^2))
    (hMasscost:(35:ℝ) ≤ (delta (T*N))^(-η^2))
    (P:Finset GridPoint)(hP:P.Nonempty)(hBox:∀p∈P,inBox (T*N) p)
    (hPnc:pointNC (delta (T*N)) t A P):
    ∃Q⊆P,Q.Nonempty∧(∀j ≤ N,R532.rwUniformAt Q ((2^T)^(N-j)))∧
      (Q.card:ℝ) ≤ ((2^T:ℕ):ℝ)^((t+η^2)*N)∧
      ∀j ≤ N,∀q:GridPoint,((Q.filter (fun p=> R532.rwParent ((2^T)^(N-j)) p=q)).card:ℝ) ≤ (delta (T*N))^(-η^2)*(R532.rwScale (2^T) j)^t*Q.card:=by
  obtain ⟨P₀,hP₀,hP₀pos,hP₀Lo,hP₀Up,hP₀nc⟩:=rw_actual_reference_thinning ht ht2 hA P hP hBox hPnc
  obtain ⟨Q,hQ,hQpos,hMass,hQU⟩:=actual_branch_uniform_tree T N P₀ hP₀pos
  have hQMass:(P₀.card:ℝ) ≤ (delta (T*N))^(-ρ)*Q.card:=by
    have H:(P₀.card:ℝ) ≤ ((2*(2*T+1):ℕ):ℝ)^N*Q.card:=by exact_mod_cast hMass
    apply H.trans
    have H':((2*(2*T+1):ℕ):ℝ)^N ≤ ((delta T)^(-ρ))^N:=pow_le_pow_left₀ (by positivity) hWeight N
    have he:((delta T)^(-ρ))^N=(delta (T*N))^(-ρ):=by
      rw [delta_rpow_nat_pow,delta_rpow,delta_rpow]
      congr 1
      push_cast
      ring
    rw [he] at H'
    exact mul_le_mul_of_nonneg_right H' (Nat.cast_nonneg _)
  have hQnc:pointNC (delta (T*N)) t ((delta (T*N))^(-η^2)) Q:=by
    have H:=pointNC_subset hQ (show 0 ≤ 113400*A by positivity)
      (fun r hr=> (delta_pos (T*N)).le.trans hr) hQMass hP₀nc
    exact pointNC_enlarge (delta_pos _) hNCcost H
  refine ⟨Q,hQ.trans hP₀,hQpos,?_,?_,?_⟩
  · intro j hj
    exact branch_uniform_peer (hQU (N-j) (Nat.sub_le _ _))
  · calc
      _ ≤ (P₀.card:ℝ):=by exact_mod_cast Finset.card_le_card hQ
      _ ≤ 35*(delta (T*N))^(-t):=hP₀Up
      _ ≤ (delta (T*N))^(-η^2)*(delta (T*N))^(-t):=
        mul_le_mul_of_nonneg_right hMasscost (Real.rpow_nonneg (delta_pos _).le _)
      _=_:=by rw [←Real.rpow_add (delta_pos _),rwMulti_reference_base_exp];congr 1;ring
  · intro j hj q
    have he:T*j+T*(N-j)=T*N:=by rw [←Nat.mul_add];congr;omega
    rw [branch_rw_parent,branch_rw_scale]
    have H:=branch_point_fiber_general (n:=T*j) (m:=T*(N-j))
      (Real.rpow_nonneg (delta_pos (T*N)).le (-η^2)) (by rwa [he]) q
    exact H

end
end R532.OS29
