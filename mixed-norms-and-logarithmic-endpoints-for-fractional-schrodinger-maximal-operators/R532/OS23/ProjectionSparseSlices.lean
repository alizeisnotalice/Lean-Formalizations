module
public import R532.OS23.ProjectionLocalNumerics

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

theorem delta_rpow_depth_compare {n d:ℕ}{e a:ℝ}(h:a*n ≤ e*d):
    (delta d)^e ≤ (delta n)^a:=by
  rw [delta_rpow,delta_rpow]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [h])

theorem choose_block_depth {w m d:ℕ}(hw:0<w)(hd:d ≤ w*m):
    ∃b:ℕ,b ≤ w*m ∧ b ≤ d+4 ∧ d+4-b ≤ w+4 ∧ ∃ j ≤ m,w*m-b=w*j:=by
  let u:=min m ((d+4)/w)
  let b:=w*u
  have hu:u ≤ m:=min_le_left _ _
  have hu':u ≤ (d+4)/w:=min_le_right _ _
  have hb:b ≤ w*m:=Nat.mul_le_mul_left _ hu
  have hb':b ≤ d+4:=(Nat.le_div_iff_mul_le hw).mp hu' |> fun h=>by simpa [b,mul_comm] using h
  have hRem:d+4-b ≤ w+4:=by
    by_cases h:m ≤ (d+4)/w
    · have he:u=m:=min_eq_left h
      dsimp [b];rw [he];omega
    · have he:u=(d+4)/w:=min_eq_right (le_of_lt (lt_of_not_ge h))
      have hh:=Nat.mod_add_div (d+4) w
      have hm:=Nat.mod_lt (d+4) hw
      dsimp [b];rw [he];omega
  refine ⟨b,hb,hb',hRem,m-u,Nat.sub_le _ _,?_⟩
  dsimp [b]
  exact (Nat.mul_sub_left_distrib w m u).symm

/-- Theorem 4.19 actual discrete upgrade: every pair of widely
separated scales, and a mean over all original uniformly branched
directions, with genuine point support. -/
theorem actual_projection_sparse_slices {w m l:ℕ}{s t σ e ε W:ℝ}
    (hw:0<w)(hs:0 ≤ s)(hs1:s ≤ 1)(ht:0 ≤ t)(ht2:t ≤ 2)(hσ:σ ≤ 1)
    (he:0<e)(hε:0<ε)(hW:0 ≤ W)
    (hGap:30*ε*(w*m:ℕ) ≤ e*l)
    (hConst:256 ≤ (delta (w*m))^(-ε))
    (hConstA:2*(2:ℝ)^(w+4) ≤ (delta (w*m))^(-ε))
    (hPoly:257*((w*m+1:ℕ):ℝ)^2 ≤ (delta (w*m))^(-ε))
    (hInd:∀d ≥ l,ProjectionAt (d+4) s t σ e (W+(2:ℝ)^(w+4)))
    {P:Finset GridPoint}(hBox:∀p∈P,inBox (w*m) p)(hReg:regularCover (w*m) t ((delta (w*m))^(-ε)) P)
    (D:Finset GridPoint)(hDbox:∀x∈D,inBox (w*m) x)(hD:horizontalGrid D)
    (hU:∀j ≤ m,branchUniformAt D (w*j))(hNC:lineNC (delta (w*m)) s ((delta (w*m))^(-ε)) (physicalDirections (w*m) D)):
    ∑x∈D,((allLocalHigh (w*m) l (gridX (delta (w*m)) x) W σ P).card:ℝ) ≤ 
      (delta (w*m))^(-t+16*ε)*D.card:=by
  let N:=w*m
  let β:=delta N
  let K:=β^(-ε)
  let a:=β^(20*ε)
  let A:=(2:ℝ)^(w+4)
  let B:=257*β^(-t+17*ε)
  have hβ:0<β:=delta_pos N
  have hβ1:β ≤ 1:=delta_le_one N
  have hK:1 ≤ K:=Real.one_le_rpow_of_pos_of_le_one_of_nonpos hβ hβ1 (by linarith)
  have ha:0<a:=Real.rpow_pos_of_pos hβ _
  have hB:0 ≤ B:=mul_nonneg (by norm_num) (Real.rpow_nonneg hβ.le _)
  have hPow (x y:ℝ)(h:x ≤ y):β^y ≤ β^x:=Real.rpow_le_rpow_of_exponent_ge hβ hβ1 h
  have hMean:=allLocalHigh_mean (n:=N) (l:=l) (θ:=gridX β) (W:=W) (σ:=σ) D P hB (fun j hj k hk=>?_ )
  · apply hMean.trans
    change ((N+1:ℕ):ℝ)^2*(257*β^(-t+17*ε))*D.card ≤ _
    calc
      _ = (257*((N+1:ℕ):ℝ)^2)*β^(-t+17*ε)*D.card:=by ring
      _  ≤  K*β^(-t+17*ε)*D.card:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPoly (Real.rpow_nonneg hβ.le _)) (by positivity)
      _ = _:=by dsimp [K,β,N];rw [←Real.rpow_add (delta_pos _)];congr 2;ring
  · let d:=j-k
    have hd:j=k+d:=by dsimp [d];omega
    have hdl:l ≤ d:=by dsimp [d];omega
    have hdN:d ≤ N:=by dsimp [d];omega
    obtain ⟨b,hb,hbl,hGapB,u,hu,hbu⟩:=choose_block_depth hw hdN
    have hUb:branchUniformAt D (N-b):=by rw [hbu];exact hU u hu
    have hCompare:(delta d)^e ≤ β^(30*ε):=delta_rpow_depth_compare (hGap.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hdl) he.le))
    have hCompare':β^(-30*ε) ≤ (delta (d+4))^(-e):=by
      apply delta_rpow_depth_compare
      have hh:(30*ε)*(N:ℝ) ≤ e*(d:ℝ):=hGap.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hdl) he.le)
      push_cast;linarith only [hh,mul_nonneg he.le (show 0 ≤ (4:ℝ) by norm_num)]
    have hKbudget:256*K ≤ (delta (d+4))^(-e):=by
      calc
        _  ≤  K*K:=mul_le_mul_of_nonneg_right hConst (by positivity)
        _ = β^(-2*ε):=by dsimp [K];rw [←Real.rpow_add hβ];congr 1;ring
        _  ≤  β^(-30*ε):=hPow _ _ (by linarith)
        _  ≤  _:=hCompare'
    have hAupper:(2:ℝ)^(d+4-b) ≤ A:=pow_le_pow_right₀ (by norm_num) hGapB
    have hKdiv:0 ≤ 2*K/a:=div_nonneg (mul_nonneg (by norm_num) (by linarith)) ha.le
    have hDirBudget:(2:ℝ)^(d+4-b)*(2*K/a) ≤ (delta (d+4))^(-e):=by
      calc
        _  ≤  A*(2*K/a):=mul_le_mul_of_nonneg_right hAupper hKdiv
        _ = (2*A)*(K/a):=by ring
        _  ≤  K*(K/a):=mul_le_mul_of_nonneg_right hConstA (div_nonneg (by linarith) ha.le)
        _ = β^(-22*ε):=by dsimp [K,a];rw [←Real.rpow_sub hβ,←Real.rpow_add hβ];congr 1;ring
        _  ≤  β^(-30*ε):=hPow _ _ (by linarith)
        _  ≤  _:=hCompare'
    have hSnap:delta b ≤ A*delta (d+4):=by
      have hh:=grid_delta_ratio hbl
      rw [(div_eq_iff (delta_pos _).ne').mp hh]
      exact mul_le_mul_of_nonneg_right hAupper (delta_pos _).le
    have hPair:=projection_local_pair_bound (N:=N) (n:=N) (k:=k) (d:=d) (b:=b) (s:=s) (t:=t) (σ:=σ) (e:=e)
      (K:=K) (a:=a) (A:=A) (W:=W) (by omega) hb hbl hs hs1 ht ht2 hσ he.le hK hW ha
      hKbudget hDirBudget hSnap (hInd d hdl) hBox hReg D hDbox hD hUb hNC
    have hNumeric:K^2*β^(-t)*(256*(delta d)^e+a*K) ≤ B:=by
      calc
        _  ≤  K^2*β^(-t)*(256*β^(30*ε)+a*K):=mul_le_mul_of_nonneg_left
          (add_le_add_left (mul_le_mul_of_nonneg_left hCompare (by norm_num)) _) (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hβ.le _))
        _ = 256*β^(-t+28*ε)+β^(-t+17*ε):=by
          dsimp [K,a]
          rw [←Real.rpow_natCast,←Real.rpow_mul hβ.le]
          have h₁:β^(-ε*(2:ℝ))*β^(-t)*β^(30*ε)=β^(-t+28*ε):=by rw [←Real.rpow_add hβ,←Real.rpow_add hβ];congr 1;ring
          have h₂:β^(-ε*(2:ℝ))*β^(-t)*β^(20*ε)*β^(-ε)=β^(-t+17*ε):=by rw [←Real.rpow_add hβ,←Real.rpow_add hβ,←Real.rpow_add hβ];congr 1;ring
          norm_num; rw [←h₁,←h₂];ring
        _  ≤  _:=by
          dsimp [B]
          have hh:=mul_le_mul_of_nonneg_left (hPow (-t+17*ε) (-t+28*ε) (by linarith)) (show 0 ≤ (256:ℝ) by norm_num)
          linarith only [hh]
    rw [hd]
    change (∑x∈D,((localHighLift N (k+d) k (gridX β x) W (16*(delta (k+d-k))^(-σ)) P).card:ℝ)) ≤ _
    rw [show k+d-k=d by omega]
    exact hPair.trans (mul_le_mul_of_nonneg_right hNumeric (by positivity))

end
end R532.OS23
