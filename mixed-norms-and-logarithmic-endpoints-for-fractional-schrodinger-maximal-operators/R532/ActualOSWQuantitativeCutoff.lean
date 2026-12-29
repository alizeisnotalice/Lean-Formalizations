module
public import R532.ActualOSWNumericMaster

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem osw_geometric_tail_exact (N:ℕ){η:ℝ} (hη:0 < η):
    Summable (fun l:ℕ=>2*(rwScale 2 (N+l))^η) ∧ 
    (∑'l:ℕ,2*(rwScale 2 (N+l))^η)=2*(rwScale 2 N)^η/(1-(2:ℝ)^(-η)):=by
  let q:ℝ:=(2:ℝ)^(-η)
  have hq:0 < q:=Real.rpow_pos_of_pos (by norm_num) _
  have hq1:q < 1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have he:∀l:ℕ,2*(rwScale 2 (N+l))^η=(2*q^N)*q^l:=by
    intro l;rw [oswScale_geo_rpow];change 2*q^(N+l)=_
    rw [pow_add];ring
  constructor
  · simp_rw [he]
    exact (summable_geometric_of_lt_one hq.le hq1).mul_left _
  · simp_rw [he]
    rw [tsum_mul_left,tsum_geometric_of_lt_one hq.le hq1,oswScale_geo_rpow]
    rfl

/-- Dyadic cutoff with genuine polynomial dependence on B, uniformly
over every B ≥ 2. The exponent Q depends only on fixed powers and
the fixed absolute cutoff. -/
theorem osw_master_cutoff {H g:ℝ} (hH:0 < H) (hg:0 < g) (N₀:ℕ):
    ∃Q:ℕ,0 < Q ∧ ∀B:ℝ,2 ≤ B → ∃N ≥ N₀,
      B^(-(Q:ℝ))/2 ≤ rwScale 2 N ∧ rwScale 2 N ≤ B^(-(Q:ℝ)) ∧ 
      ∀n ≥ N,H*B^4*(rwScale 2 n)^g < 1:=by
  have hLim:Tendsto (fun q:ℕ=>H*16*(rwScale 2 q)^g) atTop (𝓝 0):=by
    simpa only [mul_zero] using tendsto_const_nhds.mul (oswScale_rpow_tendsto hg)
  obtain ⟨J,hJ⟩:=eventually_atTop.mp (hLim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  let Q:=max (N₀+1) (max J (⌈4/g⌉₊+1))
  have hQ:0 < Q:=by dsimp[Q];omega
  have hQJ:J ≤ Q:=(le_max_left J _).trans (le_max_right _ _)
  have hQ0:N₀+1 ≤ Q:=le_max_left _ _
  have hQg:4 ≤ (Q:ℝ)*g:=by
    have h1:4/g ≤ (⌈4/g⌉₊:ℝ):=Nat.le_ceil _
    have h2:(⌈4/g⌉₊:ℝ) ≤ Q:=by
      exact_mod_cast (Nat.le_succ _).trans ((le_max_right J _).trans (le_max_right _ _))
    exact (div_le_iff₀ hg).1 (h1.trans h2)
  refine ⟨Q,hQ,?_⟩
  intro B hB
  have hBp:0 < B:=by linarith
  have hB1:1 ≤ B:=by linarith
  let r:=B^(-(Q:ℝ))/2
  have hr:0 < r:=by positivity
  have hPow:B^(-(Q:ℝ)) ≤ (2:ℝ)^(-(Q:ℝ)):=Real.rpow_le_rpow_of_nonpos (by norm_num) hB (neg_nonpos.mpr (Nat.cast_nonneg Q))
  have hPow':B^(-(Q:ℝ)) ≤ rwScale 2 Q:=by
    apply hPow.trans_eq
    rw [Real.rpow_neg (by norm_num),Real.rpow_natCast,rwScale]
    norm_num
  have hr1:r ≤ 1:=by
    dsimp[r]
    have h: B^(-(Q:ℝ)) ≤ 1:=Real.rpow_le_one_of_one_le_of_nonpos hB1 (neg_nonpos.mpr (Nat.cast_nonneg Q))
    linarith
  obtain ⟨N,hN,hN'⟩:=oswDyadic_cover hr hr1
  have hUpper:rwScale 2 N ≤ B^(-(Q:ℝ)):=hN'.trans_eq (by dsimp[r];ring)
  have hN0:N ≥ N₀:=by
    by_contra! hBad
    have hH:=rwScale_decreasing (show N ≤ N₀ by omega)
    have H:=hH.trans (hUpper.trans (hPow'.trans (rwScale_decreasing hQ0)))
    have he:rwScale 2 (N₀+1)=rwScale 2 N₀/2:=by unfold rwScale;rw [pow_succ];norm_num [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
    rw [he] at H
    linarith [rwScale_pos (by norm_num : 0 < 2) N₀]
  refine ⟨N,hN0,hN,hUpper,?_⟩
  intro n hn
  have hD:rwScale 2 n ≤ B^(-(Q:ℝ)):=(rwScale_decreasing hn).trans hUpper
  have hDg: (rwScale 2 n)^g ≤ (B^(-(Q:ℝ)))^g:=Real.rpow_le_rpow (rwScale_pos (by norm_num) _).le hD hg.le
  have hT:B^(4-(Q:ℝ)*g) ≤ (2:ℝ)^(4-(Q:ℝ)*g):=Real.rpow_le_rpow_of_nonpos (by norm_num) hB (by linarith)
  have hEq:B^4*(B^(-(Q:ℝ)))^g=B^(4-(Q:ℝ)*g):=by
    rw [←Real.rpow_mul hBp.le,←Real.rpow_natCast,←Real.rpow_add hBp]
    congr 1 <;> ring
  have hEq':(2:ℝ)^(4-(Q:ℝ)*g)=16*(rwScale 2 Q)^g:=by
    rw [show 4-(Q:ℝ)*g=4+(-(Q:ℝ))*g by ring,Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    rw [show (2:ℝ)^(4:ℝ)=16 by norm_num,Real.rpow_neg (by norm_num),Real.rpow_natCast,rwScale]
    norm_num
  calc
    _ ≤ H*(B^4*(B^(-(Q:ℝ)))^g):=by rw [mul_assoc];gcongr
    _ = H*B^(4-(Q:ℝ)*g):=by rw [hEq]
    _ ≤ H*(2:ℝ)^(4-(Q:ℝ)*g):=mul_le_mul_of_nonneg_left hT hH.le
    _ = H*16*(rwScale 2 Q)^g:=by rw [hEq'];ring
    _ < _:=hJ Q hQJ

/-- Quantitative cutoff for the full OSW proof: the large thinness
constant is at most a fixed power of B; no unspecified dependence
on variable Frostman, separation, or exceptional-mass constants. -/
theorem osw_quantitative_cutoff {s t η e:ℝ}
    (hs:0 ≤ s) (hs1:s ≤ 1) (hst:s < t) (ht2:t ≤ 2) (hη:0 < η)
    (hηt:14*η < t-s) (hE:5*η < e) (hLoss:6*η+14*η/(t-s) < e) (Nextra:ℕ):
    ∃p:ℝ,0 < p ∧ ∀B:ℝ,2 ≤ B → ∃N ≥ Nextra,
      (∀K C κ:ℝ,0 < K → 0 < C → 0 < κ → K ≤ B → C ≤ B → 1/κ ≤ B → 
        ∀n ≥ N,OSWCutoffNumeric n s t η e K C κ) ∧ 
      Summable (fun l:ℕ=>2*(rwScale 2 (N+l))^η) ∧ 
      (∑' l:ℕ,2*(rwScale 2 (N+l))^η) < 1/B ∧ 
      2/(rwScale 2 N)^(s+η) ≤ B^p:=by
  let S:Finset ℝ:={14*η/(t-s),t-s-3*η,5*η/2,η,e-η,e-5*η,e-6*η-14*η/(t-s)}
  have hS:S.Nonempty:=by exact ⟨η,by simp[S]⟩
  let g:=S.min' hS
  have hG:0 < g:=by
    have h:=Finset.min'_mem S hS
    change g∈S at h
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at h
    have h1:0 < 14*η/(t-s):=by positivity
    rcases h with h|h|h|h|h|h|h <;> rw [h] <;> linarith
  have hg1:g ≤ 14*η/(t-s):=Finset.min'_le S _ (by simp[S])
  have hg2:g ≤ t-s-3*η:=Finset.min'_le S _ (by simp[S])
  have hg3:g ≤ 5*η/2:=Finset.min'_le S _ (by simp[S])
  have hg4:g ≤ η:=Finset.min'_le S _ (by simp[S])
  have hg5:g ≤ e-η:=Finset.min'_le S _ (by simp[S])
  have hg6:g ≤ e-5*η:=Finset.min'_le S _ (by simp[S])
  have hg7:g ≤ e-6*η-14*η/(t-s):=Finset.min'_le S _ (by simp[S])
  let H:ℝ:=10^12+2/(1-(2:ℝ)^(-η))
  have hq:(2:ℝ)^(-η) < 1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hH:0 < H:=by dsimp[H];positivity
  have hH1:(10^12:ℝ) ≤ H:=by dsimp[H];exact le_add_of_nonneg_right (div_nonneg (by norm_num) (sub_nonneg.mpr hq.le))
  have hH2:2/(1-(2:ℝ)^(-η)) ≤ H:=by dsimp[H];linarith
  obtain ⟨Nlog,hNlog⟩:=eventually_atTop.mp ((oswScale_poly_tendsto (show 0 < 5*η/2 by positivity)).eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  obtain ⟨Q,hQ,hCut⟩:=osw_master_cutoff hH hG (max Nextra Nlog)
  refine ⟨2*(Q:ℝ)+3,by positivity,?_⟩
  intro B hB
  have hBp:0 < B:=by linarith
  have hB1:1 ≤ B:=by linarith
  obtain ⟨N,hN,hNlo,hNhi,hMaster⟩:=hCut B hB
  have hd:=rwScale_pos (by norm_num : 0 < 2) N
  have hd1:=rwScale_le_one (by norm_num : 1 ≤ 2) N
  obtain ⟨hSumm,hTailEq⟩:=osw_geometric_tail_exact N hη
  refine ⟨N,(le_max_left _ _).trans hN,?_,hSumm,?_,?_⟩
  · intro K C κ hK hC hκ hKB hCB hκB n hn
    have hLog:((n:ℝ)+3)^2*(rwScale 2 n)^(5*η/2) ≤ 1:=(hNlog n ((le_max_right _ _).trans (hN.trans hn))).le
    have hM: (10^12:ℝ)*B^4*(rwScale 2 n)^g < 1:=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH1 (by positivity)) (by positivity [rwScale_pos (by norm_num : 0 < 2) n])).trans_lt (hMaster n hn)
    exact osw_numeric_of_master n hs hs1 hst ht2 hη hK hC hκ hB hKB hCB hκB hG hg1 hg2 hg3 hg4 hg5 hg6 hg7 hLog hM
  · rw [hTailEq]
    apply (lt_div_iff₀ hBp).2
    calc
      _ = (2/(1-(2:ℝ)^(-η)))*B*(rwScale 2 N)^η:=by ring
      _ ≤ H*B^4*(rwScale 2 N)^g:=by
        have hBB:B ≤ B^4:=by simpa using pow_le_pow_right₀ hB1 (by norm_num : 1 ≤ 4)
        exact mul_le_mul (mul_le_mul hH2 hBB hBp.le hH.le)
          (Real.rpow_le_rpow_of_exponent_ge hd hd1 hg4) (Real.rpow_nonneg hd.le _) (by positivity)
      _ < _:=hMaster N le_rfl
  · have hExp:s+η ≤ 2:=by linarith
    have hPow:(rwScale 2 N)^2 ≤ (rwScale 2 N)^(s+η):=by
      rw [←Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge hd hd1 hExp
    have hR:0 < B^(-(Q:ℝ))/2:=by positivity
    calc
      _ ≤ 2/(rwScale 2 N)^2:=div_le_div_of_nonneg_left (by norm_num) (by positivity) hPow
      _ ≤ 2/(B^(-(Q:ℝ))/2)^2:=div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hR.le hNlo 2)
      _ = 8*B^(2*(Q:ℝ)):=by
        rw [Real.rpow_neg hBp.le,show 2*(Q:ℝ)=(Q:ℝ)*2 by ring,Real.rpow_mul hBp.le,Real.rpow_two]
        field_simp [(Real.rpow_pos_of_pos hBp (Q:ℝ)).ne'] <;> ring
      _ ≤ B^3*B^(2*(Q:ℝ)):=mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hB 3]) (by positivity)
      _ = _:=by rw [←Real.rpow_natCast,←Real.rpow_add hBp];congr 1 <;> ring

end
end R532
