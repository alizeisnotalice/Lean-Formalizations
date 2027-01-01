module
public import R587.ActualBallInterpolation
@[expose] public section
noncomputable section
namespace R587
open Set
set_option maxHeartbeats 1000000

theorem ballBounds_extend_above_two (S:ℕ→ℝ→Set ℝ){d:ℝ}(hd:0<d)
    (hNonneg:∀ N p C,C∈S N p→0≤C)
    (hTwo:∀N,1∈S N 2)(hTwoLower:∀N C,C∈S N 2→1≤C)
    (hLow:∀ p:ℝ,2<p→p≤4→∃ c:ℝ,0<c∧∃N₀:ℕ,∀ N≥N₀,∀ C∈S N p,c*(N:ℝ)^((1/2-1/p)/d)≤C)
    (hInter:∀N p t C,4<p→t∈Ioo (0:ℝ) 1→(1-t)/2+t/p=1/4→C∈S N p→C^t∈S N 4)
    (p:ℝ)(hp:2≤p):
    ∃ c:ℝ,0<c∧∃N₀:ℕ,∀N≥N₀,∀C∈S N p,c*(N:ℝ)^((1/2-1/p)/d)≤C:=by
  rcases eq_or_lt_of_le hp with h|h
  · subst p
    refine ⟨1,by norm_num,0,?_⟩
    intro N hN C hC
    simpa using hTwoLower N C hC
  · by_cases h4:p≤4
    · exact hLow p h h4
    · have hp4:4<p:=lt_of_not_ge h4
      let γ:=1/2-1/p
      have hγ:1/4<γ:=by
        have H:1/p<1/4:=one_div_lt_one_div_of_lt (by norm_num:0<(4:ℝ)) hp4
        unfold γ;linarith
      have hγ₀:0<γ:=by linarith
      let t:=1/(4*γ)
      have ht:t∈Ioo (0:ℝ) 1:=⟨by unfold t;positivity,(div_lt_iff₀ (by positivity:0<4*γ)).mpr (by linarith)⟩
      have hpt:(1-t)/2+t/p=1/4:=by
        have htγ:t*γ=1/4:=by dsimp [t];field_simp
        calc
          (1-t)/2+t/p=1/2-t*γ:=by unfold γ;ring
          _=1/4:=by rw [htγ];norm_num
      obtain ⟨c,hc,N₀,H⟩:=hLow 4 (by norm_num) le_rfl
      refine ⟨c^(1/t),by positivity,N₀,?_⟩
      intro N hN C hC
      have H' := H N hN (C^t) (hInter N p t C hp4 ht hpt hC)
      have hN':0≤c*(N:ℝ)^((1/2-1/(4:ℝ))/d):=by positivity
      have Hpow:=Real.rpow_le_rpow hN' H' (by positivity:0≤1/t)
      rw [Real.mul_rpow hc.le (by positivity),←Real.rpow_mul (Nat.cast_nonneg N),
        ←Real.rpow_mul (hNonneg N p C hC),mul_one_div_cancel ht.1.ne',Real.rpow_one] at Hpow
      have he:((1/2-1/(4:ℝ))/d)*(1/t)=(1/2-1/p)/d:=by dsimp [t,γ];field_simp;ring
      rwa [he] at Hpow

theorem ballBounds_extend_all (S:ℕ→ℝ→Set ℝ){d:ℝ}(hd:0<d)
    (hNonneg:∀ N p C,C∈S N p→0≤C)
    (hTwo:∀N,1∈S N 2)(hTwoLower:∀N C,C∈S N 2→1≤C)
    (hLow:∀ p:ℝ,2<p→p≤4→∃ c:ℝ,0<c∧∃N₀:ℕ,∀ N≥N₀,∀ C∈S N p,c*(N:ℝ)^((1/2-1/p)/d)≤C)
    (hInter:∀N p t C,4<p→t∈Ioo (0:ℝ) 1→(1-t)/2+t/p=1/4→C∈S N p→C^t∈S N 4)
    (hDual:∀N p q C,1<p→1<q→1/p+1/q=1→C∈S N p→C∈S N q)
    (p:ℝ)(hp:1<p):
    ∃ c:ℝ,0<c∧∃N₀:ℕ,∀N≥N₀,∀C∈S N p,c*(N:ℝ)^(|1/p-1/2|/d)≤C:=by
  by_cases h:2≤p
  · obtain ⟨c,hc,N₀,H⟩:=ballBounds_extend_above_two S hd hNonneg hTwo hTwoLower hLow hInter p h
    refine ⟨c,hc,N₀,?_⟩
    intro N hN C hC
    rw [abs_of_nonpos (by apply sub_nonpos.mpr;exact one_div_le_one_div_of_le (by norm_num:0<(2:ℝ)) h),
      neg_sub]
    exact H N hN C hC
  · let q:=p/(p-1)
    have hq:2<q:=(lt_div_iff₀ (by linarith:0<p-1)).mpr (by linarith)
    have hpq:1/p+1/q=1:=by dsimp [q];field_simp;ring
    obtain ⟨c,hc,N₀,H⟩:=ballBounds_extend_above_two S hd hNonneg hTwo hTwoLower hLow hInter q hq.le
    refine ⟨c,hc,N₀,?_⟩
    intro N hN C hC
    have hE:|1/p-1/2|=1/2-1/q:=by
      have H:1/2≤1/p:=one_div_le_one_div_of_le (by linarith:0<p) (le_of_not_ge h)
      rw [abs_of_nonneg (sub_nonneg.mpr H)]
      linarith
    rw [hE]
    exact H N hN C (hDual N p q C hp (by linarith) hpq hC)

end R587
