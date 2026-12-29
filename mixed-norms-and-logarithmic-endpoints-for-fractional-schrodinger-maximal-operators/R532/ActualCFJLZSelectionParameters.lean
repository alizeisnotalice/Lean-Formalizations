module
public import R532.ActualCFJLZLexSelection
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators Classical

structure SelectionParameters where
  K:ℝ
  K_large:2 ≤ K
  L:ℕ
  L_large:2 ≤ L
  N:ℕ
  top_le:(L:ℝ)^N ≤ K
  top_next:K<(L:ℝ)^(N+1)
  m:ℕ
  m_pos:0<m
  ζ:ℝ
  ζ_pos:0<ζ
  ζ_small:ζ<1

def SelectionParameters.scale (p:SelectionParameters)(n:ℕ):ℝ:=(p.L:ℝ)^n
def SelectionParameters.scaleNat (p:SelectionParameters)(n:ℕ):ℕ:=p.L^n
def SelectionParameters.width (p:SelectionParameters)(n:ℕ):ℝ:=p.K^2/p.scale n
def SelectionParameters.step (p:SelectionParameters):ℝ:=3/(2*(p.m:ℝ))
def SelectionParameters.dim (p:SelectionParameters)(j:ℕ):ℝ:=(j:ℝ)*p.step
def SelectionParameters.b (p:SelectionParameters)(j:ℕ):ℝ:=(p.ζ/10)^(p.m-j)

theorem SelectionParameters.K_pos (p:SelectionParameters):0<p.K:=by linarith [p.K_large]
theorem SelectionParameters.L_pos (p:SelectionParameters):0<(p.L:ℝ):=by exact_mod_cast (show 0<p.L by have:=p.L_large;omega)
theorem SelectionParameters.L_one_le (p:SelectionParameters):1 ≤ (p.L:ℝ):=by exact_mod_cast (show 1 ≤ p.L by have:=p.L_large;omega)
theorem SelectionParameters.scale_pos (p:SelectionParameters)(n:ℕ):0<p.scale n:=pow_pos p.L_pos _
theorem SelectionParameters.scale_one_le (p:SelectionParameters)(n:ℕ):1 ≤ p.scale n:=one_le_pow₀ p.L_one_le
theorem SelectionParameters.scale_mono (p:SelectionParameters):Monotone p.scale:=
  fun _ _ h=>pow_le_pow_right₀ p.L_one_le h
theorem SelectionParameters.scale_le_K (p:SelectionParameters){n:ℕ}(hn:n ≤ p.N):p.scale n ≤ p.K:=
  (p.scale_mono hn).trans p.top_le
theorem SelectionParameters.scale_next (p:SelectionParameters)(n:ℕ):p.scale (n+1)=p.scale n*p.L:=pow_succ _ _
theorem SelectionParameters.scale_cast (p:SelectionParameters)(n:ℕ):((p.scaleNat n:ℕ):ℝ)=p.scale n:=by simp [SelectionParameters.scaleNat,SelectionParameters.scale]
theorem SelectionParameters.scaleNat_pos (p:SelectionParameters)(n:ℕ):0<p.scaleNat n:=by exact_mod_cast (p.scale_cast n ▸ p.scale_pos n)
theorem SelectionParameters.width_pos (p:SelectionParameters)(n:ℕ):0<p.width n:=div_pos (sq_pos_of_pos p.K_pos) (p.scale_pos _)
theorem SelectionParameters.step_pos (p:SelectionParameters):0<p.step:=by
  unfold SelectionParameters.step
  have h:0<(p.m:ℝ):=by exact_mod_cast p.m_pos
  positivity
theorem SelectionParameters.dim_nonneg (p:SelectionParameters)(j:ℕ):0 ≤ p.dim j:=mul_nonneg (Nat.cast_nonneg _) p.step_pos.le
theorem SelectionParameters.dim_top (p:SelectionParameters):p.dim p.m=3/2:=by
  unfold SelectionParameters.dim SelectionParameters.step
  have hm:(p.m:ℝ)≠0:=by exact_mod_cast p.m_pos.ne'
  field_simp [hm]
theorem SelectionParameters.dim_le (p:SelectionParameters){j:ℕ}(hj:j ≤ p.m):p.dim j ≤ 3/2 := by
  rw [←p.dim_top]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) p.step_pos.le
theorem SelectionParameters.dim_succ (p:SelectionParameters)(j:ℕ):p.dim (j+1)=p.dim j+p.step:=by
  unfold SelectionParameters.dim;push_cast;ring
theorem SelectionParameters.b_pos (p:SelectionParameters)(j:ℕ):0<p.b j:=by unfold SelectionParameters.b;positivity [p.ζ_pos]
theorem SelectionParameters.b_le_one (p:SelectionParameters)(j:ℕ):p.b j ≤ 1:=by
  unfold SelectionParameters.b
  exact pow_le_one₀ (by positivity [p.ζ_pos]) (by linarith [p.ζ_small])
theorem SelectionParameters.b_mono (p:SelectionParameters):Monotone p.b:=by
  intro i j hij
  unfold SelectionParameters.b
  exact pow_le_pow_of_le_one (by positivity [p.ζ_pos]) (by linarith [p.ζ_small]) (Nat.sub_le_sub_left hij _)
theorem SelectionParameters.b_top (p:SelectionParameters):p.b p.m=1:=by simp [SelectionParameters.b]
theorem SelectionParameters.b_prev (p:SelectionParameters){j:ℕ}(hj:0<j)(hj':j ≤ p.m):
    p.b (j-1)=(p.ζ/10)*p.b j:=by
  unfold SelectionParameters.b
  rw [show p.m-(j-1)=p.m-j+1 by omega,pow_succ,mul_comm]

/-- Choose the actual L-adic level whose side is between l and L l.
No integer level beyond the original tree is used. -/
theorem SelectionParameters.exists_comparable_width (p:SelectionParameters){l:ℝ}
    (hl:p.K ≤ l)(hl':l ≤ p.K^2):
    ∃n ≤ p.N,l ≤ p.width n ∧ p.width n ≤ p.L*l := by
  let X:=p.K^2/l
  have hl0:0<l:=p.K_pos.trans_le hl
  have hX1:1 ≤ X:=(le_div_iff₀ hl0).mpr (by simpa using hl')
  have hXK:X ≤ p.K:=by
    unfold X
    rw [div_le_iff₀ hl0]
    nlinarith only [mul_le_mul_of_nonneg_left hl p.K_pos.le]
  let S := (Finset.range (p.N+1)).filter (fun n=>p.scale n ≤ X)
  have hS:S.Nonempty:=⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simpa [SelectionParameters.scale] using hX1⟩⟩
  let n:=S.max' hS
  have hnS:n∈S:=Finset.max'_mem _ _
  have hN:n ≤ p.N:=by have h:=Finset.mem_range.mp (Finset.mem_filter.mp hnS).1;omega
  have hnX:p.scale n ≤ X:=(Finset.mem_filter.mp hnS).2
  have hnX':X < p.scale (n+1):=by
    by_cases h:n=p.N
    · rw [h]; exact hXK.trans_lt p.top_next
    · by_contra! HH
      have hmem:n+1∈S:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),HH⟩
      have H:=Finset.le_max' S (n+1) hmem
      change n+1 ≤ n at H
      omega
  refine ⟨n,hN,?_,?_⟩
  · unfold SelectionParameters.width
    rw [le_div_iff₀ (p.scale_pos n)]
    unfold X at hnX
    rw [le_div_iff₀ hl0] at hnX
    simpa [mul_comm] using hnX
  · unfold SelectionParameters.width
    rw [div_le_iff₀ (p.scale_pos n)]
    rw [p.scale_next] at hnX'
    unfold X at hnX'
    rw [div_lt_iff₀ hl0] at hnX'
    nlinarith only [hnX']

theorem SelectionParameters.levelCount_log (p:SelectionParameters):
    (p.N:ℝ) ≤ Real.log p.K/Real.log p.L := by
  have hL:1<(p.L:ℝ):=by exact_mod_cast (show 1<p.L by have:=p.L_large;omega)
  have hlog:0<Real.log p.L:=Real.log_pos hL
  have H:=Real.strictMonoOn_log.monotoneOn (show (p.L:ℝ)^p.N∈Ioi (0:ℝ) from p.scale_pos p.N)
    (show p.K∈Ioi (0:ℝ) from p.K_pos) p.top_le
  rw [Real.log_pow] at H
  apply (le_div_iff₀ hlog).mpr
  simpa [mul_comm] using H

theorem exists_selection_depth (K:ℝ)(hK:2 ≤ K)(L:ℕ)(hL:2 ≤ L):
    ∃N:ℕ,(L:ℝ)^N ≤ K ∧ K<(L:ℝ)^(N+1) := by
  have hl:1<(L:ℝ):=by exact_mod_cast (show 1<L by omega)
  have hp (n:ℕ): (n:ℝ)+1 ≤ (L:ℝ)^n := by
    induction n with
    | zero=>norm_num
    | succ n ih=>
      rw [pow_succ,Nat.cast_succ]
      have hh:(2:ℝ) ≤ L:=by exact_mod_cast hL
      have hn:0 ≤ (n:ℝ):=Nat.cast_nonneg _
      have H:=mul_le_mul ih hh (by norm_num : (0:ℝ)≤2) (by positivity :0≤(L:ℝ)^n)
      nlinarith
  let H:∃n:ℕ,K<(L:ℝ)^n:=by
    obtain ⟨n,hn⟩:=exists_nat_gt K
    exact ⟨n,hn.trans_le ((by linarith [Nat.cast_nonneg (α:=ℝ) n] : (n:ℝ)≤(n:ℝ)+1).trans (hp n))⟩
  let n:=Nat.find H
  have hn:K<(L:ℝ)^n:=Nat.find_spec H
  have hn0:0<n:=by
    by_contra! h
    have he:n=0:=by omega
    rw [he,pow_zero] at hn
    linarith
  refine ⟨n-1,?_,?_⟩
  · exact le_of_not_gt (Nat.find_min H (by omega : n-1<n))
  · rw [show n-1+1=n by omega]; exact hn

end R532.CFJLZSelection
