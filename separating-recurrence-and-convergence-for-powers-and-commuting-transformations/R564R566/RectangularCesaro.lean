module
public import R564R566.RectangularSequence
@[expose] public section
noncomputable section
open Finset Filter
open scoped BigOperators Topology
namespace PTZ.R564R566

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def RectPlan.groupMean (R:RectPlan) (u:ℕ → ℕ → ℕ → E) (i t:ℕ) : E :=
  (R.b i:ℝ)⁻¹ • ∑s∈range (R.b i),u i t s

def RectPlan.cesaro (R:RectPlan) (u:ℕ → ℕ → ℕ → E) (N:ℕ) : E :=
  (N:ℝ)⁻¹ • ∑n∈range N,R.concat u n

theorem RectPlan.groupError_norm (R:RectPlan) (u:ℕ → ℕ → ℕ → E) (L:E) (i t:ℕ) :
    ‖∑s∈range (R.b i),(u i t s-L)‖ = (R.b i:ℝ)*‖R.groupMean u i t-L‖ := by
  have hB : 0 < (R.b i:ℝ) := by exact_mod_cast R.b_pos i
  have h : (∑s∈range (R.b i),(u i t s-L))=(R.b i:ℝ) • (R.groupMean u i t-L) := by
    rw [groupMean,smul_sub,smul_smul,mul_inv_cancel₀ hB.ne',one_smul,sum_sub_distrib,sum_const,card_range,Nat.cast_smul_eq_nsmul]
  rw [h,norm_smul,Real.norm_of_nonneg hB.le]

theorem RectPlan.stage_eventually (R:RectPlan) (K:ℕ) :
    ∀ᶠ N:ℕ in atTop,K ≤ R.stage N := by
  filter_upwards [eventually_ge_atTop (R.start K)] with N hN
  by_contra! h
  have h' := R.start_strict.monotone (show R.stage N+1 ≤ K by omega)
  have h'' := R.stage_lt N
  omega

theorem RectPlan.cesaro_converges (R:RectPlan) (u:ℕ → ℕ → ℕ → E) (L:E) (C:ℝ) (hC:0 ≤ C)
    (hb:∀ i t s,t < R.m i → s < R.b i → ‖u i t s‖ ≤ C)
    (hGroups:∀ ε>0,∃ K:ℕ,∀ i≥K,∀ t < R.m i,‖R.groupMean u i t-L‖ ≤ ε)
    (hRemainder:Tendsto (fun N:ℕ=>(R.b (R.stage N):ℝ)/(N:ℝ)) atTop (𝓝 0)) :
    Tendsto (R.cesaro u) atTop (𝓝 L) := by
  let C' := C+‖L‖
  have hC' : 0 ≤ C' := add_nonneg hC (norm_nonneg _)
  let d:=fun i t s=>u i t s-L
  have hd (i t s:ℕ) (ht:t < R.m i) (hs:s < R.b i) : ‖d i t s‖ ≤ C' :=
    (norm_sub_le _ _).trans (add_le_add (hb i t s ht hs) le_rfl)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K,hK⟩:=hGroups (ε/3) (by positivity)
  have hConst : Tendsto (fun N:ℕ=>(C'*(R.start K:ℝ))/(N:ℝ)) atTop (𝓝 0) := by
    have ht := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul ht
  have hRem : Tendsto (fun N:ℕ=>C'*((R.b (R.stage N):ℝ)/(N:ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hRemainder
  obtain ⟨N₁,hN₁⟩:=eventually_atTop.mp (hConst.eventually (gt_mem_nhds (show (0:ℝ)<ε/3 by positivity)))
  obtain ⟨N₂,hN₂⟩:=eventually_atTop.mp (hRem.eventually (gt_mem_nhds (show (0:ℝ)<ε/3 by positivity)))
  refine ⟨max 1 (max (R.start K) (max N₁ N₂)),?_⟩
  intro N hN
  have hNpos : 0 < N := by omega
  have hNreal : 0 < (N:ℝ) := by exact_mod_cast hNpos
  have hStage : K ≤ R.stage N := by
    by_contra! hn
    have h1 := R.start_strict.monotone (show R.stage N+1 ≤ K by omega)
    have h2:=R.stage_lt N
    omega
  have hgroup (i t:ℕ) (hi:K ≤ i) (ht:t < R.m i) :
      ‖∑s∈range (R.b i),d i t s‖ ≤ (R.b i:ℝ)*(ε/3) := by
    exact (R.groupError_norm u L i t).trans_le (mul_le_mul_of_nonneg_left (hK i hi t ht) (by positivity))
  have hrough (i t:ℕ) (ht:t < R.m i) :
      ‖∑s∈range (R.b i),d i t s‖ ≤ (R.b i:ℝ)*C' := by
    refine (norm_sum_le _ _).trans ?_
    have h := sum_le_sum (fun s hs=>hd i t s ht (mem_range.mp hs))
    simpa [nsmul_eq_mul] using h
  have hBlock (i:ℕ) :
      ‖∑t∈range (R.m i),∑s∈range (R.b i),d i t s‖ ≤
        (if i < K then (R.len i:ℝ)*C' else 0)+(R.len i:ℝ)*(ε/3) := by
    refine (norm_sum_le _ _).trans ?_
    by_cases hi:i < K
    · rw [if_pos hi]
      have h:=sum_le_sum (fun t ht=>hrough i t (mem_range.mp ht))
      have h' : (∑t∈range (R.m i),‖∑s∈range (R.b i),d i t s‖) ≤ (R.len i:ℝ)*C' := by
        simpa [RectPlan.len,nsmul_eq_mul,mul_assoc] using h
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (R.len i)) (show 0 ≤ ε/3 by positivity)]
    · rw [if_neg hi,zero_add]
      have h := sum_le_sum (fun t ht=>hgroup i t (by omega) (mem_range.mp ht))
      simpa [RectPlan.len,nsmul_eq_mul,mul_assoc] using h
  have hFull : ‖∑i∈range (R.stage N),∑t∈range (R.m i),∑s∈range (R.b i),d i t s‖ ≤
      (R.start K:ℝ)*C'+(R.start (R.stage N):ℝ)*(ε/3) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _=>hBlock i)).trans ?_)
    rw [sum_add_distrib,←sum_filter,←sum_mul,←sum_mul]
    have hFilt : ((range (R.stage N)).filter (fun j=>j < K))=range K := by ext j;simp;omega
    rw [hFilt,←Nat.cast_sum,←Nat.cast_sum]
    exact le_rfl
  have hG : ‖∑t∈range (R.groupAt N),∑s∈range (R.b (R.stage N)),d (R.stage N) t s‖ ≤
      ((R.groupAt N:ℝ)*(R.b (R.stage N):ℝ))*(ε/3) := by
    refine (norm_sum_le _ _).trans ?_
    have h:=sum_le_sum (fun t ht=>hgroup (R.stage N) t hStage
      (lt_trans (mem_range.mp ht) (R.groupAt_lt N)))
    simpa [nsmul_eq_mul,mul_assoc] using h
  have hPart : ‖∑s∈range (R.entryAt N),d (R.stage N) (R.groupAt N) s‖ ≤
      (R.b (R.stage N):ℝ)*C' := by
    refine (norm_sum_le _ _).trans ?_
    have hn:=sum_le_sum (fun s hs=>hd (R.stage N) (R.groupAt N) s (R.groupAt_lt N)
      ((mem_range.mp hs).trans (R.entryAt_lt N)))
    refine hn.trans ?_
    simp only [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (R.entryAt_lt N).le) hC'
  have hSum : ‖∑n∈range N,R.concat d n‖ ≤ (R.start K:ℝ)*C'+(N:ℝ)*(ε/3)+(R.b (R.stage N):ℝ)*C' := by
    rw [R.sum_partial d N]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hFull hG)) hPart) |>.trans ?_
    have hn : (R.start (R.stage N):ℝ)+(R.groupAt N:ℝ)*(R.b (R.stage N):ℝ) ≤ (N:ℝ) := by
      exact_mod_cast (show R.start (R.stage N)+R.groupAt N*R.b (R.stage N) ≤ N by
        have h := R.index_decomp N
        omega)
    linarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ ε/3 by positivity)]
  have hEq : R.cesaro u N-L=(N:ℝ)⁻¹ • ∑n∈range N,R.concat d n := by
    unfold RectPlan.cesaro
    have h1 (n:ℕ) : R.concat d n=R.concat u n-L := rfl
    simp_rw [h1]
    rw [sum_sub_distrib,sum_const,card_range,←Nat.cast_smul_eq_nsmul ℝ N L,smul_sub,smul_smul,inv_mul_cancel₀ hNreal.ne',one_smul]
  rw [dist_eq_norm,hEq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hNreal.le)]
  have hLast₁:=hN₁ N (by omega)
  have hLast₂:=hN₂ N (by omega)
  refine (mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr hNreal.le)).trans_lt ?_
  have hAlgebra :
      (N:ℝ)⁻¹*((R.start K:ℝ)*C'+(N:ℝ)*(ε/3)+(R.b (R.stage N):ℝ)*C')=
      C'*(R.start K:ℝ)/(N:ℝ)+ε/3+C'*((R.b (R.stage N):ℝ)/(N:ℝ)) := by field_simp <;> ring
  rw [hAlgebra]
  linarith

end PTZ.R564R566
