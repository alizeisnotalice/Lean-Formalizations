module

public import R450.FiniteSharpness

@[expose] public section
namespace R450
open Matrix Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*}[RCLike 𝕜]

def finiteRatios (𝕜:Type*)[RCLike 𝕜](d e r:ℕ):Set ℝ:=
  {a | ∃N:ℕ,∃T:Fin N→Matrix (Fin e) (Fin d) 𝕜,
    (∀i,(T i).rank≤r) ∧ 0<(phaseNorm T).toReal ∧ a=(cbNorm T).toReal/(phaseNorm T).toReal}

lemma phaseNorm_zero_iff {d e N:ℕ}(T:Fin N→Matrix (Fin e) (Fin d) 𝕜):
    (phaseNorm T).toReal=0 ↔ ∀i,T i=0:=by
  constructor
  · intro ht i
    have hPair (x:EuclideanSpace 𝕜 (Fin d)) (y:EuclideanSpace 𝕜 (Fin e)):
        inner 𝕜 y (matCLM (T i) x)=0:=by
      have H:=phase_pair_bound T x y
      rw [ht,zero_mul,zero_mul] at H
      exact norm_eq_zero.mp (le_antisymm ((Finset.single_le_sum (f:=fun j=>‖inner 𝕜 y (matCLM (T j) x)‖)
        (fun _ _=>norm_nonneg _) (Finset.mem_univ i)).trans H) (norm_nonneg _))
    have hCLM:matCLM (T i)=0:=by
      apply ContinuousLinearMap.ext
      intro x
      have h:=inner_self_eq_zero (𝕜:=𝕜) (x:=matCLM (T i) x)
      simpa using h.mp (hPair x (matCLM (T i) x))
    exact (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).injective (by simpa using hCLM)
  · intro h
    simp [phaseNorm,h]

lemma finite_cb_lt_top {d e r:ℕ}[NeZero d][NeZero e][NeZero r]
    {N:ℕ}(T:Fin N→Matrix (Fin e) (Fin d) 𝕜) (hR:∀i,(T i).rank≤r):
    cbNorm T<⊤:=(finite_sharp_upper T hR).trans_lt ENNReal.ofReal_lt_top

lemma sharp_witness_positive {d e r:ℕ}[NeZero d][NeZero e][NeZero r] (hd:r≤d) (he:r≤e)
    {δ:ℝ}(hδ:0<δ):
    ∃N:ℕ,∃T:Fin N→Matrix (Fin e) (Fin d) 𝕜,
      (∀i,(T i).rank≤r) ∧ 0<(phaseNorm T).toReal ∧
      (phaseNorm T).toReal≤frameAvg 𝕜 d e r+δ ∧ frameTrace d e r≤(cbNorm T).toReal:=by
  obtain ⟨N,T,hR,hC,hCB⟩:=finite_sharp_witness (𝕜:=𝕜) hd he hδ
  have hcbfin:=finite_cb_lt_top T hR
  have hB:=ENNReal.toReal_mono hcbfin.ne hCB
  rw [ENNReal.toReal_ofReal (frameTrace_pos (d:=d) (e:=e) (r:=r)).le] at hB
  have hupper:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hC
  rw [ENNReal.toReal_ofReal (add_nonneg (frameAvg_pos (𝕜:=𝕜) (d:=d) (e:=e) (r:=r)).le hδ.le)] at hupper
  have hcb:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (finite_sharp_upper T hR)
  have hS:0≤ sharpConst 𝕜 d e r:=by rw [sharpConst_eq_trace_avg];exact div_nonneg frameTrace_pos.le frameAvg_pos.le
  rw [ENNReal.toReal_ofReal (mul_nonneg hS ENNReal.toReal_nonneg)] at hcb
  have hCpos:0<(phaseNorm T).toReal:=by
    by_contra! hh
    have hh': (phaseNorm T).toReal=0:=le_antisymm hh ENNReal.toReal_nonneg
    rw [hh',mul_zero] at hcb
    linarith only [hcb,hB,frameTrace_pos (d:=d) (e:=e) (r:=r)]
  exact ⟨N,T,hR,hCpos,hupper,hB⟩

theorem finite_ratios_lub {d e r:ℕ}[NeZero d][NeZero e][NeZero r](hd:r≤d) (he:r≤e):
    IsLUB (finiteRatios 𝕜 d e r) (sharpConst 𝕜 d e r):=by
  have hM:0<frameAvg 𝕜 d e r:=frameAvg_pos
  have hR:0<frameTrace d e r:=frameTrace_pos
  refine ⟨?_,?_⟩
  · rintro a ⟨N,T,hRank,hC,rfl⟩
    have h:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (finite_sharp_upper T hRank)
    rw [ENNReal.toReal_ofReal (mul_nonneg (by rw [sharpConst_eq_trace_avg];positivity) hC.le)] at h
    exact (div_le_iff₀ hC).mpr h
  · intro c hc
    have H (δ:ℝ) (hδ:0<δ):frameTrace d e r≤c*(frameAvg 𝕜 d e r+δ) ∧ 0≤c:=by
      obtain ⟨N,T,hRank,hpos,hupper,hcb⟩:=sharp_witness_positive (𝕜:=𝕜) hd he hδ
      have hc':(cbNorm T).toReal/(phaseNorm T).toReal≤c:=hc ⟨N,T,hRank,hpos,rfl⟩
      have hcn:0≤c:=(div_nonneg ENNReal.toReal_nonneg hpos.le).trans hc'
      exact ⟨hcb.trans (((div_le_iff₀ hpos).mp hc').trans (mul_le_mul_of_nonneg_left hupper hcn)),hcn⟩
    rw [sharpConst_eq_trace_avg]
    apply (div_le_iff₀ hM).mpr
    by_contra! hh
    have hc0:0≤c:=(H 1 zero_lt_one).2
    let δ:ℝ:=(frameTrace d e r-c*frameAvg 𝕜 d e r)/(2*(c+1))
    have hden:0<2*(c+1):=by positivity
    have hδ:0<δ:=div_pos (sub_pos.mpr hh) hden
    have Hδ:frameTrace d e r≤c*(frameAvg 𝕜 d e r+δ):=(H δ hδ).1
    have hdeq:δ*(2*(c+1))=frameTrace d e r-c*frameAvg 𝕜 d e r:=by
      unfold δ
      exact div_mul_cancel₀ _ hden.ne'
    nlinarith [mul_nonneg hc0 hδ.le]

/-- The literal fixed-dimensional supremum over all nonzero finite families. -/
theorem finite_sharp_supremum {d e r:ℕ}[NeZero d][NeZero e][NeZero r](hd:r≤d) (he:r≤e):
    sSup (finiteRatios 𝕜 d e r)=sharpConst 𝕜 d e r:=(finite_ratios_lub hd he).sSup_eq

def uniformRatios (𝕜:Type*)[RCLike 𝕜](r:ℕ):Set ℝ:=
  {a | ∃d e:ℕ,0<d ∧ 0<e ∧ a∈finiteRatios 𝕜 d e r}

/-- The literal dimension-free supremum, with no upper bound on dimensions. -/
theorem uniform_sharp_supremum {r:ℕ}[NeZero r]:
    sSup (uniformRatios 𝕜 r)=uniformConst 𝕜 r:=by
  apply IsLUB.sSup_eq
  refine ⟨?_,?_⟩
  · rintro a ⟨d,e,hd,he,N,T,hRank,hC,rfl⟩
    letI:NeZero d:=⟨hd.ne'⟩
    letI:NeZero e:=⟨he.ne'⟩
    have h:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (uniform_finite_upper T hRank)
    have hU:0≤uniformConst 𝕜 r:=div_nonneg (Nat.cast_nonneg _) (mul_nonneg
      (gammaMean_pos 𝕜 (by norm_num)).le (gammaMean_pos 𝕜 (Nat.pos_of_ne_zero (NeZero.ne r))).le)
    rw [ENNReal.toReal_ofReal (mul_nonneg hU hC.le)] at h
    exact (div_le_iff₀ hC).mpr h
  · intro c hc
    have hD (n:ℕ):sharpConst 𝕜 (r+n) (r+n) r≤c:=by
      have hd:0<r+n:=by have:=Nat.pos_of_ne_zero (NeZero.ne r);omega
      letI:NeZero (r+n):=⟨hd.ne'⟩
      apply (finite_ratios_lub (𝕜:=𝕜) (d:=r+n) (e:=r+n) (r:=r) (by omega) (by omega)).2
      intro x hx
      exact hc ⟨r+n,r+n,hd,hd,hx⟩
    have hlim:= (radialRatio_limit 𝕜).comp (tendsto_add_atTop_nat r)
    have hlim':Tendsto (fun n:ℕ=>radialRatio 𝕜 (r+n)) atTop (𝓝 1):=by simpa [Function.comp_def,Nat.add_comm] using hlim
    have hU:Tendsto (fun n:ℕ=>sharpConst 𝕜 (r+n) (r+n) r) atTop (𝓝 (uniformConst 𝕜 r)):=by
      have H:= (hlim'.const_mul (r:ℝ)).mul hlim' |>.div_const (gammaMean 𝕜 1*gammaMean 𝕜 r)
      simpa [sharpConst,uniformConst] using H
    exact le_of_tendsto hU (Eventually.of_forall hD)

end
end R450
