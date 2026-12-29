module
public import R532.ActualAnnularIBPRepeated

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter
open scoped BigOperators ContDiff Topology Interval
noncomputable section

/-- The fixed smooth cutoff has genuinely uniform finite jets on the
whole line and vanishes near both integration endpoints. -/
theorem localFrequency_global_jets (N:ℕ):
    ∃B≥0,∀j≤N,∀x:ℝ,‖iteratedDeriv j localFrequencyCutoff x‖≤B:=by
  obtain ⟨B,hB,hJet⟩:=actualLocalCutoff_derivativeBound N
  refine ⟨B,hB,?_⟩
  intro j hj x
  by_cases hx:x∈Icc (-1:ℝ) 1
  · unfold localFrequencyCutoff
    rw[complex_cast_iterated_deriv actualLocalCutoff actualLocalCutoff_smooth j]
    simpa only[Complex.norm_real,Real.norm_eq_abs] using hJet j hj x hx
  · have H:localFrequencyCutoff=ᶠ[𝓝 x] 0:=by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
      by_contra! h
      exact hy (localFrequencyCutoff_support h)
    rw[H.iteratedDeriv_eq]
    simp [iteratedDeriv_const,hB]

theorem localFrequency_zero_end (x:ℝ)(hx:|x|≥1):localFrequencyCutoff=ᶠ[𝓝 x] 0:=by
  have H:x∉Icc (-(3/4):ℝ) (3/4):=by
    intro H;have H':|x|≤3/4:=abs_le.mpr H;linarith
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds H] with y hy
  unfold localFrequencyCutoff
  have H':actualLocalCutoff y=0:=by
    by_contra! h
    exact hy (Ioo_subset_Icc_self (actualLocalCutoff_support h))
  simp[H']

/-- Actual N-fold nonstationary phase for the compact local cutoff.
The constant is uniform over the entire original phase class,
and time may be as large as a fixed fraction of the spatial offset. -/
theorem annular_far_kernel (N:ℕ)(C:ℕ→ℝ)(c:ℝ)(hC:∀j,0≤C j):
    ∃M≥0,∀φ:ℝ→ℝ,ActualCFJLZPhaseClass C c φ→∀X T:ℝ,
      0 < |X|→2*max 1 (C 1)*|T|≤|X|→
      |X|^N*‖∫ξ in (-1:ℝ)..1,localFrequencyCutoff ξ*actualPhaseExp (fun ξ=>X*ξ+T*φ ξ) ξ‖≤M:=by
  obtain ⟨B,hB,hJet⟩:=localFrequency_global_jets N
  let L:ℝ:=2+∑j∈Finset.range (N+2),C j
  have hL:0≤L:=by dsimp[L];have H:=Finset.sum_nonneg (fun j (_:j∈Finset.range (N+2))=>hC j);linarith
  obtain ⟨M,hM,hIBP⟩:=annular_nonstationary_bound N B L (1/2) hB hL (by norm_num)
  refine ⟨M,hM,?_⟩
  intro φ hφ X T hX hXT
  let f:=phaseExtension φ
  let θ:=fun ξ:ℝ=>X*ξ+T*f ξ
  have hF:ContDiff ℝ ∞ f:=phaseExtension_smooth hφ.smooth
  have hΘ:ContDiff ℝ ∞ θ:=contDiff_const.mul contDiff_id |>.add (contDiff_const.mul hF)
  let U:=Ioo (-2:ℝ) 2
  have hU:IsOpen U:=isOpen_Ioo
  have hI:Icc (-1:ℝ) 1⊆U:=fun x hx=>⟨by linarith[hx.1],by linarith[hx.2]⟩
  let v:=fun ξ:ℝ=>(X+T*deriv f ξ) / |X|
  have hDf:ContDiff ℝ ∞ (deriv f):=contDiffOn_univ.mp (hF.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  have hv:ContDiff ℝ ∞ v:=(contDiff_const.add (contDiff_const.mul hDf)).div_const _
  have hp:∀ξ,((deriv θ ξ / |X|):ℂ)=(v ξ:ℂ):=by
    intro ξ
    have hD:HasDerivAt θ (X+T*deriv f ξ) ξ:=
      by
        change HasDerivAt ((fun x:ℝ=>X*x)+(fun x=>T*f x)) (X+T*deriv f ξ) ξ
        simpa only [id_eq,mul_one] using ((hasDerivAt_id ξ).const_mul X).add (((hF.differentiable (by simp)).differentiableAt (x:=ξ)).hasDerivAt.const_mul T)
    rw[hD.deriv]
    simp [v]
  have hTE:|T|  / |X| ≤1/2:=by
    have H:2*|T|≤|X|:=(mul_le_mul_of_nonneg_right (show 2≤2*max 1 (C 1) by linarith[le_max_left (1:ℝ) (C 1)]) (abs_nonneg _)).trans hXT
    exact (div_le_iff₀ hX).mpr (by linarith)
  have hTE1:|T| *C 1≤|X| /2:=by
    have H:=mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (C 1)) (abs_nonneg T)
    nlinarith
  have hDer(ξ:ℝ)(hx:ξ∈U)(j:ℕ):|iteratedDeriv j f ξ|≤C j:=by
    have H:=phaseExtension_eq_nhds φ ((abs_lt.mpr hx).trans (by norm_num))
    rw[H.iteratedDeriv_eq]
    exact hφ.bounds j ξ ⟨by linarith[hx.1],by linarith[hx.2]⟩
  have hvLow:∀ξ∈U,1/2≤‖(v ξ:ℂ)‖:=by
    intro ξ hx
    have H:=hDer ξ hx 1
    rw[iteratedDeriv_one] at H
    have hT:|T*deriv f ξ|≤|X| /2:=by rw[abs_mul];exact (mul_le_mul_of_nonneg_left H (abs_nonneg _)).trans hTE1
    have H1:|X| ≤|X+T*deriv f ξ|+|T*deriv f ξ|:=by
      have H2:=abs_add_le (X+T*deriv f ξ) (-(T*deriv f ξ))
      rw[abs_neg,add_neg_cancel_right] at H2
      exact H2
    rw[Complex.norm_real,Real.norm_eq_abs]
    unfold v
    rw[abs_div,abs_abs]
    exact (le_div_iff₀ hX).mpr (by linarith)
  have hvJet:∀j≤N,∀ξ∈U,‖iteratedDeriv j (fun x=>(v x:ℂ)) ξ‖≤L:=by
    intro j hj ξ hx
    rw[complex_cast_iterated_deriv v hv,Complex.norm_real,Real.norm_eq_abs]
    have hCj(k:ℕ)(hk:k≤N+1):C k≤∑i∈Finset.range (N+2),C i:=
      Finset.single_le_sum (f:=C) (fun i _=>hC i) (Finset.mem_range.mpr (by omega))
    by_cases h0:j=0
    · subst j
      rw[iteratedDeriv_zero]
      unfold v
      rw[abs_div,abs_abs]
      have H:=hDer ξ hx 1
      rw[iteratedDeriv_one] at H
      have hT:|T*deriv f ξ|≤|X| /2:=by rw[abs_mul];exact (mul_le_mul_of_nonneg_left H (abs_nonneg _)).trans hTE1
      have H':|X+T*deriv f ξ|≤|X|+|X| /2:=(abs_add_le _ _).trans (by linarith)
      have Hb:|X+T*deriv f ξ|  / |X| ≤2:=(div_le_iff₀ hX).mpr (by linarith)
      exact Hb.trans (by dsimp[L];have HS:=Finset.sum_nonneg (fun i (_:i∈Finset.range (N+2))=>hC i);linarith)
    · unfold v
      rw[iteratedDeriv_div_const]
      change abs (iteratedDeriv j ((fun _:ℝ=>X)+(fun x=>T*deriv f x)) ξ / abs X)≤L
      rw[iteratedDeriv_add contDiffAt_const
        ((contDiff_const.mul hDf).contDiffAt.of_le (by simp)),
        iteratedDeriv_const_mul_field,iteratedDeriv_const]
      simp only [h0,if_false,zero_add,←iteratedDeriv_succ',abs_div,abs_mul,abs_abs]
      have H:=hDer ξ hx (j+1)
      have HB:(|T| *|iteratedDeriv (j+1) f ξ|) / |X| ≤C (j+1):=by
        rw[mul_comm,mul_div_assoc]
        exact (mul_le_mul (hDer ξ hx _) (hTE.trans (by norm_num)) (div_nonneg (abs_nonneg _) hX.le) (hC _)).trans_eq (mul_one _)
      exact HB.trans (by dsimp[L];have H':=hCj (j+1) (by omega);linarith)
  have H:=hIBP U hU hI θ hΘ.contDiffOn localFrequencyCutoff localFrequencyCutoff_smooth.contDiffOn
    (localFrequency_zero_end (-1) (by norm_num)) (localFrequency_zero_end 1 (by norm_num))
    (fun k hk x hx=>hJet k hk x) |X| hX
  have hpEq:(fun x:ℝ=>((deriv θ x / |X|:ℝ):ℂ))=(fun x:ℝ=>(v x:ℂ)):=by
    funext x;simpa only [Complex.ofReal_div] using hp x
  have H':=H (fun x hx=>by change 1/2≤‖((deriv θ x / |X|:ℝ):ℂ)‖;rw[congrFun hpEq x];exact hvLow x hx)
    (fun k hk x hx=>by change ‖iteratedDeriv k (fun x:ℝ=>((deriv θ x / |X|:ℝ):ℂ)) x‖≤L;rw[hpEq];exact hvJet k hk x hx)
  -- rewrite actual phase on the original compact interval
  have he:(∫ξ in (-1:ℝ)..1,localFrequencyCutoff ξ*actualPhaseExp θ ξ)=
    ∫ξ in (-1:ℝ)..1,localFrequencyCutoff ξ*actualPhaseExp (fun ξ=>X*ξ+T*φ ξ) ξ:=by
    apply intervalIntegral.integral_congr
    intro ξ hξ
    have h':ξ∈Icc (-1:ℝ) 1:=by simpa [uIcc_of_le (by norm_num: (-1:ℝ)≤1)] using hξ
    have Hf:|ξ|<5/2:=(abs_le.mpr h').trans_lt (by norm_num)
    simp [actualPhaseExp,θ,f,(phaseExtension_eq_nhds φ Hf).eq_of_nhds]
  rw[←he];exact H'
end
end R532.CFJLZSelection
