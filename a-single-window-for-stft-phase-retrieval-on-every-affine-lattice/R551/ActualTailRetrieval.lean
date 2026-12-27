module
public import R551.ActualGaussianSTFTContinuity
@[expose] public section
noncomputable section
namespace R551
open Filter Topology Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

theorem reciprocal_stage_limit {j : ℕ→ℕ} (hj : Tendsto j atTop atTop) (C : ℝ) :
    Tendsto (fun n=>C/(j n+1:ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat C).comp
    ((tendsto_add_atTop_nat 1).comp hj)
  simpa [Function.comp_def,Nat.cast_add,Nat.cast_one] using h

theorem implant_sequence_limit {d : ℕ} (P : ImplantConfig d) (w₀ : ImplantConfig.RawL2 d)
    {f : Space d→ℂ} (hf : timeTailClass P.ε f) (a b : ℕ)
    (j : ℕ→ℕ) (hj : Tendsto j atTop atTop) (hrep : ∀ n, P.U (j n) =
      fun t=>(gaussianTest (P.a a) (P.a b) t:ℂ))
    (i : ∀ n, Fin (P.N (j n))) (z : ℕ→Space d×Space d) (ξ : Space d)
    (hx : ∀ n, ‖(z n).1-P.X w₀ (j n) (i n)‖<1/(j n+1:ℝ))
    (hξ : ∀ n, ‖(z n).2-ξ‖<1/(j n+1:ℝ)) :
    Tendsto (fun n=>actualSTFT (P.window w₀) f (z n)/(P.α (j n):ℂ)) atTop
      (𝓝 (actualSTFT (fun t=>(gaussianTest (P.a a) (P.a b) t:ℂ)) f (0,ξ))) := by
  obtain ⟨hf,K,s,hK,hs,hTail⟩ := hf
  let u (n : ℕ) := (z n).1-P.X w₀ (j n) (i n)
  have ht : Tendsto (fun n=>u n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (reciprocal_stage_limit hj 1) (fun _=>norm_nonneg _) (fun n=>(hx n).le)
  have hξ' : Tendsto (fun n=>(z n).2) atTop (𝓝 ξ) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (reciprocal_stage_limit hj 1) (fun _=>norm_nonneg _) (fun n=>(hξ n).le)
  let V (t : Space d) := (gaussianTest (P.a a) (P.a b) t:ℂ)
  have htarget := (gaussianTest_STFT_continuous hf (P.a a) (P.a b)).continuousAt.tendsto.comp
    (ht.prodMk_nhds hξ')
  change Tendsto (fun n=>actualSTFT V f (u n,(z n).2)) atTop (𝓝 (actualSTFT V f (0,ξ))) at htarget
  let C := 2*(eL2 f volume).toReal+K*((eL2 (P.window w₀) volume).toReal+2*P.η*P.C)
  have hcorrect : ∀ᶠ n in atTop, ‖actualSTFT (P.window w₀) f (z n)/(P.α (j n):ℂ)-
      actualSTFT V f (u n,(z n).2)‖≤C/(j n+1:ℝ) := by
    filter_upwards [(reciprocal_stage_limit hj 1).eventually (eventually_lt_nhds hs)] with n hn
    have he := implant_normalized_error P w₀ hf hK hs hTail (j n) (i n) (z n) (hx n) hn.le
    rw [hrep n] at he
    change ‖actualSTFT (P.window w₀) f (z n)/(P.α (j n):ℂ)-
      (∫ t, f t*V (t-(z n).1+P.X w₀ (j n) (i n))*angularModulation (z n).2 t)‖≤_ at he
    have heq (t : Space d) : t-u n=t-(z n).1+P.X w₀ (j n) (i n) := by dsimp [u]; abel
    simpa [actualSTFT,heq,C] using he
  have hnorm : Tendsto (fun n=>‖actualSTFT (P.window w₀) f (z n)/(P.α (j n):ℂ)-
      actualSTFT V f (u n,(z n).2)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (reciprocal_stage_limit hj C)
      (Eventually.of_forall (fun _=>norm_nonneg _)) hcorrect
  have hzero := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  simpa using hzero.add htarget

theorem implant_window_retrieves {d : ℕ} (P : ImplantConfig d) (w₀ : ImplantConfig.RawL2 d) :
    actualRetrieval (P.window w₀) (timeTailClass P.ε) := by
  classical
  intro A base S hS f g hf hg he
  obtain ⟨z₁,z₂,hz₁,hz₂,hne⟩ := affine_distinct_frequencies P.hd A base
  apply gaussian_tests_two_frequency hf.1 hg.1 P.a P.dense (η₁:=z₁.2) (η₂:=z₂.2) hne
  intro ξ hξ a b
  have hLift : ∃ x, FullRankAffinePoint A base (x,ξ) := by
    simp only [mem_insert_iff,mem_singleton_iff] at hξ
    rcases hξ with rfl|rfl
    · exact ⟨z₁.1,hz₁⟩
    · exact ⟨z₂.1,hz₂⟩
  obtain ⟨x,hx⟩ := hLift
  obtain ⟨M,hM⟩ : ∃ M : ℝ, ∀ z∈S, ‖z.1‖≤M := by
    obtain ⟨M,hM⟩ := (hS.image (fun z : Space d×Space d=>‖z.1‖)).bddAbove
    exact ⟨M,fun z hz=>hM ⟨z,hz,rfl⟩⟩
  obtain ⟨J,hJ⟩ : ∃ J : ℕ, ‖A.toContinuousLinearMap‖+‖x‖+|M|+1<J := exists_nat_gt _
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((repeatTest_tendsto a b).eventually (eventually_ge_atTop J))
  let j (n : ℕ) := repeatTest a b (n+T)
  have hj : Tendsto j atTop atTop := (repeatTest_tendsto a b).comp (tendsto_add_atTop_nat T)
  have hJ' (n : ℕ) : J≤j n := hT _ (by omega)
  have hbounds (n : ℕ) : ‖A.toContinuousLinearMap‖≤(j n+1:ℝ) ∧ ‖x‖≤(j n+1:ℝ) ∧ M<(j n:ℝ) := by
    have h := (show (J:ℝ)≤j n by exact_mod_cast hJ' n)
    have hM' := le_abs_self M
    exact ⟨by linarith [norm_nonneg A.toContinuousLinearMap,norm_nonneg x,abs_nonneg M],
      by linarith [norm_nonneg A.toContinuousLinearMap,norm_nonneg x,abs_nonneg M],
      by linarith [norm_nonneg A.toContinuousLinearMap,norm_nonneg x]⟩
  have hsample (n : ℕ) := P.stage_sample w₀ (j n) A (hbounds n).1 base x ξ (hbounds n).2.1 hx
  choose i z hz hnear hfreq using hsample
  have hnot (n : ℕ) : z n∉S := by
    intro hs
    have htr := norm_sub_norm_le (P.X w₀ (j n) (i n)) (z n).1
    rw [norm_sub_rev] at htr
    have hδ : 1/(j n+1:ℝ)≤1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith [Nat.cast_nonneg (α:=ℝ) (j n)]
    linarith [P.Xfar w₀ (j n) (i n),hnear n,hM _ hs,(hbounds n).2.2]
  have hrep (n : ℕ) : P.U (j n) = fun t=>(gaussianTest (P.a a) (P.a b) t:ℂ) := stageTest_repeat P.a a b _
  have hF := (implant_sequence_limit P w₀ hf a b j hj hrep i z ξ hnear hfreq).norm
  have hG := (implant_sequence_limit P w₀ hg a b j hj hrep i z ξ hnear hfreq).norm
  have heq (n : ℕ) : ‖actualSTFT (P.window w₀) f (z n)/(P.α (j n):ℂ)‖ =
      ‖actualSTFT (P.window w₀) g (z n)/(P.α (j n):ℂ)‖ := by
    rw [norm_div,norm_div,he (z n) (hz n) (hnot n)]
  have hmag := tendsto_nhds_unique (hF.congr heq) hG
  simpa [actualSTFT,modulatedSignal,mul_comm,mul_left_comm,mul_assoc] using hmag

end R551
