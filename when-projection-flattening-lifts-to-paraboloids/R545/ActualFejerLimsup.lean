module
public import R545.ActualFejerLowerMoment
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 8000000

theorem fejerSequenceWeight_le_one (n:ℕ):fejerSequenceWeight n≤1:=by
  have h:=fejerSequenceWeight_summable.sum_le_tsum {n} (fun i _=>(fejerSequenceWeight_pos i).le)
  simpa [fejerSequenceWeight_sum] using h

theorem fejerSequenceExcess_dominates {a c:ℝ}(ha:0≤a)(hc:0<c):
    ∀ᶠ n:ℕ in atTop,1≤c*fejerSequenceExcess n*(fejerSequenceWeight n)^a:=by
  obtain ⟨K,hK⟩:=exists_nat_ge a
  have hC:0<c*(63/64:ℝ)^K:=by positivity
  have hT:Tendsto (fun n:ℕ=>c*(63/64:ℝ)^K*(64:ℝ)^n) atTop atTop:=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(64:ℝ))).const_mul_atTop hC
  filter_upwards [(tendsto_atTop.1 hT) 1,eventually_ge_atTop K] with n hn hnK
  have hW0:=fejerSequenceWeight_pos n
  have hW1:=fejerSequenceWeight_le_one n
  have hPow:(fejerSequenceWeight n)^K≤(fejerSequenceWeight n)^a:=by
    rw[←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hW0 hW1 hK
  have hExp:n*K+n≤(n+1)^2:=by
    have h1:=Nat.mul_le_mul_left n hnK
    nlinarith
  have hE:(64:ℝ)^(n*K+n)≤fejerSequenceExcess n:=by
    unfold fejerSequenceExcess
    exact pow_le_pow_right₀ (by norm_num) hExp
  calc
    _≤c*(63/64:ℝ)^K*(64:ℝ)^n:=hn
    _=c*(64:ℝ)^(n*K+n)*(fejerSequenceWeight n)^K:=by
      unfold fejerSequenceWeight
      rw[mul_pow,←pow_mul,pow_add,one_div,inv_pow]
      have hne:(64:ℝ)^(n*K)≠0:=by positivity
      field_simp
    _≤_:=mul_le_mul (mul_le_mul_of_nonneg_left hE hc.le) hPow (by positivity)
      (mul_nonneg hc.le (by unfold fejerSequenceExcess;positivity))

theorem fejerSequenceExponent_tendsto (b:ℝ):Tendsto (fejerSequenceExponent b) atTop (𝓝 b):=by
  have hN:Tendsto (fun n:ℕ=>(n:ℝ)+2) atTop atTop:=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hD:Tendsto (fun n:ℕ=>1/((n:ℝ)+2)) atTop (𝓝 0):=by
    simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hN
  have hOne:Tendsto (fun n:ℕ=>(1:ℝ)-1/((n:ℝ)+2)) atTop (𝓝 1):=by
    simpa using (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop) (α:=ℕ)).sub hD
  have hB: Tendsto (fun n:ℕ=>b*(1-1/((n:ℝ)+2))) atTop (𝓝 b):=by
    simpa only[mul_one] using (tendsto_const_nhds (x:=b) (f:=atTop) (α:=ℕ)).mul hOne
  convert hB using 1
  funext n
  unfold fejerSequenceExponent
  push_cast
  rfl

theorem actualFejerMixture_all_p_limsup {d:ℕ}{α C:ℝ}(X:ℕ→ActualFejerBlock d α C)
    (hN:∀n:ℕ,(n+1:ℝ)≤(X n).N)
    (hExcess:∀n,fejerSequenceExcess n*(X n).radius^(fejerSequenceExponent (min ((d:ℝ)/2-α) 1) n)≤(X n).M)
    (hEarlier:∀i j,i<j→∀t≥(X j).N,
      ‖fourierMeasure ((X i).law.map (paraboloidMap (d:=d))) (graphAppend 0 t)‖≤fejerSequenceWeight j/32)
    (p:ℝ)(hp:0<p):
    ((min ((d:ℝ)/2-α) 1:ℝ):EReal)≤
      limsup (fun R:ℝ=>((Real.log (actualOpenRealMoment ((actualFejerMixture X).map (paraboloidMap (d:=d))) p R)/Real.log R:ℝ):EReal)) atTop:=by
  let μ:=actualFejerMixture X
  let σ:=μ.map (paraboloidMap (d:=d))
  letI:IsProbabilityMeasure μ:=actualFejerMixture_probability X
  letI:IsProbabilityMeasure σ:=(Measure.isProbabilityMeasure_map_iff (paraboloidMap_continuous d).measurable.aemeasurable).2 inferInstance
  let k:ℝ:=(actualUnitBallVolume (d+1)/4)*((768*Real.pi)⁻¹)^(d+1)*(1/32:ℝ)^p
  have hk:0<k:=by dsimp[k];have h:=actualUnitBallVolume_pos (d+1);positivity
  let b:=min ((d:ℝ)/2-α) 1
  have hMom:∀ᶠ n:ℕ in atTop, (X n).radius^(fejerSequenceExponent b n)≤actualOpenRealMoment σ p (X n).radius:=by
    filter_upwards [fejerSequenceExcess_dominates (a:=(d+1:ℝ)+p) (by positivity) hk] with n hn
    have H:=actual_separated_vertical_peak_moment σ (actualFejerMixture_lift_supported X)
      (X n).hM (X n).hN (fejerSequenceWeight_pos n) (fejerSequenceWeight_le_one n)
      (fun l hl hlM=>actualFejerMixture_real_peak X hEarlier n l hl hlM) hp
    change k*(↑(X n).M)*fejerSequenceWeight n^((d+1:ℝ)+p)≤actualOpenRealMoment σ p (X n).radius at H
    have hR:0<(X n).radius:=by
      unfold ActualFejerBlock.radius
      have h1:0<(X n).N:=by linarith [(X n).hN]
      have h2:0<((X n).M:ℝ):=by exact_mod_cast (show 0<(X n).M from by have h:=(X n).hM;omega)
      positivity
    calc
      _≤(k*fejerSequenceExcess n*fejerSequenceWeight n^((d+1:ℝ)+p))*
          (X n).radius^(fejerSequenceExponent b n):=by
        exact le_mul_of_one_le_left (Real.rpow_nonneg hR.le _) hn
      _=k*(fejerSequenceExcess n*(X n).radius^(fejerSequenceExponent b n))*fejerSequenceWeight n^((d+1:ℝ)+p):=by ring
      _≤_:=le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hExcess n) hk.le)
        (Real.rpow_nonneg (fejerSequenceWeight_pos n).le _)) H
  have hRtend:Tendsto (fun n=>(X n).radius) atTop atTop:=by
    have hNat:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
    apply tendsto_atTop_mono (fun n=>?_) hNat
    have hM:4≤((X n).M:ℝ):=by exact_mod_cast (X n).hM
    unfold ActualFejerBlock.radius
    have hnN:0≤(X n).N:=by linarith [(X n).hN]
    have hh:=mul_le_mul (hN n) hM (by norm_num) hnN
    nlinarith
  apply EReal.le_of_forall_ratCast_lt_imp_le
  intro s hs
  have hs':(s:ℝ)<b:=by exact_mod_cast hs
  apply le_limsup_of_frequently_le (hu_le:=isBoundedUnder_of_eventually_le (Eventually.of_forall fun _=>le_top))
  rw[frequently_atTop]
  intro R0
  have hB:∀ᶠ n:ℕ in atTop,(s:ℝ)<fejerSequenceExponent b n:=
    (fejerSequenceExponent_tendsto b).eventually (lt_mem_nhds hs')
  have hR:∀ᶠ n in atTop,max 2 R0≤(X n).radius:=(tendsto_atTop.1 hRtend) _
  obtain ⟨n,hnM,hnB,hnR⟩:=(hMom.and (hB.and hR)).exists
  refine ⟨(X n).radius,(le_max_right _ _).trans hnR,?_⟩
  have hR1:1<(X n).radius:=lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hnR)
  have hRpos:0<(X n).radius:=by linarith
  have hMpos:0<actualOpenRealMoment σ p (X n).radius:=(Real.rpow_pos_of_pos hRpos _).trans_le hnM
  have hLog:=Real.strictMonoOn_log.monotoneOn (show (X n).radius^(fejerSequenceExponent b n)∈Ioi (0:ℝ) from Real.rpow_pos_of_pos hRpos _)
    (show actualOpenRealMoment σ p (X n).radius∈Ioi (0:ℝ) from hMpos) hnM
  rw[Real.log_rpow hRpos] at hLog
  have hRatio:(s:ℝ)≤Real.log (actualOpenRealMoment σ p (X n).radius)/Real.log (X n).radius:=
    (le_of_lt hnB).trans ((le_div_iff₀ (Real.log_pos hR1)).2 (by nlinarith))
  exact EReal.coe_le_coe hRatio

/-- The exact same compactly supported base probability works for every
finite real p, with actual pointwise projection decay and true limsup. -/
theorem actual_paraboloid_decay_counterexample {d:ℕ}(hd:0<d){α:ℝ}(hα:0<α)(hαd:α<(d:ℝ)/2):
    ∃μ:Measure (EVec d),IsProbabilityMeasure μ ∧ μ (closedBall 0 2)ᶜ=0 ∧
      (∃C>0,∀ξ,‖fourierMeasure μ ξ‖≤C*(1+‖ξ‖)^(-α)) ∧
      ∀p:ℝ,0<p→((min ((d:ℝ)/2-α) 1:ℝ):EReal)≤
        limsup (fun R:ℝ=>((Real.log (actualOpenRealMoment (μ.map (paraboloidMap (d:=d))) p R)/Real.log R:ℝ):EReal)) atTop:=by
  obtain ⟨C,hC,X,hN,hE,hBefore⟩:=actual_fejer_sequence hd hα hαd
  refine ⟨actualFejerMixture X,actualFejerMixture_probability X,actualFejerMixture_supported X,⟨C,hC,?_⟩,
    fun p hp=>actualFejerMixture_all_p_limsup X hN hE hBefore p hp⟩
  intro ξ
  have hP:0<(1+‖ξ‖)^α:=Real.rpow_pos_of_pos (by positivity) _
  rw[Real.rpow_neg (by positivity)]
  have hh:=actualFejerMixture_weighted_decay hC.le X ξ
  exact ((le_div_iff₀ hP).2 (by simpa [mul_comm] using hh)).trans_eq (by ring)

theorem actual_fourier_decay_memLp {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    {α p C:ℝ}(hα:0<α)(hp:0<p)(hC:0<C)(hd:(d:ℝ)<α*p)
    (hDecay:∀ξ,‖fourierMeasure μ ξ‖≤C*(1+‖ξ‖)^(-α)):
    MemLp (fourierMeasure μ) (ENNReal.ofReal p) volume:=by
  have hCont:Continuous (fourierMeasure μ):=continuous_charFun.comp (by fun_prop)
  have hDim:((Module.finrank ℝ (EVec d)):ℝ)<α*p:=by simpa using hd
  have hI:=integrable_one_add_norm (E:=EVec d) (μ:=volume) hDim
  rw[←integrable_norm_rpow_iff hCont.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  apply (hI.const_mul (C^p)).mono
  · exact (hCont.norm.rpow_const (fun _=>Or.inr hp.le)).aestronglyMeasurable
  · filter_upwards with ξ
    rw[Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (by positivity)]
    refine (Real.rpow_le_rpow (norm_nonneg _) (hDecay ξ) hp.le).trans_eq ?_
    rw[Real.mul_rpow hC.le (Real.rpow_nonneg (by positivity) _),←Real.rpow_mul (by positivity),neg_mul]

end
end R545.Actual
