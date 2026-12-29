module
public import R532.Gliding.Series
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform Finset
open scoped Classical Topology ENNReal NNReal FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

variable (P:GlideInputs)(α:ℝ)(c:ℝ≥0∞)(h:glideInputHypothesis P α c)

theorem glideBadOne (g:GlideL2):
    volume {x:ℝ|1<‖g x‖} ≤ ENNReal.ofReal (‖g‖^2):=by
  have H:=MeasureTheory.mul_meas_ge_le_pow_eLpNorm' (volume:Measure ℝ)
    (p:=2) (by norm_num) (by norm_num) (f:=(g:ℝ → ℂ)) 1
  norm_num [ENNReal.rpow_natCast] at H
  have hsub:{x:ℝ|1<‖g x‖} ⊆ {x:ℝ|(1:ℝ≥0∞) ≤ ‖g x‖ₑ}:=by
    intro x hx
    change (1:ℝ≥0∞) ≤ ‖g x‖ₑ
    rw [←ofReal_norm,←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hx)
  apply (measure_mono hsub).trans
  convert H using 1
  rw [←ENNReal.ofReal_toReal (Lp.memLp g).eLpNorm_lt_top.ne,←Lp.norm_def,ENNReal.ofReal_pow (norm_nonneg g)]

def glideBadSet (n:ℕ):Set ℝ:=
    {x|∃t ∈ (glideSequence P α c h n).times,1<‖glideEvolution α (t:ℝ) (glideTail P α c h n) x‖}

theorem glideBadSet_measure (n:ℕ):
    volume (glideBadSet P α c h n) ≤ ENNReal.ofReal ((glideStep n)^2):=by
  let S:=(glideSequence P α c h n).times
  let B:=‖glideTail P α c h n‖
  have hEq:glideBadSet P α c h n=⋃t ∈ S,{x:ℝ|1<‖glideEvolution α (t:ℝ) (glideTail P α c h n) x‖}:=by
    ext x;simp [glideBadSet,S]
  have hOne:∀t ∈ S,volume {x:ℝ|1<‖glideEvolution α (t:ℝ) (glideTail P α c h n) x‖} ≤ ENNReal.ofReal (B^2):=by
    intro t ht
    exact (glideBadOne _).trans_eq (by rw [glideEvolution_norm])
  have hTail:=glideTail_norm P α c h n
  have hD:1 ≤ (S.card:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) S.card]
  have hB:0 ≤ B:=norm_nonneg _
  have hMain:(S.card:ℝ)*B^2 ≤ (glideStep n)^2:=by
    have h1:(S.card:ℝ) ≤ ((S.card:ℝ)+1)^2:=by nlinarith [sq_nonneg (S.card:ℝ)]
    have h2:=mul_le_mul_of_nonneg_right h1 (sq_nonneg B)
    have h3:=pow_le_pow_left₀ (show 0 ≤ ((S.card:ℝ)+1)*B by positivity) hTail 2
    change (((S.card:ℝ)+1)*B)^2 ≤ (glideStep n)^2 at h3
    nlinarith only [h2,h3]
  rw [hEq]
  calc
    _ ≤ ∑t ∈ S,volume {x:ℝ|1<‖glideEvolution α (t:ℝ) (glideTail P α c h n) x‖}:=measure_biUnion_finset_le S _
    _ ≤ ∑t ∈ S,ENNReal.ofReal (B^2):=Finset.sum_le_sum hOne
    _=ENNReal.ofReal ((S.card:ℝ)*B^2):=by
      rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    _ ≤ _:=ENNReal.ofReal_le_ofReal hMain

theorem glideBadSet_summable:
    (∑'n,volume (glideBadSet P α c h n))≠⊤:=by
  have H:Summable (fun n:ℕ=>(glideStep n)^2):=by
    have hEq:∀n,(glideStep n)^2=(1/4:ℝ)^n:=by
      intro n
      unfold glideStep
      rw [←pow_mul,show n*2=2*n by ring,pow_mul]
      norm_num
    simp_rw [hEq]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum (glideBadSet_measure P α c h))
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) H]
  exact ENNReal.ofReal_ne_top

theorem glideOld_bound (n:ℕ)(t:ℚ)(x:ℝ):
    ‖∑j ∈ Finset.range n,glideObserve α (t:ℝ) (glideSequence P α c h j).f x‖ ≤ 
      glidePastBound (glidePrefix P α c h n):=by
  apply (norm_sum_le _ _).trans
  have H:∑j ∈ Finset.range n,‖glideObserve α (t:ℝ) (glideSequence P α c h j).f x‖ ≤ 
      ∑j ∈ Finset.range n,glideFourierBound (glideSequence P α c h j):=
    Finset.sum_le_sum (fun j _=>glideObserve_bound α (t:ℝ) _ x)
  apply H.trans_eq
  unfold glidePastBound
  rw [glidePrefix_eq,List.map_map]
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  rfl

theorem glideOld_ae (n:ℕ)(t:ℚ):
    (glideEvolution α (t:ℝ) (glideOld P α c h n):ℝ → ℂ)=ᵐ[volume]
      fun x=>∑j ∈ Finset.range n,glideObserve α (t:ℝ) (glideSequence P α c h j).f x:=by
  unfold glideOld
  rw [map_sum]
  apply (Lp.coeFn_finsetSum _ _).trans
  have H:∀ᵐ x∂volume,∀j:ℕ,glideEvolution α (t:ℝ) (glideL2Term P α c h j) x=
      glideObserve α (t:ℝ) (glideSequence P α c h j).f x:=ae_all_iff.mpr (fun j=>glideObserve_ae α (t:ℝ) _)
  filter_upwards [H] with x hx
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun j _=>hx j)

theorem glideSplit_ae (n:ℕ)(t:ℚ):∀ᵐ x∂volume,
    glideEvolution α (t:ℝ) (glideTotal P α c h) x=
      (∑j ∈ Finset.range n,glideObserve α (t:ℝ) (glideSequence P α c h j).f x)+
       glideObserve α (t:ℝ) (glideSequence P α c h n).f x+
       glideEvolution α (t:ℝ) (glideTail P α c h n) x:=by
  have H:glideEvolution α (t:ℝ) (glideTotal P α c h)=
      glideEvolution α (t:ℝ) (glideOld P α c h n)+
      glideEvolution α (t:ℝ) (glideL2Term P α c h n)+
      glideEvolution α (t:ℝ) (glideTail P α c h n):=by
    rw [glideTotal_split P α c h n,map_add,map_add]
  rw [H]
  filter_upwards [Lp.coeFn_add (glideEvolution α (t:ℝ) (glideOld P α c h n)+
      glideEvolution α (t:ℝ) (glideL2Term P α c h n)) (glideEvolution α (t:ℝ) (glideTail P α c h n)),
    Lp.coeFn_add (glideEvolution α (t:ℝ) (glideOld P α c h n))
      (glideEvolution α (t:ℝ) (glideL2Term P α c h n)),
    glideOld_ae P α c h n t,glideObserve_ae α (t:ℝ) (glideSequence P α c h n).f] with x h1 h2 h3 h4
  rw [h1,Pi.add_apply,h2,Pi.add_apply,h3]
  exact congrArg (fun y:ℂ=>(∑j ∈ Finset.range n,glideObserve α (t:ℝ) (glideSequence P α c h j).f x)+y+
    glideEvolution α (t:ℝ) (glideTail P α c h n) x) h4

def GlideDiverges (α:ℝ)(f:GlideL2)(x:ℝ):Prop:=
  ∀R eps:ℝ,0<eps→∃t:ℚ,0<t ∧ (t:ℝ)<eps ∧ R<‖glideEvolution α (t:ℝ) f x‖

theorem glideFavorable_frequently (hc:0<c)(hc₁:c ≤ 1):
    ∀ᵐ x∂volume,∃ᶠ n in atTop,x ∈ (glideSequence P α c h n).E:=by
  apply ae_frequently_of_interval_proportion
    (fun n=>(glideSequence_spec P α c h n).2.1) hc hc₁
    (err:=fun n=>ENNReal.ofReal (glideStep n))
    (by simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp glideStep_tendsto)
  intro l r
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max (-l) r)] with n hn
  have H:=(glideSequence_spec P α c h n).2.2.2.2.2.2.2
  rw [glidePrefix_len] at H
  exact H l r (by linarith only [le_max_left (-l) r,hn]) (by linarith only [le_max_right (-l) r,hn])

theorem glideTotal_diverges (hc:0<c)(hc₁:c ≤ 1):
    ∀ᵐ x∂volume,GlideDiverges α (glideTotal P α c h) x:=by
  have hGood:=glideFavorable_frequently P α c h hc hc₁
  have hBad:=ae_eventually_notMem (glideBadSet_summable P α c h)
  have hSplit:∀ᵐ x∂volume,∀n:ℕ,∀t:ℚ,
      glideEvolution α (t:ℝ) (glideTotal P α c h) x=
        (∑j ∈ Finset.range n,glideObserve α (t:ℝ) (glideSequence P α c h j).f x)+
        glideObserve α (t:ℝ) (glideSequence P α c h n).f x+
        glideEvolution α (t:ℝ) (glideTail P α c h n) x:=
    ae_all_iff.mpr (fun n=>ae_all_iff.mpr (fun t=>glideSplit_ae P α c h n t))
  filter_upwards [hGood,hBad,hSplit] with x hx hbad hsplit
  intro R eps heps
  have hTime:∀ᶠn:ℕ in atTop,2*glideBand n<eps:=by
    have H:Tendsto (fun n=>2*glideBand n) atTop (𝓝 0):=by
      unfold glideBand
      simpa using (glideStep_tendsto.div_const 8).const_mul 2
    exact H.eventually (eventually_lt_nhds heps)
  have hN:∀ᶠn:ℕ in atTop,R<(n:ℝ):=tendsto_natCast_atTop_atTop.eventually_gt_atTop R
  obtain ⟨n,hnE,hnBad,hnTime,hnR⟩:=(hx.and_eventually (hbad.and (hTime.and hN))).exists
  have H:=(glideSequence_spec P α c h n)
  have hLarge:=H.2.2.2.2.2.2.1 x hnE
  obtain ⟨t,ht,hV⟩:=hLarge
  have hTime':=(H.2.2.2.2.2.1 t ht)
  rw [glidePrefix_len] at hTime'
  have hBand:0<glideBand n:=div_pos (glideStep_pos n) (by norm_num)
  have hPos:0<t:=by exact_mod_cast hBand.trans hTime'.1
  have hTail:‖glideEvolution α (t:ℝ) (glideTail P α c h n) x‖ ≤ 1:=
    le_of_not_gt (fun hgt=>hnBad ⟨t,ht,hgt⟩)
  let a:=glideEvolution α (t:ℝ) (glideTotal P α c h) x
  let b:=∑j ∈ Finset.range n,glideObserve α (t:ℝ) (glideSequence P α c h j).f x
  let d:=glideEvolution α (t:ℝ) (glideTail P α c h n) x
  let z:=glideObserve α (t:ℝ) (glideSequence P α c h n).f x
  have he:z=a-b-d:=by
    have hh:=hsplit n t
    change a=b+z+d at hh
    linear_combination -hh
  have hTri:‖z‖ ≤ ‖a‖+‖b‖+‖d‖:=by
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  have hB:=glideOld_bound P α c h n t x
  change ‖b‖ ≤ _ at hB
  change ‖d‖ ≤ 1 at hTail
  change glideAmplitude (glidePrefix P α c h n) ≤ ‖z‖ at hV
  unfold glideAmplitude at hV
  rw [glidePrefix_len] at hV
  refine ⟨t,hPos,hTime'.2.trans hnTime,?_⟩
  change R<‖a‖
  linarith only [hV,hB,hTail,hTri,hnR]

/-- Original Gliding Lemma: actual fractional Schrödinger evolution,
one real L² input, all prescribed multiplier Lp spaces and rational
positive-time divergence almost everywhere. -/
theorem actual_gliding_lemma51 (h:glideInputHypothesis P α c) (hc:0<c)(hc₁:c ≤ 1):
    ∃f:GlideL2,(∀ᵐ x∂volume,(f x).im=0) ∧ 
      (∀j:ℕ,∃g:GlideWeightedSpace P j,
        TemperedDistribution.fourierMultiplierCLM ℂ (P.symbol j) (f:TemperedDistribution ℝ ℂ)=
          (g:TemperedDistribution ℝ ℂ)) ∧ 
      ∀ᵐ x∂volume,GlideDiverges α f x:=by
  exact ⟨glideTotal P α c h,glideTotal_real P α c h,
    fun j=>⟨glideWeightedTotal P α c h j,glideWeightedTotal_graph P α c h j⟩,
    glideTotal_diverges P α c h hc hc₁⟩

end
end R532
