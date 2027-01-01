module
public import R604.HelperHilbertPhysicalError
public import R604.HelperHilbertAugmentedSymbol
public import R604.HelperMixedFinite
@[expose] public section
namespace R604
open Set MeasureTheory Filter Metric
open scoped ENNReal SchwartzMap Topology
noncomputable section
set_option maxHeartbeats 2200000

theorem lineHilbertTruncation_real_at_zero {n:ℕ}(v:Ambient n)(r:ℝ)(f:Ambient n→ℂ)(x:Ambient n):
    lineHilbertTruncation v r f x=realHilbertAt r (fun t:ℝ=>f (x+t • v)) 0:=by
  unfold lineHilbertTruncation realHilbertAt
  rw [←integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable)]
  have hNeg:MeasurePreserving (fun t:ℝ=>-t) volume volume:=Measure.measurePreserving_neg _
  rw [←hNeg.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [] with t
  change {t:ℝ|r < |t|}.indicator (fun t=>((Real.pi*t)⁻¹:ℝ) • f (x-t • v)) (-t)=
    sharpHilbertKernel r (0-t)*f (x+t • v)
  rw [zero_sub]
  unfold sharpHilbertKernel
  by_cases ht:r < |-t|
  · rw [indicator_of_mem ht,if_pos ht,Complex.real_smul,neg_smul,sub_neg_eq_add]
  · rw [indicator_of_notMem ht,if_neg ht,zero_mul]

theorem lineHilbertMaximal_schwartz_rational {n:ℕ}(E:Finset (Ambient n))(hE:∀v∈E,v≠0)(f:AmbientPacket n)(x:Ambient n):
    lineHilbertMaximal E f x=⨆v∈E,⨆r:ℚ,⨆(_:0<r),ENNReal.ofReal ‖lineHilbertTruncation v (r:ℝ) f x‖:=by
  unfold lineHilbertMaximal
  congr 1;funext v
  congr 1;funext hv
  let G:=fun t:ℝ=>f (x+t • v)
  have hI:Integrable G:=by
    simpa [G,smul_neg,sub_neg_eq_add] using actual_schwartz_line_integrable (-v) (neg_ne_zero.mpr (hE v hv)) f x
  simp_rw [lineHilbertTruncation_real_at_zero]
  exact realHilbertMax_eq_rat_L1 G hI 0

theorem actual_schwartz_hilbert_augmented_domination {n:ℕ}:
    ∃C:ℝ,0≤C∧∀(E:Finset (Ambient (n+1)))(hE:∀v∈E,v≠0)(f:AmbientPacket (n+1)),
      ∀ᵐx:Ambient (n+1)∂volume,
        lineHilbertMaximal E f x≤
          augmentedPsiMaxRat hilbertJointPacket E (fun v (_:Fin 1)=>v) (fun v (_:Fin 1)=>v) (f.toLp 2) x+
            ENNReal.ofReal C*lineMaximal E f x:=by
  obtain ⟨C,hC,H⟩:=compactHilbert_physical_error_bound (n:=n+1)
  refine ⟨C,hC,?_⟩
  intro E hE f
  have hEach:∀ᵐx:Ambient (n+1)∂volume,∀v∈E,∀r:ℚ,∀hr:0<r,
    ENNReal.ofReal ‖lineHilbertTruncation v (r:ℝ) f x‖≤
      augmentedPsiMaxRat hilbertJointPacket E (fun v (_:Fin 1)=>v) (fun v (_:Fin 1)=>v) (f.toLp 2) x+
        ENNReal.ofReal C*lineMaximal E f x:=by
    apply (ae_ball_iff E.finite_toSet.countable).mpr
    intro v hv
    apply ae_all_iff.mpr
    intro r
    by_cases hr:0<r
    · have hr':0<(r:ℝ):=Rat.cast_pos.mpr hr
      have hRV:(r:ℝ) • v≠0:=smul_ne_zero hr'.ne' (hE v hv)
      let A:=actualBoundedMultiplier (actualAugmentedPsiSymbol hilbertJointPacket (fun _:Fin 1=>v) (fun _:Fin 1=>v) (fun _:Fin 1=>(r:ℝ))) (f.toLp 2)
      have hP:=actual_compactHilbert_signed_physical_schwartz ((r:ℝ) • v) hRV f
      have hM:actualBoundedMultiplier (actualCompactHilbertSymbol ((r:ℝ) • v)) (f.toLp 2)=(-Complex.I) • A:=
        actualCompactHilbert_augment_multiplier v (r:ℝ) hr' (f.toLp 2)
      have hNorm:∀ᵐx:Ambient (n+1)∂volume,‖∫t:ℝ,(compactHilbertSine t:ℂ)*f (x-t • ((r:ℝ) • v))‖=‖A x‖:=by
        filter_upwards [hP,Lp.coeFn_smul (-Complex.I) A] with x hP hA
        rw [←hP]
        change ‖(actualBoundedMultiplier (actualCompactHilbertSymbol ((r:ℝ) • v)) (f.toLp 2)) x‖=‖A x‖
        rw [hM,hA]
        change ‖(-Complex.I) • A x‖=‖A x‖
        rw [norm_smul,norm_neg,Complex.norm_I,one_mul]
      filter_upwards [hNorm] with x hx hr0
      have hErr:=H ((r:ℝ) • v) hRV f x
      rw [lineMaximal_singleton_smul v (r:ℝ) hr'.ne'] at hErr
      have hTr:‖lineHilbertTruncation v (r:ℝ) f x‖=‖lineHilbertTruncation ((r:ℝ) • v) 1 f x‖:=by
        rw [lineHilbertTruncation_norm_smul v (r:ℝ) 1 hr'.ne' (by norm_num),abs_of_pos hr',mul_one]
      rw [hTr]
      let K:=∫t:ℝ,(compactHilbertSine t:ℂ)*f (x-t • ((r:ℝ) • v))
      have ht:‖lineHilbertTruncation ((r:ℝ) • v) 1 f x‖≤
          ‖K‖+‖lineHilbertTruncation ((r:ℝ) • v) 1 f x-K‖:=by
        calc _=‖K+(lineHilbertTruncation ((r:ℝ) • v) 1 f x-K)‖:=by congr 1;abel
             _≤_:=norm_add_le _ _
      apply (ENNReal.ofReal_le_ofReal ht).trans
      rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),hx]
      have hA:ENNReal.ofReal ‖A x‖≤augmentedPsiMaxRat hilbertJointPacket E (fun v (_:Fin 1)=>v) (fun v (_:Fin 1)=>v) (f.toLp 2) x:=by
        unfold augmentedPsiMaxRat
        exact le_iSup_of_le v (le_iSup_of_le hv (le_iSup_of_le (fun _:Fin 1=>r) (le_iSup_of_le (fun _=>hr) le_rfl)))
      have hL:lineMaximal {v} f x≤lineMaximal E f x:=by
        rw [lineMaximal_eq_biSup E f x]
        exact le_iSup_of_le v (le_iSup_of_le hv le_rfl)
      exact add_le_add hA (hErr.trans (mul_le_mul' le_rfl hL))
    · filter_upwards [] with x hx
      exact (hr hx).elim
  filter_upwards [hEach] with x hx
  rw [lineHilbertMaximal_schwartz_rational E hE f x]
  exact iSup_le (fun v=>iSup_le (fun hv=>iSup_le (fun r=>iSup_le (fun hr=>hx v hv r hr))))

end
end R604
