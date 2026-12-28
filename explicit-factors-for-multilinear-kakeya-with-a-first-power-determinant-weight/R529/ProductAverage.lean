module
public import R529.TileAverage
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
namespace R529
open Set MeasureTheory Finset Filter Real
open scoped BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 5000000

variable {X:Type*}[MeasurableSpace X]

lemma log_one_add_nonneg {x:ℝ}(hx:0≤x):0≤log (1+x):=log_nonneg (by linarith)
lemma log_one_add_le {x:ℝ}(hx:0≤x):log (1+x)≤x:=by
  have h:=log_le_sub_one_of_pos (show 0<1+x by linarith);linarith

lemma integral_log_one_add_le (μ:Measure X)[IsProbabilityMeasure μ]{f:X→ℝ}
    (hf:Integrable f μ)(hn:∀x,0≤f x):
    Integrable (fun x=>log (1+f x)) μ ∧ (∫x,log (1+f x) ∂μ)≤log (1+∫x,f x ∂μ):=by
  have hfi:Integrable (fun x=>1+f x) μ:=(integrable_const _).add hf
  have hg:Integrable (fun x=>log (1+f x)) μ:=by
    apply hf.mono'
    · exact measurable_log.comp_aemeasurable hfi.aemeasurable |>.aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (log_one_add_nonneg (hn x))]
      exact log_one_add_le (hn x)
  have hC:ConcaveOn ℝ (Ici (1:ℝ)) log:=strictConcaveOn_log_Ioi.concaveOn.subset (Ici_subset_Ioi.2 zero_lt_one) (convex_Ici _)
  have hcont:ContinuousOn log (Ici (1:ℝ)):=
    continuousOn_log.mono fun x hx=>by
      change ¬x=0
      intro h
      linarith [show 1≤x from hx]
  have hj:=hC.le_map_integral hcont isClosed_Ici (Eventually.of_forall (fun x=>show 1≤1+f x by linarith [hn x])) hfi hg
  refine ⟨hg,?_⟩
  rw [integral_add (integrable_const _) hf,integral_const,probReal_univ,one_smul] at hj
  exact hj

theorem product_average_bound {n:ℕ}(μ:Measure X)[IsProbabilityMeasure μ](g:Fin n→X→ℝ)
    (hg:∀i,Integrable (g i) μ)(hn:∀i x,0≤g i x){B C:ℝ}(hB:0<B)(hC:0<C)
    (hpt:∀ᵐx ∂μ,B≤C^n*∏i:Fin n,(1+g i x)):
    B≤C^n*∏i:Fin n,(1+∫x,g i x ∂μ):=by
  have hh(i:Fin n):Integrable (fun x=>log (1+g i x)) μ ∧
      (∫x,log (1+g i x) ∂μ)≤log (1+∫x,g i x ∂μ):=integral_log_one_add_le μ (hg i) (hn i)
  have hpos:∀i:Fin n,0<1+∫x,g i x ∂μ:=fun i=>by have H:0≤∫x,g i x ∂μ:=integral_nonneg (hn i);linarith
  have hpt':∀ᵐx ∂μ,log B≤(n:ℝ)*log C+∑i:Fin n,log (1+g i x):=by
    filter_upwards [hpt] with x hx
    have H:=log_le_log hB hx
    rw [log_mul (pow_ne_zero _ hC.ne') (prod_ne_zero_iff.mpr (fun i _=>by linarith [hn i x])),
      log_pow,log_prod (fun i _=>by linarith [hn i x])] at H
    exact H
  have hI:Integrable (fun x=>(n:ℝ)*log C+∑i:Fin n,log (1+g i x)) μ:=
    (integrable_const _).add (integrable_finsetSum _ fun i _=>(hh i).1)
  have H:=integral_mono_ae (integrable_const (log B)) hI hpt'
  rw [integral_const,probReal_univ,one_smul,integral_add (integrable_const _) (integrable_finsetSum _ fun i _=>(hh i).1),
    integral_const,probReal_univ,one_smul,integral_finsetSum _ (fun i _=>(hh i).1)] at H
  have hlogs:log B≤(n:ℝ)*log C+∑i:Fin n,log (1+∫x,g i x ∂μ):=
    H.trans (add_le_add_right (sum_le_sum fun i _=>(hh i).2) _)
  apply (log_le_log_iff hB (mul_pos (pow_pos hC _) (prod_pos fun i _=>hpos i))).mp
  rw [log_mul (pow_ne_zero _ hC.ne') (prod_ne_zero_iff.mpr fun i _=>(hpos i).ne'),
    log_pow,log_prod fun i _=>(hpos i).ne']
  exact hlogs

end
end R529
