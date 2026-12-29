module
public import R532.ActualCFJLZTubeMassBudget
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem cfjlzTube_overlap_card (T:BetaFrequencyTree)(F:Finset ℕ)(ξ:ℝ):
    (F.filter (fun i=>ξ∈Icc (T.freq i-2/T.H) (T.freq i+2/T.H))).card≤5:=by
  let G:=F.filter (fun i=>ξ∈Icc (T.freq i-2/T.H) (T.freq i+2/T.H))
  by_cases hG:G.Nonempty
  · let a:=G.min' hG
    have ha:=Finset.min'_mem G hG
    have hsub:G⊆Finset.Icc a (a+4):=by
      intro i hi
      have hlow:=Finset.min'_le G i hi
      have hi':= (Finset.mem_filter.mp hi).2
      have ha':=(Finset.mem_filter.mp ha).2
      have hdist:T.freq i-T.freq a≤4/T.H:=by linarith only [hi'.1,ha'.2,show (2:ℝ)/T.H+2/T.H=4/T.H by ring]
      unfold BetaFrequencyTree.freq at hdist
      have he:(i:ℝ)-(a:ℝ)≤4:=by
        have HH:((i:ℝ)-(a:ℝ))/T.H≤4/T.H:=by convert hdist using 1;ring
        exact (div_le_div_iff_of_pos_right T.H_pos).mp HH
      exact Finset.mem_Icc.mpr ⟨hlow,by exact_mod_cast (show (i:ℝ)≤a+4 by linarith)⟩
    exact (Finset.card_le_card hsub).trans (by simp <;> omega)
  · change G.card≤5
    rw [Finset.not_nonempty_iff_eq_empty.mp hG]
    decide

theorem cfjlzTube_overlap_energy (T:BetaFrequencyTree)(h:ℝ→ℂ)(W:ℝ)(hW:0<W)
    (F:Finset ℕ)(L:ℕ→Finset ℤ):
    ∫ξ,‖∑i∈F,∑l∈L i,cfjlzTubeFrequency T h W i l ξ‖^2≤
      20*∑i∈F,∑l∈L i,cfjlzTubeMass T h W i l:=by
  let f:=fun i ξ=>∑l∈L i,cfjlzTubeFrequency T h W i l ξ
  have hFS:∀i,Function.support (f i)⊆Icc (T.freq i-2/T.H) (T.freq i+2/T.H):=by
    intro i ξ hξ
    by_contra! hh
    exact hξ (Finset.sum_eq_zero fun l _=>by by_contra! H;exact hh (cfjlzTubeFrequency_support T h W i l H))
  have hInt:∀i,Integrable (fun ξ=>‖f i ξ‖^2):=by
    intro i
    have hc:Continuous (f i):=continuous_finsetSum _ (fun l _=>(cfjlzTubeFrequency_smooth T h W i l).continuous)
    have hS:HasCompactSupport (fun ξ=>‖f i ξ‖^2):=HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun ξ h=>hFS i (fun he=>h (by simp [he])))
    exact (hc.norm.pow 2).integrable_of_hasCompactSupport hS
  have hSum:Continuous (fun ξ=>‖∑i∈F,f i ξ‖^2):=
    (continuous_finsetSum _ (fun i _=>continuous_finsetSum _ (fun l _=>(cfjlzTubeFrequency_smooth T h W i l).continuous))).norm.pow 2
  have hS:HasCompactSupport (fun ξ=>‖∑i∈F,f i ξ‖^2):=by
    have hK:IsCompact (⋃i∈F,Icc (T.freq i-2/T.H) (T.freq i+2/T.H)):=
      isCompact_biUnion F (fun _ _=>isCompact_Icc)
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro ξ hx
    by_contra! hh
    apply hx
    have H:∀i∈F,f i ξ=0:=fun i hi=>by
      by_contra! H
      exact hh (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hFS i H⟩⟩)
    simp [Finset.sum_eq_zero H]
  have hP:∀ξ,‖∑i∈F,f i ξ‖^2≤5*∑i∈F,‖f i ξ‖^2:=by
    intro ξ
    let G:=F.filter (fun i=>ξ∈Icc (T.freq i-2/T.H) (T.freq i+2/T.H))
    have hEq:∑i∈G,f i ξ=∑i∈F,f i ξ:=Finset.sum_subset (Finset.filter_subset _ _) (fun i hi hG=>by
      by_contra! H
      exact hG (Finset.mem_filter.mpr ⟨hi,hFS i H⟩))
    rw [←hEq]
    calc
      _≤(∑i∈G,‖f i ξ‖)^2:=pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _≤(G.card:ℝ)*∑i∈G,‖f i ξ‖^2:=by
        simpa using sq_sum_le_card_mul_sum_sq (s:=G) (f:=fun i=>‖f i ξ‖)
      _≤5*∑i∈F,‖f i ξ‖^2:=mul_le_mul
        (by exact_mod_cast cfjlzTube_overlap_card T F ξ)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _=>sq_nonneg _))
        (Finset.sum_nonneg (fun i _=>sq_nonneg _)) (by norm_num)
  change (∫ξ,‖∑i∈F,f i ξ‖^2)≤_
  calc
    _≤∫ξ,5*∑i∈F,‖f i ξ‖^2:=integral_mono (hSum.integrable_of_hasCompactSupport hS)
      ((integrable_finsetSum _ (fun i _=>hInt i)).const_mul 5) hP
    _=5*∑i∈F,∫ξ,‖f i ξ‖^2:=by rw [integral_const_mul,integral_finsetSum _ (fun i _=>hInt i)]
    _≤5*∑i∈F,4*∑l∈L i,cfjlzTubeMass T h W i l:=mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _=>cfjlzTube_grouped_series_energy T h W hW i (L i))) (by norm_num)
    _=_:=by rw [←Finset.mul_sum];ring

end R532.CFJLZSelection
