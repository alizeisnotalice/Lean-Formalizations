module
public import R532.OtherEdge.DyadicGeometry
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
namespace R532.OtherEdge
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

def dyadicBad (f:ℝ→ℂ)(lam:ℝ)(I:DyadicInterval):Prop:=
    lam*dyadicWidth I < ∫x in dyadicCell I,‖f x‖

def dyadicMaximalBad (f:ℝ→ℂ)(lam:ℝ)(I:DyadicInterval):Prop:=
    dyadicBad f lam I ∧ ∀n:ℕ,0<n→¬dyadicBad f lam (dyadicAncestor I n)

theorem dyadicBad_upper {f:ℝ→ℂ}(hI:Integrable f){lam:ℝ}(hlam:0<lam){I:DyadicInterval}
    (hBad:dyadicBad f lam I):
    lam*dyadicWidth I<∫x,‖f x‖:=by
  exact hBad.trans_le (setIntegral_le_integral hI.norm (ae_of_all _ (fun _=>norm_nonneg _)))

theorem dyadicAncestor_eventually_good {f:ℝ→ℂ}(hI:Integrable f){lam:ℝ}(hlam:0<lam)(I:DyadicInterval):
    ∃N:ℕ,∀n≥N,¬dyadicBad f lam (dyadicAncestor I n):=by
  have hW:=dyadicWidth_pos I
  have hP:0<lam*dyadicWidth I:=mul_pos hlam hW
  obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt ((∫x,‖f x‖)/(lam*dyadicWidth I)) (show (1:ℝ)<2 by norm_num)
  refine ⟨N,?_⟩
  intro n hn hBad
  have H:=dyadicBad_upper hI hlam hBad
  rw [dyadicAncestor_width] at H
  have hh:= (div_lt_iff₀ hP).1 hN
  have hNn:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) hn) hP.le
  nlinarith only [H,hh,hNn]

theorem dyadicBad_maximal_cover {f:ℝ→ℂ}(hI:Integrable f){lam:ℝ}(hlam:0<lam){I:DyadicInterval}
    (hBad:dyadicBad f lam I):
    ∃J,dyadicMaximalBad f lam J ∧ dyadicCell I⊆dyadicCell J:=by
  obtain ⟨N,hN⟩:=dyadicAncestor_eventually_good hI hlam I
  have hN0:0<N:=by
    by_contra! h
    exact (hN 0 (by omega)) hBad
  let S:Finset ℕ:=(Finset.range N).filter (fun n=>dyadicBad f lam (dyadicAncestor I n))
  have hS:S.Nonempty:=⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN0,hBad⟩⟩
  let n:=S.max' hS
  have hn:n∈S:=S.max'_mem hS
  refine ⟨dyadicAncestor I n,⟨(Finset.mem_filter.mp hn).2,?_⟩,dyadicAncestor_contains I n⟩
  intro m hm hh
  rw [←dyadicAncestor_add] at hh
  by_cases hmN:N≤n+m
  · exact hN (n+m) hmN hh
  · have hM:n+m∈S:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_not_ge hmN),hh⟩
    have H:=Finset.le_max' S _ hM
    change n+m≤n at H
    omega

theorem dyadicMaximalBad_disjoint {f:ℝ→ℂ}{lam:ℝ}{I J:DyadicInterval}
    (hI:dyadicMaximalBad f lam I)(hJ:dyadicMaximalBad f lam J)(hne:I≠J):
    Disjoint (dyadicCell I) (dyadicCell J):=by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases le_total I.1 J.1 with h|h
  · obtain ⟨n,hn⟩:=dyadic_overlap_ancestor h ⟨x,hx,hy⟩
    have hn0:0<n:=by
      by_contra! hh
      have he:n=0:=by omega
      rw [he] at hn
      exact hne hn
    exact hI.2 n hn0 (by rw [hn];exact hJ.1)
  · obtain ⟨n,hn⟩:=dyadic_overlap_ancestor h ⟨x,hy,hx⟩
    have hn0:0<n:=by
      by_contra! hh
      have he:n=0:=by omega
      rw [he] at hn
      exact hne hn.symm
    exact hJ.2 n hn0 (by rw [hn];exact hI.1)

def maximalBadSet (f:ℝ→ℂ)(lam:ℝ):Set ℝ:=⋃I:{I:DyadicInterval//dyadicMaximalBad f lam I},dyadicCell I.val

theorem maximalBadSet_measurable (f:ℝ→ℂ)(lam:ℝ):MeasurableSet (maximalBadSet f lam):=
  MeasurableSet.iUnion (fun I=>dyadicCell_measurable I.val)

theorem continuous_large_covered {f:ℝ→ℂ}(hf:Continuous f)(hI:Integrable f){lam:ℝ}(hlam:0<lam){x:ℝ}
    (hx:lam<‖f x‖):x∈maximalBadSet f lam:=by
  let a:ℝ:=(lam+‖f x‖)/2
  have ha:lam<a:=by dsimp[a];linarith
  have ha':a<‖f x‖:=by dsimp[a];linarith
  have H:{y:ℝ|a<‖f y‖}∈𝓝 x:= (isOpen_lt continuous_const hf.norm).mem_nhds ha'
  obtain ⟨ε,hε,hε'⟩:=Metric.mem_nhds_iff.mp H
  obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt (1/ε) (show (1:ℝ)<2 by norm_num)
  let I:=dyadicAt (-(k:ℤ)) x
  have hW:=dyadicWidth_pos I
  have hW':dyadicWidth I<ε:=by
    unfold I dyadicAt dyadicWidth
    rw [zpow_neg,zpow_natCast]
    have hh:0<(2:ℝ)^k:=by positivity
    rw [←one_div]
    apply (div_lt_iff₀ hh).2
    have H:1<(2:ℝ)^k*ε:=(div_lt_iff₀ hε).mp hk
    linarith
  have hCell:∀y∈dyadicCell I,a≤‖f y‖:=by
    intro y hy
    have hd:dist y x≤dyadicWidth I:=by rw [Real.dist_eq];exact dyadicCell_diam hy (dyadicAt_contains _ _)
    have hDist:dist y x<ε:=hd.trans_lt hW'
    exact le_of_lt (hε' hDist)
  have hIconst:IntegrableOn (fun _ :ℝ=>a) (dyadicCell I):=integrableOn_const
    (by rw [dyadicCell_volume];exact ENNReal.ofReal_ne_top)
  have hJ:=setIntegral_mono_on hIconst hI.norm.integrableOn (dyadicCell_measurable I) hCell
  have he:(∫y in dyadicCell I,a)=a*dyadicWidth I:=by
    rw [setIntegral_const,Measure.real,dyadicCell_volume,ENNReal.toReal_ofReal hW.le,smul_eq_mul,mul_comm]
  rw [he] at hJ
  have hBad:dyadicBad f lam I:=(mul_lt_mul_of_pos_right ha hW).trans_le hJ
  obtain ⟨J,hJ,hIJ⟩:=dyadicBad_maximal_cover hI hlam hBad
  exact mem_iUnion.mpr ⟨⟨J,hJ⟩,hIJ (dyadicAt_contains _ _)⟩

end
end R532.OtherEdge
