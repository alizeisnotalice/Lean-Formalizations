module
public import Gap.Recovery.Section8.ActualM23GeneralAnnulusScore
public import Gap.Recovery.Section10.ActualCommonM21AnnulusFields
public import Gap.Geometry.CommonScaleInitial
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
 {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
 {Q:CommonPhysicalSources hn p pair s ι}

/-- General common-weight sources for the literal score part of (M:23).
No selection, activation, special phase, or additional analytic bound. -/
structure M23GeneralSources (Q:CommonPhysicalSources hn p pair s ι) (c C T M:ℝ) where
  g : ℝ→Amb n→ℝ
  v : ℝ→Amb n→ℝ
  gm : Measurable (Function.uncurry g)
  vm : Measurable (Function.uncurry v)
  Mnonneg : 0≤M
  support : ∀t,∀ᵐy∂weighted ρ,g t y≠0→v t y>0
  vdom : ∀t,∀ᵐy∂weighted ρ,0≤v t y ∧ v t y≤(centralBand c C s Q.scale t).indicator Q.weight y
  gdom : ∀t,∀ᵐy∂weighted ρ,|g t y|≤M*v t y

theorem actual_M23_late_cutoff (B:Transport.Range Q c C T):
    ∃a>0,∀t∈Ioc 0 T,t≤a→∀x,‖x‖=Real.sqrt n→x∉centralBand c C s Q.scale t :=by
  obtain ⟨N,hN,hS⟩:=actual_common_scale_initial_linear Q B.hs
  let a:=c*s/(2*N)
  have ha:0<a:=div_pos (mul_pos B.hc B.hs) (mul_pos (by norm_num) hN)
  have hLa:N*a<c*s:=by
    unfold a
    rw [show N*(c*s/(2*N))=c*s/2 by field_simp]
    exact half_lt_self (mul_pos B.hc B.hs)
  refine ⟨a,ha,?_⟩
  intro t ht ht' x hx he
  exact (not_lt_of_ge he.1) ((hS t ht.1 x hx).trans_lt ((mul_le_mul_of_nonneg_left ht' hN.le).trans_lt hLa))

theorem M23GeneralSources.bound (B:Transport.Range Q c C T){M:ℝ}(J:M23GeneralSources Q c C T M):
    ∃ P≥0,∀t,∀ᵐy∂weighted ρ,‖J.g t y‖≤P ∧ ‖J.v t y‖≤P :=by
  let P:=∑ i∈Q.indices,Q.c i*(Q.component i).M^4
  have hP:0≤P:=Finset.sum_nonneg fun i hi=>mul_nonneg ((Q.positive i hi).le) (by positivity)
  refine ⟨max P (M*P),hP.trans (le_max_left _ _),?_⟩
  intro t
  filter_upwards [J.gdom t,J.vdom t,(Q.weight_bounded B.hs.le).2.2] with y hg hv hy
  have hp: J.v t y≤P:=hv.2.trans ((Set.indicator_le_self' (fun _ _=>(Q.weight_bounded B.hs.le).1 _) _).trans hy)
  rw [Real.norm_eq_abs,Real.norm_of_nonneg hv.1]
  exact ⟨(hg.trans (mul_le_mul_of_nonneg_left hp J.Mnonneg)).trans (le_max_right _ _),hp.trans (le_max_left _ _)⟩

theorem M23GeneralSources.early (B:Transport.Range Q c C T){M:ℝ}(J:M23GeneralSources Q c C T M):
    ∃ a>0,∀t∈Ioc 0 T,t≤a→J.g t=ᵐ[weighted ρ]0∧J.v t=ᵐ[weighted ρ]0:=by
  obtain ⟨a,ha,hcut⟩:=actual_M23_late_cutoff B
  refine ⟨a,ha,?_⟩
  intro t ht hta
  have hv:J.v t=ᵐ[weighted ρ]0:=by
    filter_upwards [pair.2.2.1.2.1,J.vdom t] with y hy hv
    have hN:=hcut t ht hta y hy
    rw [Set.indicator_of_notMem hN] at hv
    exact le_antisymm hv.2 hv.1
  refine ⟨?_,hv⟩
  filter_upwards [hv,J.gdom t] with y hy hg
  change J.v t y=0 at hy
  rw [hy,mul_zero] at hg
  change J.g t y=0
  exact abs_eq_zero.mp (le_antisymm hg (abs_nonneg _))

theorem M23GeneralSources.annulus_input (B:Transport.Range Q c C T){M:ℝ}(J:M23GeneralSources Q c C T M)(t:ℝ):
    MemLp (J.g t) 2 (weighted ρ) ∧ MemLp (J.v t) 2 (weighted ρ) ∧
    (∀ᵐy∂weighted ρ,0≤J.v t y) ∧
    (∀ᵐy∂weighted ρ,J.g t y≠0→0<(centralBand c C s Q.scale t).indicator Q.weight y) ∧
    (∀ᵐy∂weighted ρ,J.g t y^2/((centralBand c C s Q.scale t).indicator Q.weight y)≤M^2*J.v t y):=by
  let _ : IsProbabilityMeasure (weighted ρ):=pair.2.2.1.1
  obtain ⟨P,hP,hB⟩:=J.bound B
  refine ⟨MemLp.of_bound (Measurable.of_uncurry_left J.gm).aestronglyMeasurable P ((hB t).mono fun _ h=>h.1),
    MemLp.of_bound (Measurable.of_uncurry_left J.vm).aestronglyMeasurable P ((hB t).mono fun _ h=>h.2),
    (J.vdom t).mono fun _ h=>h.1,?_,?_⟩
  · filter_upwards [J.support t,J.vdom t] with y hy hv
    intro h
    exact (hy h).trans_le hv.2
  · filter_upwards [J.vdom t,J.gdom t,J.support t] with y hv hg hsup
    by_cases hz:J.g t y=0
    · rw [hz,zero_pow (by decide:2≠(0:ℕ)),zero_div]
      exact mul_nonneg (sq_nonneg M) hv.1
    · have hw:0<(centralBand c C s Q.scale t).indicator Q.weight y:=(hsup hz).trans_le hv.2
      apply (div_le_iff₀ hw).mpr
      have hSq:=pow_le_pow_left₀ (abs_nonneg _) hg 2
      rw [sq_abs,mul_pow] at hSq
      exact hSq.trans (by nlinarith only [mul_le_mul_of_nonneg_left hv.2 (mul_nonneg (sq_nonneg M) hv.1)])
end YauGap.Recovery
