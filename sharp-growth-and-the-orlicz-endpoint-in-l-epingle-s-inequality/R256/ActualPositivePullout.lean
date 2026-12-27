module

public import R256.ActualGoodLambdaMoment
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log

/-! ## R256.ActualRandomLuxWindow -/

@[expose] public section

/-! Measurability of actual path variation with random endpoints and the
true stopping-time conditional-window good-lambda transfer. No stochastic
calculus is assumed proved: the conditional bound on the actual
post-crossing window is the remaining local-probability input. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

variable {H : Type*} [NormedAddCommGroup H]

theorem rationalIntervalLux_le_interval (Φ : ℝ→ℝ) (m : ℝ→H) (a b : ℝ) :
    rationalIntervalLux Φ m a b ≤ intervalLux Φ m a b := by
  unfold rationalIntervalLux intervalLux
  refine iSup_le (fun n=>iSup_le (fun q=>?_))
  split_ifs with hq
  · let π := fun i : Fin (n+1)=>(q i:ℝ)
    have hπ : StrictMono π := by
      intro i j hij
      change (q i:ℝ)<(q j:ℝ)
      exact_mod_cast hq.1 hij
    exact le_iSup_of_le n (le_iSup_of_le π (by rw [if_pos ⟨hπ,hq.2⟩]))
  · exact bot_le

section Measurable
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem measurable_rationalIntervalLux_random (m : ℝ→Ω→H)
    (a b : Ω→ℝ) (ha : Measurable a) (hb : Measurable b)
    (hm : ∀ r : ℚ,Measurable (m r)) :
    Measurable (fun ω=>rationalIntervalLux orliczPsi (fun t=>m t ω) (a ω) (b ω)) := by
  unfold rationalIntervalLux
  apply Measurable.iSup
  intro n
  apply Measurable.iSup
  intro q
  by_cases hq : StrictMono q
  · have hset : MeasurableSet {ω | StrictMono q ∧ ∀ i,(q i:ℝ)∈Icc (a ω) (b ω)} := by
      simp only [hq,true_and]
      have he : {ω | ∀ i : Fin (n+1),(q i:ℝ)∈Icc (a ω) (b ω)}=
          ⋂ i : Fin (n+1),({ω | a ω≤(q i:ℝ)}∩{ω | (q i:ℝ)≤b ω}) := by
        ext ω
        simp
      rw [he]
      exact MeasurableSet.iInter (fun i=>(measurableSet_le ha measurable_const).inter
        (measurableSet_le measurable_const hb))
    exact Measurable.ite hset (measurable_continuousLuxPartition_psi (fun i=>(q i:ℝ)) m (fun i=>hm (q i))) measurable_const
  · have he : (fun ω=>if StrictMono q ∧ ∀ i,(q i:ℝ)∈Icc (a ω) (b ω)
        then continuousLuxPartition orliczPsi (fun t=>m t ω) (fun i=>(q i:ℝ)) else 0)=
        (fun _ : Ω=>(0:ℝ≥0∞)) := by funext ω; rw [if_neg (fun H=>hq H.1)]
    rw [he]
    exact measurable_const

theorem measurable_intervalLux_random (m : ℝ→Ω→H)
    (a b : Ω→ℝ) (ha : Measurable a) (hb : Measurable b)
    (hm : ∀ r : ℚ,Measurable (m r))
    (hC : ∀ ω,ContinuousOn (fun t=>m t ω) (Icc (a ω) (b ω))) :
    Measurable (fun ω=>intervalLux orliczPsi (fun t=>m t ω) (a ω) (b ω)) := by
  have he (ω : Ω) : intervalLux orliczPsi (fun t=>m t ω) (a ω) (b ω)=
      rationalIntervalLux orliczPsi (fun t=>m t ω) (a ω) (b ω) := by
    by_cases h : a ω<b ω
    · exact intervalLux_eq_rational _ h (hC ω)
    · have hzero := intervalLux_eq_zero_of_le (fun t=>m t ω) (le_of_not_gt h)
      have hle := rationalIntervalLux_le_interval orliczPsi (fun t=>m t ω) (a ω) (b ω)
      rw [hzero] at hle ⊢
      exact le_antisymm bot_le hle
  simp_rw [he]
  exact measurable_rationalIntervalLux_random m a b ha hb hm
end Measurable

section StochasticReceiver
variable {Ω : Type*} {mspace : MeasurableSpace Ω}
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- Actual random half-interval at each sample, clipped only to the
deterministic unit window. No substitution by fixed times. -/
def luxWindowTail (m : ℝ→Ω→H) (σ : Ω→ℝ) (d lam : ℝ) : Set Ω :=
  {ω | lam < (intervalLux orliczPsi (fun t=>m t ω) (min 1 (σ ω)) (min 1 (σ ω+d))).toReal}

theorem measurable_luxWindowTail (m : ℝ→Ω→H) (σ : Ω→ℝ)
    (hσ : Measurable σ) (hs : ∀ ω,0≤σ ω)
    (hm : ∀ r : ℚ,Measurable (m r))
    (hC : ∀ ω,ContinuousOn (fun t=>m t ω) (Icc 0 1))
    {d lam : ℝ} (hd : 0≤d) : MeasurableSet (luxWindowTail m σ d lam) := by
  apply measurableSet_lt measurable_const
  apply ENNReal.measurable_toReal.comp
  apply measurable_intervalLux_random m _ _ (measurable_const.min hσ)
    (measurable_const.min (hσ.add measurable_const)) hm
  intro ω
  apply (hC ω).mono
  intro x hx
  exact ⟨(le_min (by norm_num) (hs ω)).trans hx.1,
    hx.2.trans (min_le_left _ _)⟩

theorem measurable_stopped_accumulatedLux (f : Filtration ℝ mspace) (m : ℝ→Ω→H)
    (hM : ∀ t,Measurable[f t] (m t)) (hC : ∀ ω,ContinuousOn (fun t=>m t ω) (Icc 0 1))
    (τ : Ω→ℝ) (hτ : IsStoppingTime f (fun ω => (τ ω : WithTop ℝ))) (hτI : ∀ ω,τ ω∈Icc (0:ℝ) 1) :
    Measurable (fun ω=>accumulatedLux (fun t=>m t ω) (τ ω)) := by
  have ht : Measurable τ := by
    have hNew := (hτ.measurable_of_le (i:=1) (fun ω => WithTop.coe_le_coe.mpr (hτI ω).2)).mono (f.le 1) le_rfl
    simpa only [WithTop.untopD_coe] using hNew.untopD (0:ℝ)
  apply ENNReal.measurable_toReal.comp
  apply measurable_intervalLux_random m (fun _=>0) τ measurable_const ht
    (fun r=>(hM r).mono (f.le _) le_rfl)
  intro ω
  exact (hC ω).mono (fun x hx=>⟨hx.1,hx.2.trans (hτI ω).2⟩)

/-- Actual stopped good-lambda distribution inequality from the
conditional probability bound on the genuine random post-crossing
local window (duration δ²λ²). The conditioning is the exact stopped
sigma-algebra. -/
theorem actual_stoppedLux_goodLambda (μ : Measure Ω) (f : Filtration ℝ mspace)
    (m : ℝ→Ω→H) (hM : ∀ t,Measurable[f t] (m t))
    (hC : ∀ ω,ContinuousOn (fun t=>m t ω) (Icc 0 1))
    (hfin : ∀ ω,(∫⁻ x in Icc (0:ℝ) 1,allocationPhi orliczPsi (fun t=>m t ω) x)≠⊤)
    (τ : Ω→ℝ) (hτ : IsStoppingTime f (fun ω => (τ ω : WithTop ℝ))) (hτI : ∀ ω,τ ω∈Icc (0:ℝ) 1)
    {δ lam A : ℝ} (hδ : 0<δ) (hlam : 0<lam)
    (hwindow :
      let σ := fun ω=>firstCrossing (accumulatedLux (fun t=>m t ω)) lam
      let hσ := actual_lux_firstCrossing_isStoppingTime f m hM hC hfin lam
      ∀ D : Set Ω,MeasurableSet[hσ.measurableSpace] D →
        μ (D∩luxWindowTail m σ (δ^2*lam^2) lam)≤ENNReal.ofReal A*μ D) :
    μ {ω | 2*lam<accumulatedLux (fun t=>m t ω) (τ ω)}≤
      μ {ω | δ*lam<Real.sqrt (τ ω)}+ENNReal.ofReal A*μ {ω | lam≤accumulatedLux (fun t=>m t ω) (τ ω)} := by
  let σ := fun ω=>firstCrossing (accumulatedLux (fun t=>m t ω)) lam
  let hσ := actual_lux_firstCrossing_isStoppingTime f m hM hC hfin lam
  let D := {ω | σ ω≤τ ω}
  let W := luxWindowTail m σ (δ^2*lam^2) lam
  let E := {ω | 2*lam<accumulatedLux (fun t=>m t ω) (τ ω)}
  let B := {ω | δ*lam<Real.sqrt (τ ω)}
  have hD : MeasurableSet[hσ.measurableSpace] D := by
    simpa only [D,σ,WithTop.coe_le_coe] using IsStoppingTime.measurableSet_le_stopping_time hσ hτ
  have hDeq : D={ω | lam≤accumulatedLux (fun t=>m t ω) (τ ω)} := by
    ext ω
    obtain ⟨hf,huc⟩ := actual_accumulated_intervalLux_continuous _ (hC ω) (hfin ω)
    exact firstCrossing_le_iff huc.continuousOn (accumulatedLux_mono _ hf) lam (hτI ω)
  have hsub : E⊆B∪(D∩W) := by
    intro ω hω
    by_cases hBad : ω∈B
    · exact Or.inl hBad
    · obtain ⟨hsτ,hsI,hlevel,htail⟩ := actual_lux_crossing_tail _ (hC ω) (hfin ω) hlam (hτI ω) hω
      have hτdur : τ ω≤δ^2*lam^2 := by
        have hh : Real.sqrt (τ ω)≤δ*lam := le_of_not_gt hBad
        have HH := pow_le_pow_left₀ (Real.sqrt_nonneg (τ ω)) hh 2
        rw [Real.sq_sqrt (hτI ω).1,mul_pow] at HH
        exact HH
      have htime : τ ω≤σ ω+δ^2*lam^2 := le_trans hτdur (le_add_of_nonneg_left hsI.1)
      have htailfin : intervalLux orliczPsi (fun t=>m t ω) (σ ω) (min 1 (σ ω+δ^2*lam^2))≠⊤ := by
        obtain ⟨hf,huc⟩ := actual_accumulated_intervalLux_continuous _ (hC ω) (hfin ω)
        exact ne_top_of_le_ne_top (hf 1 (by norm_num)) (intervalLux_mono _ _ (fun x hx=>⟨hsI.1.trans hx.1,hx.2.trans (min_le_left _ _)⟩))
      have hmono := intervalLux_mono orliczPsi (fun t=>m t ω)
        (show Icc (σ ω) (τ ω)⊆Icc (σ ω) (min 1 (σ ω+δ^2*lam^2)) from fun x hx=>
          ⟨hx.1,hx.2.trans (le_min (hτI ω).2 htime)⟩)
      have hw : ω∈W := by
        change lam<(intervalLux orliczPsi (fun t=>m t ω) (min 1 (σ ω)) (min 1 (σ ω+δ^2*lam^2))).toReal
        rw [min_eq_right hsI.2]
        exact htail.trans_le (ENNReal.toReal_mono htailfin hmono)
      exact Or.inr ⟨hsτ,hw⟩
  change μ E≤μ B+ENNReal.ofReal A*μ {ω | lam≤accumulatedLux (fun t=>m t ω) (τ ω)}
  rw [←hDeq]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add_right (hwindow D hD) _))

/-- Actual stopped critical variation moment estimate conditional only on
the local post-crossing window probability bound and finite truncated
moment. This supplies the good-lambda integration step on the true
filtration and true random endpoints, not on an abstract variation model. -/
theorem actual_stoppedLux_moment_from_conditional_windows (μ : Measure Ω)
    (f : Filtration ℝ mspace) (m : ℝ→Ω→H) (hM : ∀ t,Measurable[f t] (m t))
    (hC : ∀ ω,ContinuousOn (fun t=>m t ω) (Icc 0 1))
    (hfin : ∀ ω,(∫⁻ x in Icc (0:ℝ) 1,allocationPhi orliczPsi (fun t=>m t ω) x)≠⊤)
    (τ : Ω→ℝ) (hτ : IsStoppingTime f (fun ω => (τ ω : WithTop ℝ))) (hτI : ∀ ω,τ ω∈Icc (0:ℝ) 1)
    {p δ A : ℝ} (hp : 0<p) (hδ : 0<δ) (hA : 0≤A) (hA' : A<((2:ℝ)^p)⁻¹)
    (hmoment : (∫⁻ ω,ENNReal.ofReal ((accumulatedLux (fun t=>m t ω) (τ ω))^p) ∂μ)≠⊤)
    (hwindow : ∀ lam>0,
      let σ := fun ω=>firstCrossing (accumulatedLux (fun t=>m t ω)) lam
      let hσ := actual_lux_firstCrossing_isStoppingTime f m hM hC hfin lam
      ∀ D : Set Ω,MeasurableSet[hσ.measurableSpace] D →
        μ (D∩luxWindowTail m σ (δ^2*lam^2) lam)≤ENNReal.ofReal A*μ D) :
    ∫⁻ ω,ENNReal.ofReal ((accumulatedLux (fun t=>m t ω) (τ ω))^p) ∂μ ≤
      ENNReal.ofReal (((δ^p)⁻¹)/(((2:ℝ)^p)⁻¹-A))*∫⁻ ω,ENNReal.ofReal ((Real.sqrt (τ ω))^p) ∂μ := by
  let U := fun ω=>accumulatedLux (fun t=>m t ω) (τ ω)
  let V := fun ω=>Real.sqrt (τ ω)
  have hUm : Measurable U := measurable_stopped_accumulatedLux f m hM hC τ hτ hτI
  have ht : Measurable τ := by
    have hNew := (hτ.measurable_of_le (i:=1) (fun ω => WithTop.coe_le_coe.mpr (hτI ω).2)).mono (f.le 1) le_rfl
    simpa only [WithTop.untopD_coe] using hNew.untopD (0:ℝ)
  have hVm : Measurable V := Real.continuous_sqrt.measurable.comp ht
  exact actual_goodLambda_moment μ U V (fun ω=>ENNReal.toReal_nonneg) (fun ω=>Real.sqrt_nonneg _)
    hUm hVm hp hδ hA hA' hmoment
    (fun lam hlam=>actual_stoppedLux_goodLambda μ f m hM hC hfin τ hτ hτI hδ hlam (hwindow lam hlam))

end StochasticReceiver
end
end R256.Actual

end

/-! ## R256.ActualDiscreteLuxSplit -/

@[expose] public section

/-! Actual discrete Luxemburg partition subadditivity without requiring a
continuous interpolating path. Repeated endpoints after clamping are
removed exactly by a head-tail induction preserving every zero-diagonal
increment cost. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

variable {H : Type*} [NormedAddCommGroup H]

theorem monotone_partition_remove_repetitions {α : Type*} [LinearOrder α]
    {n : ℕ} (π : Fin (n+1)→α) (hπ : Monotone π) :
    ∃ (k : ℕ) (ψ : Fin (k+1)→α),StrictMono ψ ∧ ψ 0=π 0 ∧ ψ (Fin.last k)=π (Fin.last n) ∧
      ∀ C : α→α→ℝ,(∀ x,C x x=0)→
        (∑ i : Fin n,C (π i.castSucc) (π i.succ))=∑ i : Fin k,C (ψ i.castSucc) (ψ i.succ) := by
  induction n with
  | zero =>
    refine ⟨0,π,?_,rfl,rfl,fun _ _=>rfl⟩
    intro i j hij
    rw [Fin.eq_zero i,Fin.eq_zero j] at hij
    exact False.elim (lt_irrefl _ hij)
  | succ n ih =>
    let τ := Fin.tail π
    have hτ : Monotone τ := fun i j hij=>hπ (Fin.succ_le_succ_iff.mpr hij)
    obtain ⟨k,ψ,hψ,hfirst,hlast,hcost⟩ := ih τ hτ
    have hsplit (C : α→α→ℝ) :
        (∑ i : Fin (n+1),C (π i.castSucc) (π i.succ))=
          C (π 0) (τ 0)+∑ i : Fin n,C (τ i.castSucc) (τ i.succ) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.castSucc_zero,τ,Fin.tail]
      simp only [Fin.succ_castSucc]
    have hhead : π 0≤τ 0 := hπ (Fin.zero_le _)
    rcases eq_or_lt_of_le hhead with hzero|hpos
    · refine ⟨k,ψ,hψ,hfirst.trans hzero.symm,?_,fun C hC=>?_⟩
      · simpa only [τ,Fin.tail,Fin.succ_last] using hlast
      · rw [hsplit,hzero,hC,zero_add,hcost C hC]
    · let ψ' : Fin (k+2)→α := Fin.cons (π 0) ψ
      have hψ' : StrictMono ψ' := by
        apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        refine Fin.cases ?_ (fun j=>?_) i
        · simpa only [ψ',Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,←hfirst] using hpos
        · rw [←Fin.succ_castSucc]
          simpa only [ψ',Fin.cons_succ] using hψ (Fin.castSucc_lt_succ (i:=j))
      refine ⟨k+1,ψ',hψ',Fin.cons_zero _ _,?_,fun C hC=>?_⟩
      · simpa only [ψ',Fin.cons_last,τ,Fin.tail,Fin.succ_last] using hlast
      · rw [hsplit,hcost C hC,Fin.sum_univ_succ]
        simp only [ψ',Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,←Fin.succ_castSucc,hfirst]

def discreteIntervalLux (Φ : ℝ→ℝ) (m : ℕ→H) (a b : ℕ) : ℝ≥0∞ :=
  ⨆ n : ℕ,⨆ π : Fin (n+1)→ℕ,if StrictMono π ∧ ∀ i,π i∈Icc a b
    then luxPartition Φ m π else 0

theorem discreteIntervalLux_mono (Φ : ℝ→ℝ) (m : ℕ→H) {a b c d : ℕ}
    (h : Icc a b⊆Icc c d) : discreteIntervalLux Φ m a b ≤ discreteIntervalLux Φ m c d := by
  unfold discreteIntervalLux
  refine iSup_le (fun n=>iSup_le (fun π=>?_))
  split_ifs with hπ
  · exact le_iSup_of_le n (le_iSup_of_le π (by rw [if_pos ⟨hπ.1,fun i=>h (hπ.2 i)⟩]))
  · exact bot_le

theorem discreteIntervalLux_mono_modular {Φ : ℝ→ℝ} (hΦ : MonotoneOn Φ (Ici 0))
    (hzero : Φ 0=0) (m : ℕ→H) {a b : ℕ} {t : ℝ} (ht : 0<t)
    {n : ℕ} (π : Fin (n+1)→ℕ) (hπ : Monotone π) (hI : ∀ i,π i∈Icc a b)
    (h : discreteIntervalLux Φ m a b<ENNReal.ofReal t) : modular Φ m π t≤1 := by
  obtain ⟨k,ψ,hψ,h0,hlast,hC⟩ := monotone_partition_remove_repetitions π hπ
  have hψI : ∀ i,ψ i∈Icc a b := by
    intro i
    exact ⟨(hI 0).1.trans (h0 ▸ hψ.monotone (Fin.zero_le i)),
      (hψ.monotone (Fin.le_last i)).trans (hlast ▸ (hI (Fin.last n)).2)⟩
  have hle : luxPartition Φ m ψ≤discreteIntervalLux Φ m a b := by
    unfold discreteIntervalLux
    exact le_iSup_of_le k (le_iSup_of_le ψ (by rw [if_pos ⟨hψ,hψI⟩]))
  have hs := sInf_lt_iff.mp (hle.trans_lt h)
  obtain ⟨v,⟨s,hs,hmod,rfl⟩,hlt⟩ := hs
  have hst := (ENNReal.ofReal_lt_ofReal_iff ht).mp hlt
  have he : modular Φ m π t=modular Φ m ψ t :=
    hC (fun a b=>Φ (‖m b-m a‖/t)) (fun _=>by simp [hzero])
  rw [he]
  exact (modular_antitone_pos Φ hΦ m ψ hs hst.le).trans hmod

theorem discreteIntervalLux_le_of_modular (Φ : ℝ→ℝ) (m : ℕ→H) {a b : ℕ}
  {t : ℝ} (ht : 0<t) (h : ∀ n (π : Fin (n+1)→ℕ),StrictMono π→(∀ i,π i∈Icc a b)→
    modular Φ m π t≤1) : discreteIntervalLux Φ m a b≤ENNReal.ofReal t := by
  unfold discreteIntervalLux
  refine iSup_le (fun n=>iSup_le (fun π=>?_))
  split_ifs with hπ
  · exact sInf_le ⟨t,ht,h n π hπ.1 hπ.2,rfl⟩
  · exact bot_le

/-- Genuine discrete time splitting with all jumps retained. -/
theorem discreteIntervalLux_subadditive (m : ℕ→H) {a b c : ℕ}
    (hab : a≤b) (hbc : b≤c) :
    discreteIntervalLux orliczPsi m a c ≤ discreteIntervalLux orliczPsi m a b+
      discreteIntervalLux orliczPsi m b c := by
  let U := discreteIntervalLux orliczPsi m a b
  let V := discreteIntervalLux orliczPsi m b c
  change discreteIntervalLux orliczPsi m a c≤U+V
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfin
  have hU := (ENNReal.add_lt_top.mp hfin).1.ne
  have hV := (ENNReal.add_lt_top.mp hfin).2.ne
  let x := U.toReal+(ε:ℝ)/2
  let y := V.toReal+(ε:ℝ)/2
  have hx0 : 0<x := by dsimp [x]; positivity
  have hy0 : 0<y := by dsimp [y]; positivity
  have hx : U<ENNReal.ofReal x := by
    rw [←ENNReal.ofReal_toReal hU]
    exact (ENNReal.ofReal_lt_ofReal_iff hx0).2 (by dsimp [x]; exact lt_add_of_pos_right _ (by positivity))
  have hy : V<ENNReal.ofReal y := by
    rw [←ENNReal.ofReal_toReal hV]
    exact (ENNReal.ofReal_lt_ofReal_iff hy0).2 (by dsimp [y]; exact lt_add_of_pos_right _ (by positivity))
  have heq : ENNReal.ofReal (x+y)=U+V+ε := by
    rw [show x+y=U.toReal+V.toReal+(ε:ℝ) by dsimp [x,y]; ring,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hU,ENNReal.ofReal_toReal hV,ENNReal.ofReal_coe_nnreal]
  rw [←heq]
  apply discreteIntervalLux_le_of_modular _ m (add_pos hx0 hy0)
  intro n π hπ hp
  let p := fun i=>min (π i) b
  let q := fun i=>max (π i) b
  have hpI (i : Fin (n+1)) : p i∈Icc a b := ⟨le_min (hp i).1 hab,min_le_right _ _⟩
  have hqI (i : Fin (n+1)) : q i∈Icc b c := ⟨le_max_right _ _,max_le (hp i).2 hbc⟩
  have hP := discreteIntervalLux_mono_modular actual_psi_monotone (by simp) m hx0 p
    (fun i j hij=>min_le_min_right _ (hπ.monotone hij)) hpI hx
  have hQ := discreteIntervalLux_mono_modular actual_psi_monotone (by simp) m hy0 q
    (fun i j hij=>max_le_max_right _ (hπ.monotone hij)) hqI hy
  let X := fun i : Fin n=>increment m p i
  let Y := fun i : Fin n=>increment m q i
  apply le_trans _ (psi_modular_triangle X Y (fun i=>norm_nonneg _) (fun i=>norm_nonneg _) hx0 hy0 hP hQ)
  apply Finset.sum_le_sum
  intro i hi
  apply actual_psi_monotone (show increment m π i/(x+y)∈Ici 0 from div_nonneg (norm_nonneg _) (add_pos hx0 hy0).le)
    (show (X i+Y i)/(x+y)∈Ici 0 from div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (add_pos hx0 hy0).le)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have H : m (π i.succ)-m (π i.castSucc)=
      (m (p i.succ)-m (p i.castSucc))+(m (q i.succ)-m (q i.castSucc)) := by
    rcases le_or_gt (π i.succ) b with ht|ht
    · have hs := (hπ.monotone (Fin.castSucc_le_succ i)).trans ht
      simp [p,q,min_eq_left ht,min_eq_left hs,max_eq_right ht,max_eq_right hs]
    · rcases le_or_gt b (π i.castSucc) with hs|hs
      · have hj := hs.trans (hπ.monotone (Fin.castSucc_le_succ i))
        simp [p,q,min_eq_right hj,min_eq_right hs,max_eq_left hj,max_eq_left hs]
      · simp only [p,q,min_eq_right ht.le,min_eq_left hs.le,max_eq_left ht.le,max_eq_right hs.le]
        abel
  unfold increment X Y
  rw [H]
  exact norm_add_le _ _

end
end R256.Actual

end

/-! ## R256.ActualSparsePath -/

@[expose] public section

/-! Genuine discrete sparse path decomposition for the critical gauge.
The pre-stop paths, crossing increments and active stopping-node budgets
are the actual Luxemburg seminorm, not scalar placeholder quantities. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H]

theorem discreteIntervalLux_same (m : ℕ→H) (a : ℕ) : discreteIntervalLux orliczPsi m a a=0 := by
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfin
  change discreteIntervalLux orliczPsi m a a≤(0:ℝ≥0∞)+ε
  rw [zero_add,←ENNReal.ofReal_coe_nnreal]
  apply discreteIntervalLux_le_of_modular _ m (by exact_mod_cast hε)
  intro n π hπ hmem
  have he (i : Fin (n+1)) : π i=a := le_antisymm (hmem i).2 (hmem i).1
  simp [modular,increment,he]

theorem psi_one_le : orliczPsi 1≤1 :=
  (orliczPsi_le one_pos).trans (by simp; exact (inv_le_one₀ (orliczL_pos one_pos)).mpr (one_le_orliczL one_pos))

theorem discreteIntervalLux_adjacent_le (m : ℕ→H) (a : ℕ) :
    discreteIntervalLux orliczPsi m a (a+1)≤ENNReal.ofReal ‖m (a+1)-m a‖ := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  rw [←ENNReal.ofReal_coe_nnreal,←ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
  let t := ‖m (a+1)-m a‖+(ε:ℝ)
  have ht : 0<t := by dsimp [t]; positivity
  apply discreteIntervalLux_le_of_modular _ m ht
  intro n π hπ hmem
  let e : Fin (n+1)→Fin 2 := fun i=>⟨π i-a,by have H := (hmem i).2; omega⟩
  have hei : Function.Injective e := by
    intro i j h
    apply hπ.injective
    have H := congrArg Fin.val h
    change π i-a=π j-a at H
    have hi := (hmem i).1
    have hj := (hmem j).1
    omega
  have hcard := Fintype.card_le_of_injective e hei
  simp only [Fintype.card_fin] at hcard
  have hn : n≤1 := by omega
  have hcost (i : Fin n) : orliczPsi (increment m π i/t)≤1 := by
    have hstrict := hπ (Fin.castSucc_lt_succ (i:=i))
    have hi := hmem i.castSucc
    have hj := hmem i.succ
    have hi0 := hi.1
    have hj1 := hj.2
    have hi' : π i.castSucc=a := by omega
    have hj' : π i.succ=a+1 := by omega
    unfold increment
    rw [hi',hj']
    apply (actual_psi_monotone (show ‖m (a+1)-m a‖/t∈Ici 0 from div_nonneg (norm_nonneg _) ht.le) (by norm_num) ?_).trans psi_one_le
    exact (div_le_one ht).2 (by dsimp [t]; linarith [show 0≤(ε:ℝ) by positivity])
  unfold modular
  calc
    _ ≤ ∑ _i : Fin n,(1:ℝ) := Finset.sum_le_sum (fun i _=>hcost i)
    _ ≤ 1 := by simp; exact_mod_cast hn

theorem discreteIntervalLux_sum_blocks (m : ℕ→H) {n : ℕ} (s : Fin (n+1)→ℕ)
    (hs : Monotone s) :
    discreteIntervalLux orliczPsi m (s 0) (s (Fin.last n))≤
      ∑ i : Fin n,discreteIntervalLux orliczPsi m (s i.castSucc) (s i.succ) := by
  induction n with
  | zero => simp [Fin.eq_zero,discreteIntervalLux_same]
  | succ n ih =>
    let τ := Fin.tail s
    have hτ : Monotone τ := fun i j hij=>hs (Fin.succ_le_succ_iff.mpr hij)
    have hstep := discreteIntervalLux_subadditive m (hs (Fin.zero_le (0:Fin (n+1)).succ))
      (hs (Fin.le_last (0:Fin (n+1)).succ))
    rw [Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero,←Fin.succ_castSucc]
    apply le_trans hstep
    apply add_le_add_right _ _
    simpa only [τ,Fin.tail,Fin.succ_last] using ih τ hτ

/-- Literal pathwise sparse domination, on actual increasing active nodes.
The first term stops just before the next crossing; the overshoot is paid
by the next active node exactly once. -/
theorem actual_sparse_path_bound (m : ℕ→H) (F : ℕ→ℝ) (hF : ∀ n,0≤F n)
    (hMF : ∀ n,‖m n‖≤F n) {K : ℝ} (hK : 0≤K) {N k : ℕ}
    (s : Fin (k+1)→ℕ) (hs : StrictMono s) (h0 : s 0=0) (hN : s (Fin.last k)≤N)
    (hpre : ∀ i : Fin k,discreteIntervalLux orliczPsi m (s i.castSucc) (s i.succ-1)≤
        ENNReal.ofReal (K*F (s i.castSucc)))
    (hmax : ∀ i : Fin k,F (s i.succ-1)≤K*F (s i.castSucc))
    (hlast : discreteIntervalLux orliczPsi m (s (Fin.last k)) N≤ENNReal.ofReal (K*F (s (Fin.last k)))) :
    discreteIntervalLux orliczPsi m 0 N≤ENNReal.ofReal ((2*K+1)*∑ i : Fin (k+1),F (s i)) := by
  have hblocks (i : Fin k) : discreteIntervalLux orliczPsi m (s i.castSucc) (s i.succ)≤
      ENNReal.ofReal (2*K*F (s i.castSucc)+F (s i.succ)) := by
    have hstrict := hs (Fin.castSucc_lt_succ (i:=i))
    have hpred : s i.castSucc≤ s i.succ-1 := by omega
    have hsucc : s i.succ-1+1=s i.succ := by omega
    have hadj := discreteIntervalLux_adjacent_le m (s i.succ-1)
    rw [hsucc] at hadj
    have htri : ‖m (s i.succ)-m (s i.succ-1)‖≤F (s i.succ)+K*F (s i.castSucc) :=
      (norm_sub_le _ _).trans (add_le_add (hMF _) ((hMF _).trans (hmax i)))
    calc
      _ ≤ discreteIntervalLux orliczPsi m (s i.castSucc) (s i.succ-1)+
          discreteIntervalLux orliczPsi m (s i.succ-1) (s i.succ) :=
        discreteIntervalLux_subadditive m hpred (Nat.sub_le _ _)
      _ ≤ ENNReal.ofReal (K*F (s i.castSucc))+ENNReal.ofReal ‖m (s i.succ)-m (s i.succ-1)‖ :=
        add_le_add (hpre i) hadj
      _ = ENNReal.ofReal (K*F (s i.castSucc)+‖m (s i.succ)-m (s i.succ-1)‖) := by
        rw [ENNReal.ofReal_add (mul_nonneg hK (hF _)) (norm_nonneg _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  have hsum : discreteIntervalLux orliczPsi m 0 N≤
      (∑ i : Fin k,ENNReal.ofReal (2*K*F (s i.castSucc)+F (s i.succ)))+
        ENNReal.ofReal (K*F (s (Fin.last k))) := by
    have hmain := discreteIntervalLux_sum_blocks m s hs.monotone
    have hstep := discreteIntervalLux_subadditive m (hs.monotone (Fin.zero_le (Fin.last k))) hN
    rw [h0] at hmain hstep
    exact hstep.trans (add_le_add (hmain.trans (Finset.sum_le_sum (fun i _=>hblocks i))) hlast)
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>add_nonneg (mul_nonneg (by positivity) (hF _)) (hF _)),
    ←ENNReal.ofReal_add (Finset.sum_nonneg (fun i _=>add_nonneg (mul_nonneg (by positivity) (hF _)) (hF _)))
      (mul_nonneg hK (hF _))] at hsum
  apply hsum.trans
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  have hs0 := Fin.sum_univ_castSucc (fun i=>F (s i))
  have hs1 := Fin.sum_univ_succ (fun i=>F (s i))
  have he : (∑ i : Fin k,F (s i.succ))≤∑ i : Fin (k+1),F (s i) := by linarith [hF (s 0)]
  calc
    _ ≤ 2*K*(∑ i : Fin k,F (s i.castSucc))+ (∑ i : Fin (k+1),F (s i)) +
        (2*K)*F (s (Fin.last k)) := by nlinarith [mul_nonneg hK (hF (s (Fin.last k)))]
    _ = _ := by rw [hs0]; ring

end
end R256.Actual

end

/-! ## R256.ActualSparseStops -/

@[expose] public section

/-! Genuine finite-horizon discrete sparse stopping rules, using the
actual path variation and the actual nonnegative maximal input process.
These rules are stopping times in the original filtration. The
conditional probability sparsity estimate from the weak bound is a
separate step. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H]

def sparseCrossing (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) (s n : ℕ) : Prop :=
  0<F s ∧ (ENNReal.ofReal (K*F s)<discreteIntervalLux orliczPsi m s n ∨ K*F s<F n)

def sparseCandidates (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) (N s : ℕ) : Finset ℕ :=
  (Finset.range (N+1)).filter (fun n=>s<n ∧ sparseCrossing m F K s n)

def sparseNext (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) (N s : ℕ) : ℕ :=
  if h : (sparseCandidates m F K N s).Nonempty then (sparseCandidates m F K N s).min' h else N+1

theorem sparseNext_le_sentinel (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) (N s : ℕ) :
    sparseNext m F K N s≤N+1 := by
  unfold sparseNext
  split_ifs with h
  · have HH := Finset.min'_mem _ h
    have H := Finset.mem_range.mp (Finset.mem_filter.mp HH).1
    exact H.le
  · rfl

theorem sparseNext_gt_of_active (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) {N s : ℕ} (hs : s≤N) :
    s<sparseNext m F K N s := by
  unfold sparseNext
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2.1
  · omega

theorem sparseNext_sentinel_fixed (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) (N : ℕ) :
    sparseNext m F K N (N+1)=N+1 := by
  have hn : ¬(sparseCandidates m F K N (N+1)).Nonempty := by
    rintro ⟨n,hn⟩
    have h := Finset.mem_filter.mp hn
    have hlt := Finset.mem_range.mp h.1
    omega
  simp [sparseNext,hn]

theorem sparseNext_le_iff {m : ℕ→H} {F : ℕ→ℝ} {K : ℝ} {N s r : ℕ} (hr : r≤N) :
    sparseNext m F K N s≤r ↔ ∃ n≤r,s<n ∧ n≤N ∧ sparseCrossing m F K s n := by
  unfold sparseNext
  split_ifs with h
  · constructor
    · intro hn
      have hmem := Finset.min'_mem _ h
      exact ⟨_,hn,(Finset.mem_filter.mp hmem).2.1,by have H:=Finset.mem_range.mp (Finset.mem_filter.mp hmem).1; omega,
        (Finset.mem_filter.mp hmem).2.2⟩
    · rintro ⟨n,hn,hs,hnN,hcross⟩
      exact (Finset.min'_le _ n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hs,hcross⟩)).trans hn
  · constructor
    · intro hn; omega
    · rintro ⟨n,hn,hs,hnN,hcross⟩
      exact False.elim (h ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hs,hcross⟩⟩)

def sparseStop (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) (N : ℕ) : ℕ→ℕ
  | 0 => 0
  | j+1 => sparseNext m F K N (sparseStop m F K N j)

theorem sparseStop_le_sentinel (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) (N j : ℕ) :
    sparseStop m F K N j≤N+1 := by
  cases j with
  | zero => simp [sparseStop]
  | succ j => exact sparseNext_le_sentinel _ _ _ _ _

theorem sparseStop_succ_gt_of_active (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) (N j : ℕ)
    (h : sparseStop m F K N j≤N) : sparseStop m F K N j<sparseStop m F K N (j+1) :=
  sparseNext_gt_of_active _ _ _ h

theorem sparseStop_ge_index (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) (N j : ℕ) (hj : j≤N+1) :
    j≤ sparseStop m F K N j := by
  induction j with
  | zero => simp [sparseStop]
  | succ j ih =>
    have hprev := sparseStop_le_sentinel m F K N j
    by_cases h : sparseStop m F K N j≤N
    · exact (Nat.succ_le_succ (ih (by omega))).trans (sparseStop_succ_gt_of_active _ _ _ _ _ h)
    · have he : sparseStop m F K N j=N+1 := by omega
      change j+1≤ sparseNext m F K N (sparseStop m F K N j)
      rw [he,sparseNext_sentinel_fixed]
      exact hj

theorem sparseStop_sentinel (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) (N : ℕ) :
    sparseStop m F K N (N+1)=N+1 :=
  le_antisymm (sparseStop_le_sentinel _ _ _ _ _) (sparseStop_ge_index _ _ _ _ _ le_rfl)

theorem discreteIntervalLux_zero_path (m : ℕ→H) {a b : ℕ}
    (h : ∀ n∈Icc a b,m n=0) : discreteIntervalLux orliczPsi m a b=0 := by
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfin
  change discreteIntervalLux orliczPsi m a b≤(0:ℝ≥0∞)+ε
  rw [zero_add,←ENNReal.ofReal_coe_nnreal]
  apply discreteIntervalLux_le_of_modular _ m (by exact_mod_cast hε)
  intro n π hπ hmem
  simp [modular,increment,h (π _) (hmem _)]

/-- The true pre-crossing path and maximal value bounds, before the next
active node or sentinel. The zero event is explicitly restricted to the
zero-persistence property of a nonnegative conditional input process. -/
theorem sparse_next_prebound (m : ℕ→H) (F : ℕ→ℝ) (hF : ∀ n,0≤F n)
    (hMF : ∀ n,‖m n‖≤F n) {K : ℝ} (hK : 1≤K) {N s n : ℕ}
    (hzero : F s=0→∀ j∈Icc s N,F j=0)
    (hsn : s≤n) (hnN : n≤N) (hn : n<sparseNext m F K N s) :
    discreteIntervalLux orliczPsi m s n≤ENNReal.ofReal (K*F s) ∧ F n≤K*F s := by
  by_cases hz : F s=0
  · have hzM (j : ℕ) (hj : j∈Icc s n) : m j=0 := by
      have hh := hMF j
      rw [hzero hz j ⟨hj.1,hj.2.trans hnN⟩] at hh
      exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
    simp [discreteIntervalLux_zero_path m hzM,hz,hzero hz n ⟨hsn,hnN⟩]
  · have hFs : 0<F s := lt_of_le_of_ne (hF s) (Ne.symm hz)
    rcases eq_or_lt_of_le hsn with rfl|hsn'
    · rw [discreteIntervalLux_same]
      exact ⟨bot_le,by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (hF s)]⟩
    · have hnC : ¬sparseCrossing m F K s n := fun H=>
        (not_le_of_gt hn) ((sparseNext_le_iff hnN).2 ⟨n,le_rfl,hsn',hnN,H⟩)
      have H : ¬(ENNReal.ofReal (K*F s)<discreteIntervalLux orliczPsi m s n ∨ K*F s<F n) :=
        fun h=>hnC ⟨hFs,h⟩
      exact ⟨le_of_not_gt (fun h=>H (Or.inl h)),le_of_not_gt (fun h=>H (Or.inr h))⟩

section Stopping
variable {Ω : Type*} {mspace : MeasurableSpace Ω}
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- The actual finite-horizon variation uses no information after the last
partition time. -/
theorem discreteIntervalLux_measurable_at (f : Filtration ℕ mspace) (m : ℕ→Ω→H)
    (hM : ∀ n,Measurable[f n] (m n)) {a b r : ℕ} (hb : b≤r) :
    Measurable[f r] (fun ω=>discreteIntervalLux orliczPsi (fun t=>m t ω) a b) := by
  letI : MeasurableSpace Ω := f r
  unfold discreteIntervalLux
  apply Measurable.iSup
  intro n
  apply Measurable.iSup
  intro π
  by_cases hπ : StrictMono π ∧ ∀ i,π i∈Icc a b
  · let g := fun j=>m (min j r)
    have hg (j : ℕ) : Measurable (g j) := (hM _).mono (f.mono (min_le_right _ _)) le_rfl
    have he (ω : Ω) : luxPartition orliczPsi (fun j=>m j ω) π=luxPartition orliczPsi (fun j=>g j ω) π := by
      have hmin (i : Fin (n+1)) : min (π i) r=π i := min_eq_left ((hπ.2 i).2.trans hb)
      simp [luxPartition,modular,increment,g,hmin]
    simp only [if_pos hπ]
    simp_rw [he,←psiAlpha_one_eq]
    exact measurable_luxPartition_PsiAlpha (α:=1) (by norm_num) g π hg
  · simp only [if_neg hπ]
    exact measurable_const

theorem sparseCrossing_measurable_at (f : Filtration ℕ mspace) (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ)
    (hM : ∀ n,Measurable[f n] (m n)) (hF : ∀ n,Measurable[f n] (F n))
    (K : ℝ) {s n r : ℕ} (hs : s≤r) (hn : n≤r) :
    MeasurableSet[f r] {ω | sparseCrossing (fun t=>m t ω) (fun t=>F t ω) K s n} := by
  letI : MeasurableSpace Ω := f r
  have hFs : Measurable (F s) := (hF s).mono (f.mono hs) le_rfl
  have hFn : Measurable (F n) := (hF n).mono (f.mono hn) le_rfl
  have hV := discreteIntervalLux_measurable_at f m hM (a:=s) hn
  have hK : Measurable (fun ω=>K*F s ω) := measurable_const.mul hFs
  exact (measurableSet_lt measurable_const hFs).inter
    ((measurableSet_lt hK.ennreal_ofReal hV).union (measurableSet_lt hK hFn))

lemma finiteNatStop_le_set {Ω : Type*} (a : Ω → ℕ) (r : ℕ) :
    {ω | (↑(a ω) : WithTop ℕ) ≤ ↑r} = {ω | a ω ≤ r} := by
  ext ω
  change ((↑(a ω) : WithTop ℕ) ≤ ↑r) ↔ a ω ≤ r
  exact WithTop.coe_le_coe

lemma finiteNatStop_eq_set {Ω : Type*} (a : Ω → ℕ) (r : ℕ) :
    {ω | (↑(a ω) : WithTop ℕ) = ↑r} = {ω | a ω = r} := by
  ext ω
  change ((↑(a ω) : WithTop ℕ) = ↑r) ↔ a ω = r
  exact WithTop.coe_inj

/-- Actual next-stop measurability from the previous genuine stopping
rule, not from a pre-assumed future sparsity event. -/
theorem sparseNext_isStoppingTime (f : Filtration ℕ mspace) (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ)
    (hM : ∀ n,Measurable[f n] (m n)) (hF : ∀ n,Measurable[f n] (F n))
    (K : ℝ) (N : ℕ) (σ : Ω→ℕ) (hσ : IsStoppingTime f (fun ω => (σ ω : WithTop ℕ))) :
    IsStoppingTime f (fun ω=>sparseNext (fun t=>m t ω) (fun t=>F t ω) K N (σ ω)) := by
  intro r
  change MeasurableSet[f r] {ω | (↑(sparseNext (fun t=>m t ω) (fun t=>F t ω) K N (σ ω)):WithTop ℕ) ≤ ↑r}
  rw [finiteNatStop_le_set (fun ω => sparseNext (fun t=>m t ω) (fun t=>F t ω) K N (σ ω)) r]
  letI : MeasurableSpace Ω := f r
  by_cases hr : r≤N
  · have he : {ω | sparseNext (fun t=>m t ω) (fun t=>F t ω) K N (σ ω)≤r}=
      ⋃ s : Fin (r+1),⋃ n : Fin (r+1),{ω | σ ω=s.val}∩
        {ω | s.val<n.val ∧ n.val≤N ∧ sparseCrossing (fun t=>m t ω) (fun t=>F t ω) K s.val n.val} := by
      ext ω
      simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff]
      rw [sparseNext_le_iff hr]
      constructor
      · rintro ⟨n,hn,hs,hnN,hc⟩
        exact ⟨⟨σ ω,by omega⟩,⟨n,by omega⟩,rfl,hs,hnN,hc⟩
      · rintro ⟨s,n,he,hs,hnN,hc⟩
        exact ⟨n,Nat.le_of_lt_succ n.isLt,he.symm ▸ hs,hnN,he.symm ▸ hc⟩
    rw [he]
    apply MeasurableSet.iUnion
    intro s
    apply MeasurableSet.iUnion
    intro n
    have hs : MeasurableSet {ω | σ ω=s.val} := by
      have HH := (f.mono (Nat.le_of_lt_succ s.isLt)) _ (hσ.measurableSet_eq_of_countable s.val)
      change MeasurableSet {ω | (↑(σ ω):WithTop ℕ) = ↑s.val} at HH
      rw [finiteNatStop_eq_set σ s.val] at HH
      exact HH
    have hC := sparseCrossing_measurable_at f m F hM hF K (Nat.le_of_lt_succ s.isLt) (Nat.le_of_lt_succ n.isLt)
    by_cases H : s.val<n.val ∧ n.val≤N
    · simpa only [H.1,H.2,true_and] using hs.inter hC
    · have hE : {ω | s.val<n.val ∧ n.val≤N ∧ sparseCrossing (fun t=>m t ω) (fun t=>F t ω) K s.val n.val}=∅ := by
        ext ω
        simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
        exact fun h=>H ⟨h.1,h.2.1⟩
      rw [hE,inter_empty]
      exact MeasurableSet.empty
  · have he : {ω | sparseNext (fun t=>m t ω) (fun t=>F t ω) K N (σ ω)≤r}=univ := by
      ext ω
      simp only [mem_setOf_eq,mem_univ,iff_true]
      exact (sparseNext_le_sentinel _ _ _ _ _).trans (by omega)
    rw [he]
    exact MeasurableSet.univ

theorem sparseStop_isStoppingTime (f : Filtration ℕ mspace) (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ)
    (hM : ∀ n,Measurable[f n] (m n)) (hF : ∀ n,Measurable[f n] (F n))
    (K : ℝ) (N j : ℕ) :
    IsStoppingTime f (fun ω=>sparseStop (fun t=>m t ω) (fun t=>F t ω) K N j) := by
  induction j with
  | zero => exact isStoppingTime_const _ _
  | succ j ih => exact sparseNext_isStoppingTime f m F hM hF K N _ ih

end Stopping
end
end R256.Actual

end

/-! ## R256.ActualSparseDomination -/

@[expose] public section

/-! Exact finite-horizon pathwise sparse domination for the recursively
constructed actual stopping nodes, including the zero-event rule and all
crossing overshoots. The probability sparsity remains a separate receiver. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H]

def sparseNodeMass (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N+1), if sparseStop m F K N j≤N then F (sparseStop m F K N j) else 0

/-- Actual finite-horizon pathwise sparse bound, with only the ordinary
pointwise norm and zero-persistence conditions on the input process. -/
theorem actual_sparseDomination_path (m : ℕ→H) (F : ℕ→ℝ) (hF : ∀ n,0≤F n)
    (hMF : ∀ n,‖m n‖≤F n) {K : ℝ} (hK : 1≤K) (N : ℕ)
    (hzero : ∀ s≤N,F s=0→∀ j∈Icc s N,F j=0) :
    discreteIntervalLux orliczPsi m 0 N≤ENNReal.ofReal ((2*K+1)*sparseNodeMass m F K N) := by
  let σ := sparseStop m F K N
  have hex : ∃ j,N<σ j := ⟨N+1,by rw [show σ (N+1)=N+1 from sparseStop_sentinel _ _ _ _]; omega⟩
  let j := Nat.find hex
  have hj : N<σ j := Nat.find_spec hex
  have hj_le : j≤N+1 := Nat.find_min' hex (by rw [show σ (N+1)=N+1 from sparseStop_sentinel _ _ _ _]; omega)
  have hjpos : 0<j := by
    by_contra! hh
    have he : j=0 := by omega
    rw [he,show σ 0=0 from rfl] at hj
    omega
  let k := j-1
  have hjk : k+1=j := by dsimp [k]; omega
  have hkN : k≤N := by omega
  have hactive (i : ℕ) (hi : i≤k) : σ i≤N := by
    by_contra! H
    exact (not_lt_of_ge (Nat.find_min' hex H)) (show i<j by omega)
  let s : Fin (k+1)→ℕ := fun i=>σ i.val
  have hs : StrictMono s := Fin.strictMono_iff_lt_succ.mpr (fun i=>
    sparseStop_succ_gt_of_active _ _ _ _ _ (hactive i.val (Nat.le_of_lt i.isLt)))
  have hsN (i : Fin (k+1)) : s i≤N := hactive i.val (Nat.le_of_lt_succ i.isLt)
  have hs0 : s 0=0 := rfl
  have hpre (i : Fin k) :
      discreteIntervalLux orliczPsi m (s i.castSucc) (s i.succ-1)≤ENNReal.ofReal (K*F (s i.castSucc)) ∧
        F (s i.succ-1)≤K*F (s i.castSucc) := by
    have hstrict := hs (Fin.castSucc_lt_succ (i:=i))
    have hsn : s i.castSucc≤ s i.succ-1 := by omega
    have htN : s i.succ-1≤N := (Nat.sub_le _ _).trans (hsN i.succ)
    have hnext : sparseNext m F K N (s i.castSucc)=s i.succ := rfl
    have ht : s i.succ-1<sparseNext m F K N (s i.castSucc) := by rw [hnext]; omega
    exact sparse_next_prebound m F hF hMF hK (hzero _ (hsN _)) hsn htN ht
  have hlast : discreteIntervalLux orliczPsi m (s (Fin.last k)) N≤ENNReal.ofReal (K*F (s (Fin.last k))) := by
    have hnext : sparseNext m F K N (s (Fin.last k))=σ j := by
      change σ (k+1)=σ j
      rw [hjk]
    exact (sparse_next_prebound m F hF hMF hK (hzero _ (hsN _)) (hsN _) le_rfl (by rw [hnext]; exact hj)).1
  have hmain := actual_sparse_path_bound m F hF hMF (zero_le_one.trans hK) s hs hs0
    (hsN _) (fun i=>(hpre i).1) (fun i=>(hpre i).2) hlast
  have hsum : (∑ i : Fin (k+1),F (s i))≤ sparseNodeMass m F K N := by
    change (∑ i : Fin (k+1),F (σ i.val))≤_
    rw [Fin.sum_univ_eq_sum_range (fun i=>F (σ i)) (k+1)]
    let G := fun i=>if σ i≤N then F (σ i) else 0
    have he : (∑ i ∈ Finset.range (k+1),F (σ i))=∑ i ∈ Finset.range (k+1),G i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [G,hactive i (by have H := Finset.mem_range.mp hi; omega)]
    rw [he]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi=>Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le (by omega : k+1≤N+1))) (fun i hi hn=>by
        unfold G; split_ifs; exact hF _; exact le_rfl)
  exact hmain.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum (by positivity)))

/-- The actual infinite discrete variation is the increasing supremum of
its true finite-horizon variations. No model path decomposition. -/
theorem actual_variationLux_eq_iSup_interval (Φ : ℝ→ℝ) (m : ℕ→H) :
    variationLux Φ m=⨆ N : ℕ,discreteIntervalLux Φ m 0 N := by
  apply le_antisymm
  · unfold variationLux
    refine iSup_le (fun n=>iSup_le (fun π=>?_))
    split_ifs with hπ
    · have hI (i : Fin (n+1)) : π i∈Icc (0:ℕ) (π (Fin.last n)) :=
        ⟨Nat.zero_le _,hπ.monotone (Fin.le_last i)⟩
      apply le_iSup_of_le (π (Fin.last n))
      unfold discreteIntervalLux
      exact le_iSup_of_le n (le_iSup_of_le π (by rw [if_pos ⟨hπ,hI⟩]))
    · exact bot_le
  · refine iSup_le (fun N=>?_)
    unfold discreteIntervalLux variationLux
    refine iSup_le (fun n=>iSup_le (fun π=>?_))
    split_ifs with hπ
    · exact le_iSup_of_le n (le_iSup_of_le π (by rw [if_pos hπ.1]))
    · exact bot_le

end
end R256.Actual

end

/-! ## R256.ActualSparseConditional -/

@[expose] public section

/-! Exact transfer from deterministic-start conditional crossing budgets
to the random stopping sigma-algebra and the disjoint sparse sets of the
actual recursion. No sparsity or model is assumed for the generated
random family. The local deterministic-start weak estimate remains the
input to this transfer. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω H : Type*} {mspace : MeasurableSpace Ω} [NormedAddCommGroup H]

def sparseActive (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (K : ℝ) (N j : ℕ) : Set Ω :=
  {ω | sparseStop (fun t=>m t ω) (fun t=>F t ω) K N j≤N}

def sparseGood (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (K : ℝ) (N j : ℕ) : Set Ω :=
  sparseActive m F K N j\sparseActive m F K N (j+1)

theorem sparseActive_succ_subset (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (K : ℝ) (N j : ℕ) :
    sparseActive m F K N (j+1)⊆sparseActive m F K N j := by
  intro ω h
  by_contra H
  have hle := sparseStop_le_sentinel (fun t=>m t ω) (fun t=>F t ω) K N j
  change ¬sparseStop (fun t=>m t ω) (fun t=>F t ω) K N j≤N at H
  have he : sparseStop (fun t=>m t ω) (fun t=>F t ω) K N j=N+1 := by omega
  change sparseNext (fun t=>m t ω) (fun t=>F t ω) K N
      (sparseStop (fun t=>m t ω) (fun t=>F t ω) K N j)≤N at h
  rw [he,sparseNext_sentinel_fixed] at h
  omega

theorem sparseActive_antitone (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (K : ℝ) (N : ℕ) :
    Antitone (sparseActive m F K N) := antitone_nat_of_succ_le (sparseActive_succ_subset m F K N)

theorem sparseGood_pairwiseDisjoint (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (K : ℝ) (N : ℕ) :
    Pairwise (Function.onFun Disjoint (sparseGood m F K N)) := by
  intro i j hij
  rw [Function.onFun,Set.disjoint_left]
  intro ω hi hj
  rcases lt_or_gt_of_ne hij with H|H
  · exact hi.2 (sparseActive_antitone m F K N (Nat.succ_le_of_lt H) hj.1)
  · exact hj.2 (sparseActive_antitone m F K N (Nat.succ_le_of_lt H) hi.1)

section Measurable
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem sparse_random_conditional_budget (μ : Measure Ω) (f : Filtration ℕ mspace)
    (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (hM : ∀ n,Measurable[f n] (m n))
    (hF : ∀ n,Measurable[f n] (F n)) (K : ℝ) (N j : ℕ) (q : ℝ≥0∞)
    (hlocal : ∀ s≤N,∀ D : Set Ω,MeasurableSet[f s] D →
      μ (D∩{ω | sparseNext (fun t=>m t ω) (fun t=>F t ω) K N s≤N})≤q*μ D)
    (D : Set Ω)
    (hD : MeasurableSet[(sparseStop_isStoppingTime f m F hM hF K N j).measurableSpace] D) :
    μ (D∩sparseActive m F K N (j+1))≤q*μ (D∩sparseActive m F K N j) := by
  let σ := fun ω=>sparseStop (fun t=>m t ω) (fun t=>F t ω) K N j
  let hσ := sparseStop_isStoppingTime f m F hM hF K N j
  let D' := fun s : Fin (N+1)=>D∩{ω | σ ω=s.val}
  let W := fun s : Fin (N+1)=>{ω | sparseNext (fun t=>m t ω) (fun t=>F t ω) K N s.val≤N}
  have hD' (s : Fin (N+1)) : MeasurableSet[f s.val] (D' s) := by
    have HH := (hσ.measurableSet_inter_eq_iff D s.val).1 (hD.inter (hσ.measurableSet_eq_of_countable' s.val))
    change MeasurableSet[f s.val] (D∩{ω | (↑(σ ω):WithTop ℕ) = ↑s.val}) at HH
    rw [finiteNatStop_eq_set σ s.val] at HH
    exact HH
  have hDs (s : Fin (N+1)) : MeasurableSet (D' s) := (f.le _) _ (hD' s)
  have hWs (s : Fin (N+1)) : MeasurableSet (W s) := by
    have HH := (f.le N) _ ((sparseNext_isStoppingTime f m F hM hF K N (fun _=>s.val) (isStoppingTime_const f s.val)) N)
    change MeasurableSet {ω | (↑(sparseNext (fun t=>m t ω) (fun t=>F t ω) K N s.val):WithTop ℕ) ≤ ↑N} at HH
    rw [finiteNatStop_le_set (fun ω => sparseNext (fun t=>m t ω) (fun t=>F t ω) K N s.val) N] at HH
    exact HH
  have hdisj : Pairwise (Function.onFun Disjoint D') := by
    intro s t hst
    rw [Function.onFun,Set.disjoint_left]
    intro ω hs ht
    exact hst (Fin.ext (hs.2.symm.trans ht.2))
  have hdisjW : Pairwise (Function.onFun Disjoint (fun s=>D' s∩W s)) := by
    intro s t hst
    exact (hdisj hst).mono inter_subset_left inter_subset_left
  have hEq : D∩sparseActive m F K N j=⋃ s : Fin (N+1),D' s := by
    ext ω
    simp only [mem_inter_iff,mem_iUnion,D',sparseActive,mem_setOf_eq]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨⟨σ ω,by exact Nat.lt_succ_of_le h2⟩,h1,rfl⟩
    · rintro ⟨s,h1,h2⟩
      refine ⟨h1,?_⟩
      change σ ω≤N
      rw [h2]
      exact Nat.le_of_lt_succ s.isLt
  have hEq' : D∩sparseActive m F K N (j+1)=⋃ s : Fin (N+1),D' s∩W s := by
    ext ω
    simp only [mem_inter_iff,mem_iUnion,D',W,sparseActive,mem_setOf_eq]
    constructor
    · rintro ⟨h1,h2⟩
      have h3 : σ ω≤N := sparseActive_succ_subset m F K N j h2
      exact ⟨⟨σ ω,by omega⟩,⟨h1,rfl⟩,h2⟩
    · rintro ⟨s,⟨h1,h2⟩,h3⟩
      refine ⟨h1,?_⟩
      change sparseNext (fun t=>m t ω) (fun t=>F t ω) K N (σ ω)≤N
      rwa [h2]
  rw [hEq,hEq',measure_iUnion hdisj hDs,
    measure_iUnion hdisjW (fun s=>(hDs s).inter (hWs s)),←ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (fun s=>hlocal s.val (Nat.le_of_lt_succ s.isLt) (D' s) (hD' s))

/-- Genuine conditional sparse good-set budget. At q=1/2, this says every
stopped-sigma measurable test of an active node retains at least half its
mass on the disjoint good set. -/
theorem sparse_good_conditional_budget (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Filtration ℕ mspace) (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ)
    (hM : ∀ n,Measurable[f n] (m n)) (hF : ∀ n,Measurable[f n] (F n))
    (K : ℝ) (N j : ℕ) (q : ℝ≥0∞) (hq : q≤1)
    (hlocal : ∀ s≤N,∀ D : Set Ω,MeasurableSet[f s] D →
      μ (D∩{ω | sparseNext (fun t=>m t ω) (fun t=>F t ω) K N s≤N})≤q*μ D)
    (D : Set Ω)
    (hD : MeasurableSet[(sparseStop_isStoppingTime f m F hM hF K N j).measurableSpace] D) :
    (1-q)*μ (D∩sparseActive m F K N j)≤μ (D∩sparseGood m F K N j) := by
  let A := sparseActive m F K N j
  let B := sparseActive m F K N (j+1)
  have hsub : B⊆A := sparseActive_succ_subset m F K N j
  have hAm : MeasurableSet A := by
    have HH := (f.le N) _ ((sparseStop_isStoppingTime f m F hM hF K N j) N)
    change MeasurableSet {ω | (↑(sparseStop (fun t=>m t ω) (fun t=>F t ω) K N j):WithTop ℕ) ≤ ↑N} at HH
    rw [finiteNatStop_le_set (fun ω => sparseStop (fun t=>m t ω) (fun t=>F t ω) K N j) N] at HH
    exact HH
  have hBm : MeasurableSet B := by
    have HH := (f.le N) _ ((sparseStop_isStoppingTime f m F hM hF K N (j+1)) N)
    change MeasurableSet {ω | (↑(sparseStop (fun t=>m t ω) (fun t=>F t ω) K N (j+1)):WithTop ℕ) ≤ ↑N} at HH
    rw [finiteNatStop_le_set (fun ω => sparseStop (fun t=>m t ω) (fun t=>F t ω) K N (j+1)) N] at HH
    exact HH
  have hDm : MeasurableSet D := (sparseStop_isStoppingTime f m F hM hF K N j).measurableSpace_le _ hD
  have hbudget := sparse_random_conditional_budget μ f m F hM hF K N j q hlocal D hD
  change μ (D∩B)≤q*μ (D∩A) at hbudget
  have he : D∩sparseGood m F K N j=(D∩A)\(D∩B) := by ext ω; simp [sparseGood,A,B]; tauto
  rw [he,measure_diff (inter_subset_inter_right D hsub) (hDm.inter hBm).nullMeasurableSet (measure_ne_top μ _)]
  change (1-q)*μ (D∩A)≤μ (D∩A)-μ (D∩B)
  rw [ENNReal.sub_mul (fun _ _=>measure_ne_top μ _),one_mul]
  exact tsub_le_tsub_left hbudget _
end Measurable
end
end R256.Actual

end

/-! ## R256.ActualLocalSparseWeak -/

@[expose] public section

/-! Actual deterministic-start sparse crossing budget from the genuine
unweighted weak variation theorem and Doob. An adapted dyadic restriction
avoids a variable Hilbert-valued conditional-expectation multiplier:
on each bin we restrict the actual terminal input by its indicator. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators ProbabilityTheory
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

variable {Ω : Type*} [MeasurableSpace Ω]

theorem actual_doob_condExp_weak (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Filtration ℕ ‹MeasurableSpace Ω›) (g : Ω→ℝ) (hg : Integrable g μ) (hn : ∀ x,0≤g x)
    (N : ℕ) {v : ℝ} (hv : 0<v) :
    μ {ω | ∃ n≤N,v<μ[g|f n] ω}≤ENNReal.ofReal ((∫ x,g x ∂μ)/v) := by
  let G := fun n ω=>max (μ[g|f n] ω) 0
  have hG n : G n=ᵐ[μ] μ[g|f n] := by
    filter_upwards [condExp_nonneg (μ:=μ) (m:=f n) (Eventually.of_forall hn)] with ω hω
    exact max_eq_left hω
  have hGi (n : ℕ) : Integrable (G n) μ := integrable_condExp.congr (hG n).symm
  have hSub : Submartingale G f μ := by
    refine ⟨fun n=>?_,fun {i j} hij=>?_,hGi⟩
    · letI : MeasurableSpace Ω := f n
      exact (stronglyMeasurable_condExp.measurable.max measurable_const).stronglyMeasurable
    · exact ((hG i).trans ((condExp_congr_ae (μ:=μ) (m:=f i) (hG j)).trans
        (condExp_condExp_of_le (f.mono hij) (f.le j))).symm).le
  let v' : ℝ≥0 := ⟨v,hv.le⟩
  let B := {ω | v≤(Finset.range (N+1)).sup' Finset.nonempty_range_add_one (fun n=>G n ω)}
  have hmax : (v':ℝ≥0∞)*μ B≤ENNReal.ofReal (∫ x in B,G N x ∂μ) :=
    maximal_ineq hSub (fun n ω=>le_max_right _ _) (ε:=v') N
  have hE : μ {ω | ∃ n≤N,v<μ[g|f n] ω}≤μ B := by
    apply measure_mono_ae
    filter_upwards [ae_all_iff.mpr hG] with ω hw he
    obtain ⟨n,hn,hv'⟩ := he
    change v≤(Finset.range (N+1)).sup' Finset.nonempty_range_add_one (fun n=>G n ω)
    have HH : v≤G n ω := by rw [hw n]; exact hv'.le
    exact HH.trans (Finset.le_sup' (fun k=>G k ω) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  have hInt : (∫ x in B,G N x ∂μ)≤∫ x,g x ∂μ := by
    calc
      _ ≤ ∫ x,G N x ∂μ := setIntegral_le_integral (hGi N) (Eventually.of_forall (fun _=>le_max_right _ _))
      _ = ∫ x,μ[g|f N] x ∂μ := integral_congr_ae (hG N)
      _ = _ := integral_condExp (f.le N)
  rw [ENNReal.ofReal_div_of_pos hv]
  apply hE.trans
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hv))) (Or.inl ENNReal.ofReal_ne_top)).2
  rw [mul_comm,show ENNReal.ofReal v=(v':ℝ≥0∞) by change ENNReal.ofReal (v':ℝ)=(v':ℝ≥0∞); exact ENNReal.ofReal_coe_nnreal]
  exact hmax.trans (ENNReal.ofReal_le_ofReal hInt)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem discreteIntervalLux_congr_on (Φ : ℝ→ℝ) (m m' : ℕ→H) {a b : ℕ}
    (h : ∀ t∈Icc a b,m t=m' t) : discreteIntervalLux Φ m a b=discreteIntervalLux Φ m' a b := by
  unfold discreteIntervalLux
  congr with n
  congr with π
  split_ifs with hπ
  · have he (i : Fin (n+1)) : m (π i)=m' (π i) := h _ (hπ.2 i)
    simp [luxPartition,modular,increment,he]
  · rfl

theorem discreteIntervalLux_le_all (Φ : ℝ→ℝ) (m : ℕ→H) (a b : ℕ) :
    discreteIntervalLux Φ m a b≤variationLux Φ m := by
  rw [actual_variationLux_eq_iSup_interval]
  exact le_iSup_of_le b (discreteIntervalLux_mono _ _ (fun t ht=>⟨Nat.zero_le _,ht.2⟩))

/-- Genuine local crossing bound on one positive bin for the actual
conditional expectations. The weak1 estimate is an ordinary premise
on the entire class of true conditional-expectation martingales; it is
not asserted to have been derived from stochastic calculus here. -/
theorem actual_sparse_local_bin {mspace : MeasurableSpace Ω} (μ : @Measure Ω mspace) [IsFiniteMeasure μ]
    (filt : Filtration ℕ mspace) (f : Ω→H) (hf : Integrable f μ)
    (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ)
    (hm : ∀ n,m n=ᵐ[μ] μ[f|filt n]) (hF : ∀ n,F n=ᵐ[μ] μ[fun ω=>‖f ω‖|filt n])
    {C K b : ℝ} (hC : 0≤C) (hK : 0<K) (hb : 0<b)
    (hweak : ∀ g : Ω→H,Integrable g μ→∀ v>0,
      μ {ω | ENNReal.ofReal v<variationLux orliczPsi (fun n=>μ[g|filt n] ω)}≤
        ENNReal.ofReal (C*(∫ x,‖g x‖ ∂μ)/v))
    (N s : ℕ) (D : Set Ω) (hD : MeasurableSet[filt s] D)
    (hband : ∀ ω∈D,b<F s ω ∧ F s ω≤2*b) :
    μ (D∩{ω | sparseNext (fun t=>m t ω) (fun t=>F t ω) K N s≤N})≤
      ENNReal.ofReal (2*(C+1)/K)*μ D := by
  classical
  let g := D.indicator f
  have hDg : MeasurableSet D := (filt.le s) _ hD
  have hg : Integrable g μ := hf.indicator hDg
  have hnorm : (fun ω=>‖g ω‖)=D.indicator (fun ω=>‖f ω‖) := funext (norm_indicator_eq_indicator_norm f)
  have hFsi : Integrable (F s) μ := integrable_condExp.congr (hF s).symm
  have hmass : (∫ x,‖g x‖ ∂μ)≤2*b*(μ D).toReal := by
    rw [hnorm,integral_indicator hDg,←setIntegral_condExp (filt.le s) hf.norm hD]
    have hEq : (∫ x in D, μ[fun ω=>‖f ω‖|filt s] x ∂μ)=∫ x in D,F s x ∂μ :=
      setIntegral_congr_ae hDg (by filter_upwards [(hF s).symm] with ω hω _ using hω)
    rw [hEq]
    calc
      _ ≤ ∫ x in D,(2*b:ℝ) ∂μ := setIntegral_mono_on hFsi.integrableOn integrableOn_const hDg (fun ω hω=>(hband ω hω).2)
      _ = _ := by simp [setIntegral_const,measureReal_def,mul_comm]
  have hMeq (n : ℕ) : ∀ᵐ ω ∂μ,s≤n→ω∈D→μ[g|filt n] ω=m n ω := by
    by_cases hn : s≤n
    · filter_upwards [condExp_indicator (μ:=μ) hf ((filt.mono hn) _ hD),hm n] with ω hω hmo _ hw
      change μ[g|filt n] ω=m n ω
      simpa [g,hw,←hmo] using hω
    · exact Eventually.of_forall (fun _ H=>False.elim (hn H))
  have hFeq (n : ℕ) : ∀ᵐ ω ∂μ,s≤n→ω∈D→μ[fun x=>‖g x‖|filt n] ω=F n ω := by
    by_cases hn : s≤n
    · have H : μ[fun x=>‖g x‖|filt n]=ᵐ[μ] μ[D.indicator (fun x=>‖f x‖)|filt n] := condExp_congr_ae (Eventually.of_forall (fun x=>congrFun hnorm x))
      filter_upwards [H,condExp_indicator (μ:=μ) hf.norm ((filt.mono hn) _ hD),hF n] with ω h1 h2 h3 _ hw
      exact h1.trans (by simpa [hw,←h3] using h2)
    · exact Eventually.of_forall (fun _ H=>False.elim (hn H))
  let E := D∩{ω | sparseNext (fun t=>m t ω) (fun t=>F t ω) K N s≤N}
  let V := {ω | ENNReal.ofReal (K*b)<variationLux orliczPsi (fun n=>μ[g|filt n] ω)}
  let G := {ω | ∃ n≤N,K*b<μ[fun x=>‖g x‖|filt n] ω}
  have hinc : μ E≤μ (V∪G) := by
    apply measure_mono_ae
    filter_upwards [ae_all_iff.mpr hMeq,ae_all_iff.mpr hFeq] with ω hmo hfo hω
    have hωD := hω.1
    obtain ⟨n,hn,hs,hnN,hcross⟩ := (sparseNext_le_iff (N:=N) (r:=N) le_rfl).1 hω.2
    have hthreshold : K*b<K*F s ω := mul_lt_mul_of_pos_left (hband ω hωD).1 hK
    rcases hcross.2 with hvar|hmax
    · left
      change ENNReal.ofReal (K*b)<variationLux orliczPsi (fun n=>μ[g|filt n] ω)
      have hvar' : discreteIntervalLux orliczPsi (fun t=>m t ω) s n=
          discreteIntervalLux orliczPsi (fun t=>μ[g|filt t] ω) s n :=
        discreteIntervalLux_congr_on _ _ _ (fun t ht=>(hmo t ht.1 hωD).symm)
      exact ((ENNReal.ofReal_lt_ofReal_iff ((mul_pos hK hb).trans hthreshold)).2 hthreshold).trans
        ((hvar.trans_le (hvar' ▸ discreteIntervalLux_le_all _ _ s n)))
    · right
      exact ⟨n,hn, (hthreshold.trans hmax).trans_eq (hfo n hs.le hωD).symm⟩
  have hV : μ V≤ENNReal.ofReal (C*(∫ x,‖g x‖ ∂μ)/(K*b)) := hweak g hg (K*b) (by positivity)
  have hG : μ G≤ENNReal.ofReal ((∫ x,‖g x‖ ∂μ)/(K*b)) := actual_doob_condExp_weak μ filt _ hg.norm (fun _=>norm_nonneg _) N (by positivity)
  have hV' : μ V≤ENNReal.ofReal (2*C/K)*μ D := hV.trans (by
    rw [←ENNReal.ofReal_toReal (measure_ne_top μ D),←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ C*(2*b*(μ D).toReal)/(K*b) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hC) (by positivity)
      _ = _ := by field_simp <;> ring)
  have hG' : μ G≤ENNReal.ofReal (2/K)*μ D := hG.trans (by
    rw [←ENNReal.ofReal_toReal (measure_ne_top μ D),←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (2*b*(μ D).toReal)/(K*b) := div_le_div_of_nonneg_right hmass (by positivity)
      _ = _ := by field_simp <;> ring)
  calc
    _ ≤ μ (V∪G) := hinc
    _ ≤ μ V+μ G := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2*C/K)*μ D+ENNReal.ofReal (2/K)*μ D := add_le_add hV' hG'
    _ = _ := by rw [←add_mul,←ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring

/-- The full adapted local crossing budget, by disjoint actual dyadic
bins of the initial conditional expected norm. This works for arbitrary
adapted measurable versions of the genuine conditional expectations. -/
theorem actual_sparse_local_weak {mspace : MeasurableSpace Ω} (μ : @Measure Ω mspace) [IsFiniteMeasure μ]
    (filt : Filtration ℕ mspace) (f : Ω→H) (hf : Integrable f μ)
    (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ)
    (hm : ∀ n,m n=ᵐ[μ] μ[f|filt n]) (hF : ∀ n,F n=ᵐ[μ] μ[fun ω=>‖f ω‖|filt n])
    {C K : ℝ} (hC : 0≤C) (hK : 0<K)
    (hweak : ∀ g : Ω→H,Integrable g μ→∀ v>0,
      μ {ω | ENNReal.ofReal v<variationLux orliczPsi (fun n=>μ[g|filt n] ω)}≤
        ENNReal.ofReal (C*(∫ x,‖g x‖ ∂μ)/v))
    (N s : ℕ) (D : Set Ω) (hD : MeasurableSet[filt s] D)
    (hFm : Measurable[filt s] (F s)) :
    μ (D∩{ω | sparseNext (fun t=>m t ω) (fun t=>F t ω) K N s≤N})≤
      ENNReal.ofReal (2*(C+1)/K)*μ D := by
  let A := {ω | sparseNext (fun t=>m t ω) (fun t=>F t ω) K N s≤N}
  let D' := fun k : ℤ=>D∩(F s) ⁻¹' Ioc ((2:ℝ)^k) ((2:ℝ)^(k+1))
  have hD' (k : ℤ) : MeasurableSet[filt s] (D' k) := hD.inter (hFm measurableSet_Ioc)
  have hdisj : Pairwise (Function.onFun Disjoint D') := by
    intro i j hij
    rw [Function.onFun,Set.disjoint_left]
    intro ω hi hj
    have hi' := hi.2
    have hj' := hj.2
    rcases lt_or_gt_of_ne hij with h|h
    · have hh : i+1 ≤ j := by omega
      have hp : (2:ℝ)^(i+1)≤(2:ℝ)^j := (zpow_right_strictMono₀ (by norm_num : 1<(2:ℝ))).monotone hh
      exact (not_lt_of_ge (hi'.2.trans hp)) hj'.1
    · have hh : j+1 ≤ i := by omega
      have hp : (2:ℝ)^(j+1)≤(2:ℝ)^i := (zpow_right_strictMono₀ (by norm_num : 1<(2:ℝ))).monotone hh
      exact (not_lt_of_ge (hj'.2.trans hp)) hi'.1
  have hEq : D∩A=⋃ k : ℤ,D' k∩A := by
    ext ω
    constructor
    · rintro ⟨h1,h2⟩
      obtain ⟨n,hn,hs,hnN,hcross⟩ := (sparseNext_le_iff (N:=N) (r:=N) le_rfl).1 h2
      obtain ⟨k,hk⟩ := exists_mem_Ioc_zpow hcross.1 (by norm_num : 1<(2:ℝ))
      exact mem_iUnion.2 ⟨k,⟨h1,hk⟩,h2⟩
    · intro h
      obtain ⟨k,hk⟩ := mem_iUnion.1 h
      exact ⟨hk.1.1,hk.2⟩
  have hbound (k : ℤ) : μ (D' k∩A)≤ENNReal.ofReal (2*(C+1)/K)*μ (D' k) := by
    apply actual_sparse_local_bin μ filt f hf m F hm hF hC hK (zpow_pos (by norm_num : 0<(2:ℝ)) k) hweak N s _ (hD' k)
    intro ω hω
    have h := hω.2
    change (2:ℝ)^k<F s ω ∧ F s ω≤(2:ℝ)^(k+1) at h
    rw [zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_one,mul_comm] at h
    exact h
  rw [hEq]
  calc
    _ ≤ ∑' k,μ (D' k∩A) := measure_iUnion_le _
    _ ≤ ∑' k,ENNReal.ofReal (2*(C+1)/K)*μ (D' k) := ENNReal.tsum_le_tsum hbound
    _ = ENNReal.ofReal (2*(C+1)/K)*μ (⋃ k,D' k) := by
      rw [ENNReal.tsum_mul_left,measure_iUnion hdisj (fun k=>(filt.le s) _ (hD' k))]
    _ ≤ _ := mul_le_mul_right (measure_mono (iUnion_subset (fun k=>inter_subset_left))) _

end
end R256.Actual

end

/-! ## R256.ActualConditionalNorm -/

@[expose] public section

/-! Genuine conditional-expectation norm comparison for separable real
Hilbert-valued Bochner integrable inputs, and the actual zero-persistence
rule. The scalar inequalities are taken simultaneously on countably many
directions, then extended by closedness, not by a sample-dependent
exceptional set. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal InnerProductSpace
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} {m m0 : MeasurableSpace Ω}
variable {H H' : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [NormedSpace ℝ H'] [CompleteSpace H']

theorem actual_condExp_clm (μ : @Measure Ω m0) [IsFiniteMeasure μ] (hm : m ≤ m0)
    (f : Ω→H) (hf : Integrable f μ) (L : H→L[ℝ] H') :
    (fun ω=>L (μ[f|m] ω))=ᵐ[μ] μ[fun ω=>L (f ω)|m] := by
  apply ae_eq_condExp_of_forall_setIntegral_eq hm (L.integrable_comp hf)
  · intro s hs hfin
    exact (L.integrable_comp integrable_condExp).integrableOn
  · intro s hs hfin
    rw [L.integral_comp_comm integrable_condExp.integrableOn,
      L.integral_comp_comm hf.integrableOn,setIntegral_condExp hm hf hs]
  · exact (L.continuous.comp_stronglyMeasurable stronglyMeasurable_condExp).aestronglyMeasurable

theorem actual_hilbert_condExp_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    (μ : @Measure Ω m0) [IsFiniteMeasure μ] (hm : m ≤ m0)
    (f : Ω→E) (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ,‖μ[f|m] ω‖≤μ[fun ω=>‖f ω‖|m] ω := by
  let u := denseSeq E
  have hdir (k : ℕ) : ∀ᵐ ω ∂μ,⟪u k,μ[f|m] ω⟫_ℝ≤‖u k‖*μ[fun ω=>‖f ω‖|m] ω := by
    let L : E →L[ℝ] ℝ := innerSL ℝ (u k)
    have h1 := actual_condExp_clm μ hm f hf L
    have h2 := condExp_mono (m:=m) (L.integrable_comp hf)
      (hf.norm.const_mul ‖u k‖) (Eventually.of_forall (fun ω=>real_inner_le_norm (u k) (f ω)))
    have h3 := condExp_smul (μ:=μ) ‖u k‖ (fun ω=>‖f ω‖) m
    filter_upwards [h1,h2,h3] with ω H1 H2 H3
    exact H1.trans_le (H2.trans_eq H3)
  filter_upwards [ae_all_iff.mpr hdir,condExp_nonneg (μ:=μ) (m:=m) (Eventually.of_forall (fun ω=>norm_nonneg (f ω)))] with ω hω hpos
  have hh : ∀ v:E,⟪v,μ[f|m] ω⟫_ℝ≤‖v‖*μ[fun ω=>‖f ω‖|m] ω := by
    intro v
    refine (denseRange_denseSeq E).induction_on (p:=fun v=>⟪v,μ[f|m] ω⟫_ℝ≤‖v‖*μ[fun ω=>‖f ω‖|m] ω) v ?_ ?_
    · exact isClosed_le (continuous_inner.comp (continuous_id.prodMk continuous_const))
        (continuous_norm.mul continuous_const)
    · exact hω
  have H0 := hh (μ[f|m] ω)
  rw [real_inner_self_eq_norm_sq] at H0
  by_cases h : ‖μ[f|m] ω‖=0
  · rwa [h]
  · exact le_of_not_gt (fun H1=>by nlinarith [mul_lt_mul_of_pos_left H1 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))])

/-- On the true zero event of the conditional norm, every subsequent
conditional norm vanishes almost everywhere. -/
theorem actual_condExp_norm_zero_future (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    (filt : Filtration ℕ m0) (f : Ω→H) (hf : Integrable f μ) (s n : ℕ) (hsn : s≤n) :
    ∀ᵐ ω ∂μ,μ[fun ω=>‖f ω‖|filt s] ω=0→μ[fun ω=>‖f ω‖|filt n] ω=0 := by
  let F := fun k=>μ[fun ω=>‖f ω‖|filt k]
  let D := {ω|F s ω=0}
  have hD : MeasurableSet[filt s] D := stronglyMeasurable_condExp.measurable (measurableSet_singleton (0:ℝ))
  have hDm : MeasurableSet D := (filt.le s) _ hD
  have hInt : (∫ x in D,‖f x‖ ∂μ)=0 := by
    rw [←setIntegral_condExp (filt.le s) hf.norm hD]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    exact hx
  have hzero : (fun ω=>‖f ω‖)=ᵐ[μ.restrict D] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (fun ω=>norm_nonneg (f ω))) hf.norm.integrableOn).mp hInt
  have hE := condExp_ae_eq_restrict_zero ((filt.mono hsn) _ hD) hzero
  exact (ae_restrict_iff' hDm).1 hE

/-- W2/W5 on the actual conditional-expectation process: all the
norm/zero-persistence hypotheses of the deterministic proof are derived,
not supplied. -/
theorem actual_sparseDomination_condExp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    (μ : @Measure Ω m0) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→E) (hf : Integrable f μ) {K : ℝ} (hK : 1≤K) (N : ℕ) :
    ∀ᵐ ω ∂μ,discreteIntervalLux orliczPsi (fun n=>μ[f|filt n] ω) 0 N≤
      ENNReal.ofReal ((2*K+1)*sparseNodeMass (fun n=>μ[f|filt n] ω)
      (fun n=>μ[fun x=>‖f x‖|filt n] ω) K N) := by
  have hnn (n : ℕ) : ∀ᵐ ω ∂μ,0≤μ[fun x=>‖f x‖|filt n] ω :=
    condExp_nonneg (Eventually.of_forall (fun x=>norm_nonneg (f x)))
  have hnorm (n : ℕ) := actual_hilbert_condExp_norm_le μ (filt.le n) f hf
  have hz (s n : ℕ) : ∀ᵐ ω ∂μ,s≤n→μ[fun x=>‖f x‖|filt s] ω=0→
      μ[fun x=>‖f x‖|filt n] ω=0 := by
    by_cases H : s≤n
    · exact (actual_condExp_norm_zero_future μ filt f hf s n H).mono (fun _ h _=>h)
    · exact Eventually.of_forall (fun _ h=>False.elim (H h))
  filter_upwards [ae_all_iff.mpr hnn,ae_all_iff.mpr hnorm,ae_all_iff.mpr (fun s=>ae_all_iff.mpr (hz s))] with ω hn hm hzero
  exact actual_sparseDomination_path _ _ hn hm hK N (fun s _ h j hj=>hzero s j hj.1 h)

/-- W3/W4 for the actual generated single-path family. The only
variation input is the true whole-class unweighted weak inequality.
All stopped-sigma measures, stopping times and local bands are actual. -/
theorem actual_sparseGood_condExp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (μ : @Measure Ω m0) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→E) (hf : Integrable f μ) {C K : ℝ} (hC : 0≤C) (hK : 0<K)
    (hKC : 4*(C+1)≤K) (N j : ℕ)
    (hweak : ∀ g : Ω→E,Integrable g μ→∀ v>0,
      μ {ω | ENNReal.ofReal v<variationLux orliczPsi (fun n=>μ[g|filt n] ω)}≤
        ENNReal.ofReal (C*(∫ x,‖g x‖ ∂μ)/v))
    (D : Set Ω)
    (hD : MeasurableSet[(sparseStop_isStoppingTime filt (fun n=>μ[f|filt n])
      (fun n=>μ[fun x=>‖f x‖|filt n])
      (fun _=>stronglyMeasurable_condExp.measurable) (fun _=>stronglyMeasurable_condExp.measurable)
      K N j).measurableSpace] D) :
    (1/2:ℝ≥0∞)*μ (D∩sparseActive (fun n=>μ[f|filt n]) (fun n=>μ[fun x=>‖f x‖|filt n]) K N j)≤
      μ (D∩sparseGood (fun n=>μ[f|filt n]) (fun n=>μ[fun x=>‖f x‖|filt n]) K N j) := by
  rw [show (1/2:ℝ≥0∞)=1-(1/2) by norm_num]
  apply sparse_good_conditional_budget μ filt _ _
    (fun _=>stronglyMeasurable_condExp.measurable) (fun _=>stronglyMeasurable_condExp.measurable)
    K N j (1/2) (by norm_num) _ D hD
  intro s hs A hA
  apply (actual_sparse_local_weak μ filt f hf _ _ (fun _=>EventuallyEq.rfl) (fun _=>EventuallyEq.rfl)
    hC hK hweak N s A hA stronglyMeasurable_condExp.measurable).trans
  apply mul_le_mul_left
  rw [show (1/2:ℝ≥0∞)=ENNReal.ofReal (1/2) by rw [ENNReal.ofReal_div_of_pos (by norm_num : 0<(2:ℝ))]; norm_num]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hK).2 (by linarith))

end
end R256.Actual

end

/-! ## R256.ActualWeightedBayes -/

@[expose] public section

/-! Actual conditional expectations under finite densities, with exact
multiplicative Bayes identity. No division by a possibly zero density is
used in the proof. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped NNReal ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} {m m0 : MeasurableSpace Ω}

theorem actual_condExp_density_prod (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    (hm : m ≤ m0) (w : Ω→ℝ≥0) (hw : Measurable[m0] w)
    (hwi : Integrable (fun x=>(w x:ℝ)) μ)
    [IsFiniteMeasure (μ.withDensity (fun x=>(w x:ℝ≥0∞)))]
    (f : Ω→ℝ) (hf : Integrable f (μ.withDensity (fun x=>(w x:ℝ≥0∞)))) :
    μ[fun x=>(w x:ℝ)*f x|m]=ᵐ[μ]
      fun x=>μ[fun x=>(w x:ℝ)|m] x*(μ.withDensity (fun x=>(w x:ℝ≥0∞)))[f|m] x := by
  let ν := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  let F := ν[f|m]
  have hFi : Integrable F ν := integrable_condExp
  have hg : Integrable (fun x=>(w x:ℝ)*f x) μ := (integrable_withDensity_iff_integrable_smul hw).1 hf
  have hG : Integrable (fun x=>F x*(w x:ℝ)) μ := by
    have H := (integrable_withDensity_iff_integrable_smul hw).1 hFi
    simpa [NNReal.smul_def,smul_eq_mul,mul_comm] using H
  have hEq : μ[fun x=>F x*(w x:ℝ)|m]=ᵐ[μ] μ[fun x=>(w x:ℝ)*f x|m] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hm hg
    · intro s hs hfin
      exact integrable_condExp.integrableOn
    · intro s hs hfin
      rw [setIntegral_condExp hm hG hs]
      have H := setIntegral_condExp (μ:=ν) hm hf hs
      rw [setIntegral_withDensity_eq_setIntegral_smul hw _ (hm _ hs),
        setIntegral_withDensity_eq_setIntegral_smul hw _ (hm _ hs)] at H
      simpa [NNReal.smul_def,smul_eq_mul,mul_comm,F] using H
    · exact stronglyMeasurable_condExp.aestronglyMeasurable
  have hP := condExp_mul_of_stronglyMeasurable_left (μ:=μ) (m:=m)
    (show StronglyMeasurable[m] F from stronglyMeasurable_condExp) hG hwi
  apply hEq.symm.trans
  filter_upwards [hP] with ω hω
  exact hω.trans (mul_comm _ _)

end
end R256.Actual

end

/-! ## R256.ActualMaskedJensen -/

@[expose] public section

/-! Real negative-power masked conditional Jensen on the actual
indicator of a good set. Tangents are checked on a countable dense
positive domain and then extended by continuity. No placeholder
conditional Jensen theorem or independent mask distribution is used. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

theorem actual_convexOn_negative_rpow {q : ℝ} (hq : q≤0) :
    ConvexOn ℝ (Ioi 0) (fun t:ℝ=>t^q) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ioi 0)
  · intro t ht
    exact (Real.hasDerivAt_rpow_const (p:=q) (Or.inl (ne_of_gt ht))).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    exact (Real.hasDerivAt_rpow_const (p:=q) (Or.inl (ne_of_gt ht))).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(Real.hasDerivAt_rpow_const (p:=q) (Or.inl (ne_of_gt hx))).deriv,
      (Real.hasDerivAt_rpow_const (p:=q) (Or.inl (ne_of_gt hy))).deriv]
    exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith : q-1≤0)) hq

theorem actual_negative_rpow_tangent {q t x : ℝ} (hq : q≤0) (ht : 0<t) (hx : 0<x) :
    t^q+q*t^(q-1)*(x-t)≤x^q := by
  have hc := actual_convexOn_negative_rpow hq
  by_cases he : t=x
  · simp [he]
  rcases lt_or_gt_of_ne he with H|H
  · have hh := hc.le_slope_of_hasDerivAt ht hx H
      (Real.hasDerivAt_rpow_const (p:=q) (Or.inl ht.ne'))
    rw [slope_def_field] at hh
    have h := (le_div_iff₀ (sub_pos.mpr H)).1 hh
    linarith
  · have hh := hc.slope_le_of_hasDerivAt hx ht H
      (Real.hasDerivAt_rpow_const (p:=q) (Or.inl ht.ne'))
    rw [slope_def_field] at hh
    have h := (div_le_iff₀ (sub_pos.mpr H)).1 hh
    linarith

variable {Ω : Type*} {m m0 : MeasurableSpace Ω}

/-- Masked expectation of a positive variable and its genuine negative
power. This formula is the normalized Jensen step before the sparse
good-mass lower bound is inserted. -/
theorem actual_condExp_masked_negpow (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    (hm : m ≤ m0) (E : Set Ω) (hE : MeasurableSet[m0] E)
    (w : Ω→ℝ) (hw : ∀ x,0<w x) (hwi : Integrable w μ)
    {q : ℝ} (hq : q≤0) (hqi : Integrable (fun x=>w x^q) μ) :
    ∀ᵐ x ∂μ, 0<μ[E.indicator (fun _=>1:Ω→ℝ)|m] x→
      0<μ[E.indicator w|m] x→
      μ[E.indicator (fun _=>1:Ω→ℝ)|m] x*
        (μ[E.indicator w|m] x/μ[E.indicator (fun _=>1:Ω→ℝ)|m] x)^q≤
        μ[E.indicator (fun x=>w x^q)|m] x := by
  let B := μ[E.indicator (fun _=>1:Ω→ℝ)|m]
  let X := μ[E.indicator w|m]
  let Y := μ[E.indicator (fun x=>w x^q)|m]
  let J := E.indicator (fun _=>1:Ω→ℝ)
  let I := E.indicator w
  let A := E.indicator (fun x=>w x^q)
  let u := denseSeq (Ioi (0:ℝ))
  have hJi : Integrable J μ := (integrable_const (1:ℝ)).indicator hE
  have hIi : Integrable I μ := hwi.indicator hE
  have hAi : Integrable A μ := hqi.indicator hE
  have hdir (k : ℕ) : ∀ᵐ x ∂μ,
      ((u k:ℝ)^q-q*(u k:ℝ)^((q:ℝ)-1)*(u k:ℝ))*B x
        +(q*(u k:ℝ)^(q-1))*X x≤Y x := by
    let t := (u k:ℝ)
    let c := t^q-q*t^(q-1)*t
    let d := q*t^(q-1)
    let g := fun x=>c*J x+d*I x
    have hgi : Integrable g μ := (hJi.const_mul c).add (hIi.const_mul d)
    have hpoint (x : Ω) : g x≤A x := by
      by_cases hx : x∈E
      · have hh := actual_negative_rpow_tangent hq (u k).property (hw x)
        simp [g,J,I,A,hx,c,d]
        linarith
      · simp [g,J,I,A,hx]
    have h1 := condExp_mono (m:=m) hgi hAi (Eventually.of_forall hpoint)
    have h2 := condExp_add (hJi.const_mul c) (hIi.const_mul d) m
    have h3 := condExp_smul (μ:=μ) (m:=m) c J
    have h4 := condExp_smul (μ:=μ) (m:=m) d I
    filter_upwards [h1,h2,h3,h4] with x h1x h2x h3x h4x
    change μ[g|m] x≤Y x at h1x
    change μ[g|m] x=μ[fun x=>c*J x|m] x+μ[fun x=>d*I x|m] x at h2x
    change μ[fun x=>c*J x|m] x=c*B x at h3x
    change μ[fun x=>d*I x|m] x=d*X x at h4x
    rwa [h2x,h3x,h4x] at h1x
  filter_upwards [ae_all_iff.mpr hdir] with x hx hb hX
  have hh : ∀ t:Ioi (0:ℝ),( (t:ℝ)^q-q*(t:ℝ)^(q-1)*(t:ℝ))*B x+
       (q*(t:ℝ)^(q-1))*X x≤Y x := by
    intro t
    refine (denseRange_denseSeq (Ioi (0:ℝ))).induction_on
      (p:=fun t:Ioi (0:ℝ)=>((t:ℝ)^q-q*(t:ℝ)^(q-1)*(t:ℝ))*B x+(q*(t:ℝ)^(q-1))*X x≤Y x) t ?_ hx
    apply isClosed_le _ continuous_const
    have hpow (a : ℝ) : Continuous (fun t:Ioi (0:ℝ)=>(t:ℝ)^a) := by
      apply continuous_iff_continuousAt.2
      intro t
      exact (Real.hasDerivAt_rpow_const (p:=a) (Or.inl (ne_of_gt t.property))).continuousAt.comp
        continuous_subtype_val.continuousAt
    exact (((hpow q).sub ((continuous_const.mul (hpow (q-1))).mul continuous_subtype_val)).mul continuous_const).add
      ((continuous_const.mul (hpow (q-1))).mul continuous_const)
  let t : Ioi (0:ℝ) := ⟨X x/B x,div_pos hX hb⟩
  have ht := hh t
  have he : (t:ℝ)*B x=X x := by
    change X x/B x*B x=X x
    exact div_mul_cancel₀ _ hb.ne'
  change B x*(X x/B x)^q≤Y x
  change ((X x/B x)^q-q*(X x/B x)^(q-1)*(X x/B x))*B x+(q*(X x/B x)^(q-1))*X x≤Y x at ht
  have H : X x/B x*B x=X x := he
  have hcancel : ((X x/B x)^q-q*(X x/B x)^(q-1)*(X x/B x))*B x+
      (q*(X x/B x)^(q-1))*X x=B x*(X x/B x)^q := by
    calc
      _ = B x*(X x/B x)^q+(q*(X x/B x)^(q-1))*(X x-X x/B x*B x) := by ring
      _ = _ := by rw [H,sub_self,mul_zero,add_zero]
  rwa [hcancel] at ht

/-- Positivity of the indicator conditional mass forces positivity of the
masked first moment of a strictly positive variable. -/
theorem actual_condExp_masked_pos (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    (hm : m ≤ m0) (E : Set Ω) (hE : MeasurableSet[m0] E)
    (w : Ω→ℝ) (hw : ∀ x,0<w x) (hwi : Integrable w μ) :
    ∀ᵐ x ∂μ,0<μ[E.indicator (fun _=>1:Ω→ℝ)|m] x→0<μ[E.indicator w|m] x := by
  let X := μ[E.indicator w|m]
  let D := {x|X x=0}
  have hD : MeasurableSet[m] D := stronglyMeasurable_condExp.measurable (measurableSet_singleton (0:ℝ))
  have hDm := hm _ hD
  have hwi' := hwi.indicator hE
  have hnon : ∀ x,0≤E.indicator w x := by
    intro x
    by_cases h : x∈E <;> simp [h,(hw x).le]
  have hInt : (∫ x in D,E.indicator w x ∂μ)=0 := by
    rw [←setIntegral_condExp hm hwi' hD]
    exact setIntegral_eq_zero_of_forall_eq_zero (fun x hx=>hx)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall hnon) hwi'.integrableOn).1 hInt
  have hEzero : E.indicator (fun _=>1:Ω→ℝ)=ᵐ[μ.restrict D] 0 := by
    filter_upwards [hzero] with x hx
    by_cases he : x∈E
    · exact False.elim ((hw x).ne' (by simpa [he] using hx))
    · simp [he]
  have hB := (ae_restrict_iff' hDm).1 (condExp_ae_eq_restrict_zero hD hEzero)
  filter_upwards [hB,condExp_nonneg (μ:=μ) (m:=m) (Eventually.of_forall hnon)] with x hx hn hb
  exact lt_of_le_of_ne hn (fun H=>hb.ne' (hx H.symm))

/-- The exact masked sparse negative-power Jensen budget for p≥2
(q=2−p), on any true half-good-mass event. -/
theorem actual_sparse_negpow_half (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    (hm : m ≤ m0) (E : Set Ω) (hE : MeasurableSet[m0] E)
    (w : Ω→ℝ) (hw : ∀ x,0<w x) (hwi : Integrable w μ)
    {q : ℝ} (hq : q≤0) (hqi : Integrable (fun x=>w x^q) μ) :
    ∀ᵐ x ∂μ, (1/2:ℝ)≤μ[E.indicator (fun _=>1:Ω→ℝ)|m] x→
      ((1/2:ℝ)^(1-q))*μ[w|m] x^q≤μ[E.indicator (fun x=>w x^q)|m] x := by
  let B := μ[E.indicator (fun _=>1:Ω→ℝ)|m]
  let X := μ[E.indicator w|m]
  let W := μ[w|m]
  let Y := μ[E.indicator (fun x=>w x^q)|m]
  have hmono : X≤ᵐ[μ] W := condExp_mono (hwi.indicator hE) hwi
    (Eventually.of_forall (fun x=>by by_cases h : x∈E <;> simp [h,(hw x).le]))
  filter_upwards [actual_condExp_masked_negpow μ hm E hE w hw hwi hq hqi,
    actual_condExp_masked_pos μ hm E hE w hw hwi,hmono] with x hj hp hX hb
  have hb' : 0<B x := (by norm_num : (0:ℝ)<1/2).trans_le hb
  have hx : 0<X x := hp hb'
  have hW : 0<W x := hx.trans_le hX
  have hj' := hj hb' hx
  change ((1/2:ℝ)^(1-q))*(W x)^q≤Y x
  calc
    _ ≤ (B x)^(1-q)*(X x)^q := mul_le_mul
      (Real.rpow_le_rpow (by norm_num : 0≤(1/2:ℝ)) hb (by linarith))
      (Real.rpow_le_rpow_of_nonpos hx hX hq) (Real.rpow_nonneg hW.le _) (Real.rpow_nonneg hb'.le _)
    _ = B x*(X x/B x)^q := by
      rw [Real.rpow_sub hb' 1 q,Real.rpow_one,Real.div_rpow hx.le hb'.le]; ring
    _ ≤ _ := hj'

/-- A genuine mass test for every adapted measurable test set is
equivalent to the corresponding conditional probability lower bound.
The active event is adapted, the good event need only be measurable. -/
theorem actual_condExp_half_of_budget (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    (hm : m ≤ m0) (A E : Set Ω) (hA : MeasurableSet[m] A)
    (hE : MeasurableSet[m0] E)
    (hbudget : ∀ D : Set Ω, MeasurableSet[m] D→(1/2:ℝ≥0∞)*μ (D∩A)≤μ (D∩E)) :
    ∀ᵐ x ∂μ,x∈A→(1/2:ℝ)≤μ[E.indicator (fun _=>1:Ω→ℝ)|m] x := by
  let b := μ[E.indicator (fun _=>1:Ω→ℝ)|m]
  let a := A.indicator (fun _=> (1/2:ℝ))
  have haI : Integrable a μ := (integrable_const _).indicator (hm _ hA)
  have hbI : Integrable b μ := integrable_condExp
  have haM : StronglyMeasurable[m] a := stronglyMeasurable_const.indicator hA
  have hbM : StronglyMeasurable[m] b := stronglyMeasurable_condExp
  have hAE : a≤ᵐ[μ.trim hm] b := by
    apply ae_le_of_forall_setIntegral_le (haI.trim hm haM) (hbI.trim hm hbM)
    intro D hD hfin
    rw [←setIntegral_trim hm haM hD,←setIntegral_trim hm hbM hD]
    change (∫ x in D,A.indicator (fun _=>(1/2:ℝ)) x ∂μ)≤
      ∫ x in D,μ[E.indicator (fun _=>1:Ω→ℝ)|m] x ∂μ
    rw [setIntegral_indicator (hm _ hA),setIntegral_condExp hm ((integrable_const _).indicator hE) hD,
        setIntegral_indicator hE,setIntegral_const,setIntegral_const]
    have H := ENNReal.toReal_mono (measure_ne_top μ _) (hbudget D hD)
    rw [ENNReal.toReal_mul] at H
    norm_num at H
    simpa [measureReal_def,smul_eq_mul,mul_comm] using H
  filter_upwards [ae_le_of_ae_le_trim hAE] with x hx h
  simpa [a,h,b] using hx

end
end R256.Actual

end

/-! ## R256.ActualSparseBilinear -/

@[expose] public section

/-! W6's actual weighted conditional bilinear estimate for a single
adapted sparse node (p≥2), with bounded nonnegative pairing inputs.
The finite density and ordinary integrability assumptions are displayed.
The last Doob/duality and weight exhaustion are separate. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} {m m0 : MeasurableSpace Ω}

theorem actual_weighted_condExp_bdd (μ : @Measure Ω m0) (hm : m ≤ m0)
    (w : Ω→ℝ≥0) (hw : Measurable[m0] w) (hwp : ∀ x,0<w x)
    [IsFiniteMeasure (μ.withDensity (fun x=>(w x:ℝ≥0∞)))]
    (F : Ω→ℝ) {T:ℝ} (hF : Integrable F (μ.withDensity (fun x=>(w x:ℝ≥0∞))))
    (hFn : ∀ x,0≤F x) (hFb : ∀ x,F x≤T) :
    ∀ᵐ x ∂μ,0≤(μ.withDensity (fun x=>(w x:ℝ≥0∞)))[F|m] x ∧
      (μ.withDensity (fun x=>(w x:ℝ≥0∞)))[F|m] x≤T := by
  let ν := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  have h1 := condExp_nonneg (μ:=ν) (m:=m) (Eventually.of_forall hFn)
  have h2 := condExp_mono (μ:=ν) (m:=m) hF (integrable_const T) (Eventually.of_forall hFb)
  rw [condExp_const hm T] at h2
  have h3 := (ae_withDensity_iff hw.coe_nnreal_ennreal).1 (h1.and h2)
  exact h3.mono (fun x H=>H (ne_of_gt (by exact_mod_cast hwp x)))

theorem actual_sparse_weighted_node (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    (hm : m ≤ m0) (A E : Set Ω) (hA : MeasurableSet[m] A) (hE : MeasurableSet[m0] E)
    (hEA : E⊆A)
    (hbudget : ∀ D : Set Ω,MeasurableSet[m] D→(1/2:ℝ≥0∞)*μ (D∩A)≤μ (D∩E))
    (σ w : Ω→ℝ≥0) (hσ : Measurable[m0] σ) (hw : Measurable[m0] w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hσi : Integrable (fun x=>(σ x:ℝ)) μ) (hwi : Integrable (fun x=>(w x:ℝ)) μ)
    [IsFiniteMeasure (μ.withDensity (fun x=>(σ x:ℝ≥0∞)))]
    [IsFiniteMeasure (μ.withDensity (fun x=>(w x:ℝ≥0∞)))]
    {p Q T : ℝ} (hp : 2≤p) (hQ : 0≤Q) (hT : 0≤T)
    (hpow : Integrable (fun x=>(σ x:ℝ)^(2-p)) μ)
    (hAp : ∀ᵐ x ∂μ,μ[fun x=>(w x:ℝ)|m] x*(μ[fun x=>(σ x:ℝ)|m] x)^(p-1)≤Q)
    (F G : Ω→ℝ) (hF : Integrable F (μ.withDensity (fun x=>(σ x:ℝ≥0∞))))
    (hG : Integrable G (μ.withDensity (fun x=>(w x:ℝ≥0∞))))
    (hFn : ∀ x,0≤F x) (hGn : ∀ x,0≤G x) (hFb : ∀ x,F x≤T) (hGb : ∀ x,G x≤T) :
    IntegrableOn (fun x=>μ[fun x=>(σ x:ℝ)*F x|m] x*μ[fun x=>(w x:ℝ)*G x|m] x) A μ ∧
    (∫ x in A,μ[fun x=>(σ x:ℝ)*F x|m] x*μ[fun x=>(w x:ℝ)*G x|m] x ∂μ)≤
      (2:ℝ)^(p-1)*Q*(∫ x in E,(μ.withDensity (fun x=>(σ x:ℝ≥0∞)))[F|m] x*
        (μ.withDensity (fun x=>(w x:ℝ≥0∞)))[G|m] x*(σ x:ℝ)^(2-p) ∂μ) := by
  let S := μ[fun x=>(σ x:ℝ)|m]
  let W := μ[fun x=>(w x:ℝ)|m]
  let F' := (μ.withDensity (fun x=>(σ x:ℝ≥0∞)))[F|m]
  let G' := (μ.withDensity (fun x=>(w x:ℝ≥0∞)))[G|m]
  let U := fun x=>F' x*G' x
  let L := μ[fun x=>(σ x:ℝ)*F x|m]
  let R := μ[fun x=>(w x:ℝ)*G x|m]
  let Y := μ[E.indicator (fun x=>(σ x:ℝ)^(2-p))|m]
  let q := (2:ℝ)-p
  let C := (2:ℝ)^(p-1)*Q
  have hq : q≤0 := by dsimp [q]; linarith
  have hC : 0≤C := by dsimp [C]; positivity
  have hS : ∀ᵐ x ∂μ,0<S x := by
    have H := actual_condExp_masked_pos μ hm univ MeasurableSet.univ
      (fun x=>(σ x:ℝ)) (fun x=>by exact_mod_cast hσp x) hσi
    simpa [indicator_univ,condExp_const hm (1:ℝ),S] using H
  have hW : ∀ᵐ x ∂μ,0<W x := by
    have H := actual_condExp_masked_pos μ hm univ MeasurableSet.univ
      (fun x=>(w x:ℝ)) (fun x=>by exact_mod_cast hwp x) hwi
    simpa [indicator_univ,condExp_const hm (1:ℝ),W] using H
  have hF' := actual_weighted_condExp_bdd μ hm σ hσ hσp F hF hFn hFb
  have hG' := actual_weighted_condExp_bdd μ hm w hw hwp G hG hGn hGb
  have hUn : ∀ᵐ x ∂μ,0≤U x ∧ U x≤T*T := by
    filter_upwards [hF',hG'] with x hx hy
    exact ⟨mul_nonneg hx.1 hy.1,mul_le_mul hx.2 hy.2 hy.1 hT⟩
  have hUi : StronglyMeasurable[m] U := stronglyMeasurable_condExp.mul stronglyMeasurable_condExp
  have hY := actual_sparse_negpow_half μ hm E hE (fun x=>(σ x:ℝ))
      (fun x=>by exact_mod_cast hσp x) hσi (q:=q) hq hpow
  have hB := actual_condExp_half_of_budget μ hm A E hA hE hbudget
  have hL := actual_condExp_density_prod μ hm σ hσ hσi F hF
  have hR := actual_condExp_density_prod μ hm w hw hwi G hG
  have hnode : ∀ᵐ x ∂μ,x∈A→L x*R x≤C*U x*Y x := by
    filter_upwards [hS,hW,hUn,hL,hR,hAp,hY,hB] with x hs hw' hu hl hr hap hy hb hx
    have hpowS : S x^(p-1)*S x^q=S x := by
      rw [←Real.rpow_add hs,show p-1+q=1 by dsimp [q]; ring,Real.rpow_one]
    have hAp' := mul_le_mul_of_nonneg_right hap (Real.rpow_nonneg hs.le q)
    change W x*S x^(p-1)*S x^q≤Q*S x^q at hAp'
    rw [mul_assoc,hpowS] at hAp'
    have hy' := hy (hb hx)
    change ((1/2:ℝ)^(1-q))*S x^q≤Y x at hy'
    have hinv : (2:ℝ)^(p-1)*(1/2:ℝ)^(1-q)=1 := by
      rw [show 1-q=p-1 by dsimp [q]; ring,Real.div_rpow (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤2),
        Real.one_rpow,mul_div_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _))]
    have hy'' := mul_le_mul_of_nonneg_left hy' (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) (p-1))
    rw [←mul_assoc,hinv,one_mul] at hy''
    change L x=S x*F' x at hl
    change R x=W x*G' x at hr
    calc
      _ = W x*S x*U x := by rw [hl,hr]; dsimp [U]; ring
      _ ≤ Q*S x^q*U x := mul_le_mul_of_nonneg_right hAp' hu.1
      _ ≤ Q*((2:ℝ)^(p-1)*Y x)*U x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy'' hQ) hu.1
      _ = _ := by dsimp [C]; ring
  let U' := A.indicator U
  have hU'm : StronglyMeasurable[m] U' := hUi.indicator hA
  have hU'b : ∀ᵐ x ∂μ,‖U' x‖≤T*T := by
    filter_upwards [hUn] with x hx
    by_cases h : x∈A
    · simpa [U',h,Real.norm_of_nonneg hx.1] using hx.2
    · simp [U',h,mul_nonneg hT hT]
  have hYint : Integrable Y μ := integrable_condExp
  have hprod : Integrable (fun x=>U' x*Y x) μ :=
    hYint.bdd_mul (hU'm.mono hm).aestronglyMeasurable hU'b
  have hprod' : Integrable (fun x=>U' x*E.indicator (fun x=>(σ x:ℝ)^q) x) μ :=
    (hpow.indicator hE).bdd_mul (hU'm.mono hm).aestronglyMeasurable hU'b
  have hLRn : ∀ᵐ x ∂μ,0≤L x*R x := by
    filter_upwards [hL,hR,hS,hW,hF',hG'] with x hl hr hs hw' hf' hg'
    change L x=S x*F' x at hl
    change R x=W x*G' x at hr
    rw [hl,hr]
    exact mul_nonneg (mul_nonneg hs.le hf'.1) (mul_nonneg hw'.le hg'.1)
  have hdom : ∀ᵐ x ∂μ,‖A.indicator (fun x=>L x*R x) x‖≤C*(U' x*Y x) := by
    filter_upwards [hnode,hLRn] with x h hx
    by_cases hA' : x∈A
    · simpa [U',hA',Real.norm_of_nonneg hx,mul_assoc] using h hA'
    · simp [U',hA']
  have hdomI : Integrable (A.indicator (fun x=>L x*R x)) μ := (hprod.const_mul C).mono'
    ((stronglyMeasurable_condExp.mul stronglyMeasurable_condExp).mono hm |>.indicator (hm _ hA)).aestronglyMeasurable hdom
  have hpull := condExp_mul_of_stronglyMeasurable_left hU'm hprod' (hpow.indicator hE)
  have hpullI : (∫ x,U' x*Y x ∂μ)=∫ x,U' x*E.indicator (fun x=>(σ x:ℝ)^q) x ∂μ := by
    rw [←integral_condExp (μ:=μ) (f:=fun x=>U' x*E.indicator (fun x=>(σ x:ℝ)^q) x) hm]
    exact integral_congr_ae hpull.symm
  refine ⟨(integrable_indicator_iff (hm _ hA)).mp hdomI,?_⟩
  change (∫ x in A,L x*R x ∂μ)≤C*(∫ x in E,U x*(σ x:ℝ)^q ∂μ)
  rw [←integral_indicator (hm _ hA)]
  calc
    _ ≤ ∫ x,C*(U' x*Y x) ∂μ := integral_mono_ae hdomI (hprod.const_mul C)
      (hdom.mono (fun x H=>(le_abs_self _).trans H))
    _ = _ := by
      rw [integral_const_mul,hpullI,←integral_indicator hE]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x∈E
      · simp [hx,U',hEA hx]
      · simp [hx]

end
end R256.Actual

end

/-! ## R256.ActualDoobStrong -/

@[expose] public section

/-! Genuine finite-level Doob Lp budget from the already checked weak
L1 theorem: truncate the actual terminal input at t/2, then perform
power layer-cake under the original measure and density g dμ.
No conditional Jensen for arbitrary positive exponents is needed. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000
variable {Ω : Type*} [MeasurableSpace Ω]

def actualDoobMax (μ : Measure Ω) (filt : Filtration ℕ ‹MeasurableSpace Ω›) (f : Ω→ℝ) (N : ℕ) (x : Ω) : ℝ :=
  max 0 ((Finset.range (N+1)).sup' Finset.nonempty_range_add_one (fun n=>μ[f|filt n] x))

theorem actualDoobMax_nonneg (μ : Measure Ω) (filt : Filtration ℕ ‹MeasurableSpace Ω›)
    (f : Ω→ℝ) (N : ℕ) (x : Ω) : 0≤actualDoobMax μ filt f N x := le_max_left _ _

theorem actualDoobMax_measurable (μ : Measure Ω) (filt : Filtration ℕ ‹MeasurableSpace Ω›)
    (f : Ω→ℝ) (N : ℕ) : Measurable (actualDoobMax μ filt f N) := by
  let H := fun x=>((Finset.range (N+1)).sup' Finset.nonempty_range_add_one (fun n=>μ[f|filt n] x))
  have hH : Measurable H := Finset.measurable_range_sup'' (n:=N) (f:=fun n=>μ[f|filt n]) (fun n _=>(stronglyMeasurable_condExp.mono (filt.le n)).measurable)
  exact (measurable_const (a:= (0:ℝ))).max hH

theorem actualDoobMax_ge (μ : Measure Ω) (filt : Filtration ℕ ‹MeasurableSpace Ω›)
    (f : Ω→ℝ) (N n : ℕ) (hn : n≤N) (x : Ω) :
    μ[f|filt n] x≤actualDoobMax μ filt f N x :=
  (Finset.le_sup' (fun n=>μ[f|filt n] x) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)

theorem actualDoobMax_tail (μ : Measure Ω) (filt : Filtration ℕ ‹MeasurableSpace Ω›)
    (f : Ω→ℝ) (N : ℕ) {t : ℝ} (ht : 0<t) :
    {x|t<actualDoobMax μ filt f N x}={x|∃ n≤N,t<μ[f|filt n] x} := by
  ext x
  unfold actualDoobMax
  simp only [mem_setOf_eq,lt_max_iff,not_lt_of_ge ht.le,false_or,Finset.lt_sup'_iff,Finset.mem_range]
  exact exists_congr (fun n=>by rw [Nat.lt_succ_iff])

theorem actualDoobMax_trunc_weak (μ : Measure Ω) [IsFiniteMeasure μ]
    (filt : Filtration ℕ ‹MeasurableSpace Ω›) (f : Ω→ℝ) (hf : Integrable f μ)
    (hfm : Measurable f) (hfn : ∀ x,0≤f x) (N : ℕ) {t : ℝ} (ht : 0<t) :
    ENNReal.ofReal (t/2)*μ {x|t<actualDoobMax μ filt f N x}≤
      (μ.withDensity (fun x=>ENNReal.ofReal (f x))) {x|t<2*f x} := by
  let D := {x|t/2<f x}
  let g := D.indicator f
  let h := Dᶜ.indicator f
  have hD : MeasurableSet D := measurableSet_lt measurable_const hfm
  have hgi : Integrable g μ := hf.indicator hD
  have hhi : Integrable h μ := hf.indicator hD.compl
  have hg0 (x : Ω) : 0≤g x := by
    by_cases H : x∈D <;> simp [g,H,hfn x]
  have hhbd (x : Ω) : h x≤t/2 := by
    by_cases H : x∈D
    · simp [h,H]; positivity
    · have H' : f x≤t/2 := le_of_not_gt H
      simpa [h,H] using H'
  have hsplit : f=g+h := by
    funext x
    by_cases H : x∈D <;> simp [g,h,H]
  have hce (n : ℕ) : ∀ᵐ x ∂μ,μ[f|filt n] x≤μ[g|filt n] x+t/2 := by
    have H := condExp_mono (m:=filt n) hhi (integrable_const (t/2)) (Eventually.of_forall hhbd)
    rw [condExp_const (filt.le n)] at H
    have HE : μ[f|filt n]=ᵐ[μ] μ[g|filt n]+μ[h|filt n] := by
      nth_rewrite 1 [hsplit]
      exact condExp_add hgi hhi _
    filter_upwards [H,HE] with x hx hxe
    rw [hxe]
    exact add_le_add_right hx _
  have hinc : μ {x|t<actualDoobMax μ filt f N x}≤μ {x|∃ n≤N,t/2<μ[g|filt n] x} := by
    rw [actualDoobMax_tail μ filt f N ht]
    apply measure_mono_ae
    filter_upwards [ae_all_iff.mpr hce] with x hh hx
    obtain ⟨n,hn,htn⟩ := hx
    exact ⟨n,hn,by linarith [hh n]⟩
  have hweak := actual_doob_condExp_weak μ filt g hgi hg0 N (show 0<t/2 by positivity)
  have hη : (μ.withDensity (fun x=>ENNReal.ofReal (f x))) {x|t<2*f x}=
      ENNReal.ofReal (∫ x,g x ∂μ) := by
    have he : {x|t<2*f x}=D := by ext x; change t<2*f x ↔ t/2<f x; constructor <;> intro H <;> linarith
    rw [he,withDensity_apply _ hD,←ofReal_integral_eq_lintegral_ofReal hf.integrableOn
      (Eventually.of_forall hfn),←integral_indicator hD]
  calc
    _ ≤ ENNReal.ofReal (t/2)*μ {x|∃ n≤N,t/2<μ[g|filt n] x} := mul_le_mul_right hinc _
    _ ≤ ENNReal.ofReal (t/2)*ENNReal.ofReal ((∫ x,g x ∂μ)/(t/2)) := mul_le_mul_right hweak _
    _ = _ := by
      rw [←ENNReal.ofReal_mul (by positivity),hη]
      congr 1
      exact mul_div_cancel₀ _ (by positivity)

theorem actual_power_layercake (μ : Measure Ω) (g : Ω→ℝ) (hgm : Measurable g)
    (hgn : ∀ x,0≤g x) {r : ℝ} (hr : 0<r) :
    (∫⁻ x,ENNReal.ofReal (g x^r) ∂μ)=
      ∫⁻ t in Ioi (0:ℝ),μ {x|t<g x}*ENNReal.ofReal (r*t^(r-1)) := by
  have hI (t : ℝ) (ht : 0<t) : IntervalIntegrable (fun t:ℝ=>r*t^(r-1)) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=t) (by linarith : -1<r-1)).const_mul r
  have H := lintegral_comp_eq_lintegral_meas_lt_mul μ (Eventually.of_forall hgn) hgm.aemeasurable hI
    (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
        exact mul_nonneg hr.le (Real.rpow_nonneg ht.le _))
  have he (x : Ω) : (∫ t in (0:ℝ)..g x,r*t^(r-1))=g x^r := by
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith : -1<r-1)),
      show r-1+1=r by ring,Real.zero_rpow hr.ne',sub_zero]
    exact mul_div_cancel₀ _ hr.ne'
  simpa only [he] using H

theorem actual_doob_strong_rpow (μ : Measure Ω) [IsFiniteMeasure μ]
    (filt : Filtration ℕ ‹MeasurableSpace Ω›) (f : Ω→ℝ) (hf : Integrable f μ)
    (hfm : Measurable f) (hfn : ∀ x,0≤f x) (N : ℕ) {p : ℝ} (hp : 1<p) :
    (∫⁻ x,ENNReal.ofReal (actualDoobMax μ filt f N x^p) ∂μ)≤
      ENNReal.ofReal ((2:ℝ)^p*p/(p-1))*(∫⁻ x,ENNReal.ofReal (f x^p) ∂μ) := by
  let g := actualDoobMax μ filt f N
  let ν := μ.withDensity (fun x=>ENNReal.ofReal (f x))
  let h := fun x=>2*f x
  let c := 2*p/(p-1)
  have hc : 0<c := by dsimp [c]; exact div_pos (mul_pos (by norm_num) (by linarith)) (sub_pos.mpr hp)
  have hp0 : 0<p := by linarith
  have hq : 0<p-1 := sub_pos.mpr hp
  have hhm : Measurable h := measurable_const.mul hfm
  have hhn (x : Ω) : 0≤h x := mul_nonneg (by norm_num) (hfn x)
  have htail : (∫⁻ t in Ioi (0:ℝ),μ {x|t<g x}*ENNReal.ofReal (p*t^(p-1)))≤
      ∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal c*(ν {x|t<h x}*ENNReal.ofReal ((p-1)*t^(p-2))) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have ht0 : 0<t := ht
    have hh := actualDoobMax_trunc_weak μ filt f hf hfm hfn N ht0
    have hcoef : p*t^(p-1)=(t/2)*(c*((p-1)*t^(p-2))) := by
      dsimp [c]
      have he : t^(p-1)=t*t^(p-2) := by
        rw [show p-1=1+(p-2) by ring,Real.rpow_add ht0,Real.rpow_one]
      rw [he]
      field_simp <;> ring
    rw [hcoef,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hc.le]
    calc
      _ = ENNReal.ofReal c*((ENNReal.ofReal (t/2)*μ {x|t<g x})*ENNReal.ofReal ((p-1)*t^(p-2))) := by ac_rfl
      _ ≤ _ := mul_le_mul_right (mul_le_mul_left hh _) _
  have hmTail : Measurable (fun t:ℝ=>ν {x|t<h x}*ENNReal.ofReal ((p-1)*t^(p-2))) :=
    (show Antitone (fun t:ℝ=>ν {x|t<h x}) from fun t s hts=>measure_mono (fun x hx=>hts.trans_lt hx)).measurable.mul
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _)))
  rw [actual_power_layercake μ g (actualDoobMax_measurable _ _ _ _) (actualDoobMax_nonneg _ _ _ _) hp0]
  apply htail.trans
  rw [lintegral_const_mul _ hmTail]
  simp_rw [show p-2=p-1-1 by ring]
  rw [←actual_power_layercake ν h hhm hhn hq]
  have hη : (∫⁻ x,ENNReal.ofReal (h x^(p-1)) ∂ν)=
      ENNReal.ofReal ((2:ℝ)^(p-1))*(∫⁻ x,ENNReal.ofReal (f x^p) ∂μ) := by
    change (∫⁻ x,ENNReal.ofReal (h x^(p-1)) ∂μ.withDensity (fun x=>ENNReal.ofReal (f x)))=_
    rw [lintegral_withDensity_eq_lintegral_mul μ (f:=fun x=>ENNReal.ofReal (f x))
      (g:=fun x=>ENNReal.ofReal (h x^(p-1))) (ENNReal.measurable_ofReal.comp hfm)
      (ENNReal.measurable_ofReal.comp (hhm.pow_const _)),
]
    rw [←lintegral_const_mul (f:=fun x=>ENNReal.ofReal (f x^p)) _
      (ENNReal.measurable_ofReal.comp (hfm.pow_const p))]
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (f x)*ENNReal.ofReal (h x^(p-1))=
      ENNReal.ofReal ((2:ℝ)^(p-1))*ENNReal.ofReal (f x^p)
    rw [←ENNReal.ofReal_mul (hfn x),←ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _)]
    congr 1
    dsimp [h]
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (hfn x)]
    have he : f x*f x^(p-1)=f x^p := by
      by_cases hz : f x=0
      · simp [hz,Real.zero_rpow hp0.ne',Real.zero_rpow hq.ne']
      · nth_rewrite 1 [←Real.rpow_one (f x)]
        rw [←Real.rpow_add (lt_of_le_of_ne (hfn x) (Ne.symm hz)),show 1+(p-1)=p by ring]
    rw [←mul_left_comm,he]
  rw [hη,←mul_assoc,←ENNReal.ofReal_mul hc.le]
  have hcoef : c*(2:ℝ)^(p-1)=(2:ℝ)^p*p/(p-1) := by
    dsimp [c]
    rw [show p=1+(p-1) by ring,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
    ring_nf
  rw [hcoef]

end
end R256.Actual

end

/-! ## R256.ActualWeightedDoobHolder -/

@[expose] public section

/-! The actual mixed weighted Doob integral in W6. The Hölder
factors retain their distinct original weighted measures;
the dual weight identity is verified in real powers. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω]

def actualDoobFactor (p : ℝ) : ℝ := (2:ℝ)^p*p/(p-1)

theorem actual_weighted_doob_holder (μ : Measure Ω) [IsFiniteMeasure μ]
    (filt : Filtration ℕ ‹MeasurableSpace Ω›) (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    [IsFiniteMeasure (μ.withDensity (fun x=>(σ x:ℝ≥0∞)))]
    [IsFiniteMeasure (μ.withDensity (fun x=>(w x:ℝ≥0∞)))]
    {p : ℝ} (hp : 1<p)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (F G : Ω→ℝ) (hFm : Measurable F) (hGm : Measurable G)
    (hF : Integrable F (μ.withDensity (fun x=>(σ x:ℝ≥0∞))))
    (hG : Integrable G (μ.withDensity (fun x=>(w x:ℝ≥0∞))))
    (hFn : ∀ x,0≤F x) (hGn : ∀ x,0≤G x) (N : ℕ) :
    (∫⁻ x,ENNReal.ofReal (actualDoobMax (μ.withDensity (fun x=>(σ x:ℝ≥0∞))) filt F N x*
       actualDoobMax (μ.withDensity (fun x=>(w x:ℝ≥0∞))) filt G N x*(σ x:ℝ)^(2-p)) ∂μ)≤
      (ENNReal.ofReal (actualDoobFactor p)*(∫⁻ x,ENNReal.ofReal (F x^p)
        ∂μ.withDensity (fun x=>(σ x:ℝ≥0∞))))^(1/p)*
      (ENNReal.ofReal (actualDoobFactor (p/(p-1)))*(∫⁻ x,ENNReal.ofReal (G x^(p/(p-1)))
        ∂μ.withDensity (fun x=>(w x:ℝ≥0∞))))^(1/(p/(p-1))) := by
  let ν := μ.withDensity (fun x=>(σ x:ℝ≥0∞))
  let η := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  let r := p/(p-1)
  let U := actualDoobMax ν filt F N
  let V := actualDoobMax η filt G N
  let f := fun x=>ENNReal.ofReal (U x*(σ x:ℝ)^(1/p))
  let g := fun x=>ENNReal.ofReal (V x*(w x:ℝ)^(1/r))
  have hp0 : 0<p := by linarith
  have hr : 1<r := by
    dsimp [r]
    exact (lt_div_iff₀ (sub_pos.mpr hp)).2 (by linarith)
  have hr0 : 0<r := by linarith
  have hpq : p.HolderConjugate r := Real.HolderConjugate.conjExponent hp
  have hU := actualDoobMax_nonneg ν filt F N
  have hV := actualDoobMax_nonneg η filt G N
  have hUm := actualDoobMax_measurable ν filt F N
  have hVm := actualDoobMax_measurable η filt G N
  have hfm : Measurable f := ENNReal.measurable_ofReal.comp (hUm.mul (hσ.coe_nnreal_real.pow_const _))
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp (hVm.mul (hw.coe_nnreal_real.pow_const _))
  have hsplit (x : Ω) : (σ x:ℝ)^(1/p)*(w x:ℝ)^(1/r)=(σ x:ℝ)^(2-p) := by
    have hσx : 0<(σ x:ℝ) := by exact_mod_cast hσp x
    rw [hdual,←Real.rpow_mul hσx.le,←Real.rpow_add hσx]
    congr 1
    dsimp [r]
    field_simp <;> ring
  have hfg : (fun x=>ENNReal.ofReal (U x*V x*(σ x:ℝ)^(2-p)))=f*g := by
    funext x
    change _=ENNReal.ofReal (U x*(σ x:ℝ)^(1/p))*ENNReal.ofReal (V x*(w x:ℝ)^(1/r))
    rw [←ENNReal.ofReal_mul (mul_nonneg (hU x) (Real.rpow_nonneg (σ x).coe_nonneg _))]
    congr 1
    rw [←hsplit]
    ring
  have hfp : (∫⁻ x,f x^p ∂μ)=∫⁻ x,ENNReal.ofReal (U x^p) ∂ν := by
    change _=∫⁻ x,ENNReal.ofReal (U x^p) ∂μ.withDensity (fun x=>(σ x:ℝ≥0∞))
    rw [lintegral_withDensity_eq_lintegral_mul μ (f:=fun x=>(σ x:ℝ≥0∞))
      (g:=fun x=>ENNReal.ofReal (U x^p)) hσ.coe_nnreal_ennreal (ENNReal.measurable_ofReal.comp (hUm.pow_const p))]
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (U x*(σ x:ℝ)^(1/p))^p=(σ x:ℝ≥0∞)*ENNReal.ofReal (U x^p)
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hU x) (Real.rpow_nonneg (σ x).coe_nonneg _)) hp0.le,
      Real.mul_rpow (hU x) (Real.rpow_nonneg (σ x).coe_nonneg _),←Real.rpow_mul (σ x).coe_nonneg,
      show 1/p*p=1 by field_simp,Real.rpow_one,ENNReal.ofReal_mul (Real.rpow_nonneg (hU x) _),
      ENNReal.ofReal_coe_nnreal,mul_comm]
  have hgr : (∫⁻ x,g x^r ∂μ)=∫⁻ x,ENNReal.ofReal (V x^r) ∂η := by
    change _=∫⁻ x,ENNReal.ofReal (V x^r) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞))
    rw [lintegral_withDensity_eq_lintegral_mul μ (f:=fun x=>(w x:ℝ≥0∞))
      (g:=fun x=>ENNReal.ofReal (V x^r)) hw.coe_nnreal_ennreal (ENNReal.measurable_ofReal.comp (hVm.pow_const r))]
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (V x*(w x:ℝ)^(1/r))^r=(w x:ℝ≥0∞)*ENNReal.ofReal (V x^r)
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hV x) (Real.rpow_nonneg (w x).coe_nonneg _)) hr0.le,
      Real.mul_rpow (hV x) (Real.rpow_nonneg (w x).coe_nonneg _),←Real.rpow_mul (w x).coe_nonneg,
      show 1/r*r=1 by field_simp,Real.rpow_one,ENNReal.ofReal_mul (Real.rpow_nonneg (hV x) _),
      ENNReal.ofReal_coe_nnreal,mul_comm]
  change (∫⁻ x,ENNReal.ofReal (U x*V x*(σ x:ℝ)^(2-p)) ∂μ)≤_
  rw [hfg]
  apply (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hfm.aemeasurable hgm.aemeasurable).trans
  rw [hfp,hgr]
  exact mul_le_mul'
    (ENNReal.rpow_le_rpow (actual_doob_strong_rpow ν filt F hF hFm hFn N hp) (by positivity))
    (ENNReal.rpow_le_rpow (actual_doob_strong_rpow η filt G hG hGm hGn N hr) (by positivity))

end
end R256.Actual

end

/-! ## R256.ActualPositivePullout -/

@[expose] public section

/-! Conditional averaging against arbitrary nonnegative adapted tests.
The real conditional product integrability is first proved for the
bounded truncations, then a true monotone limit yields nonnegative pairing
with no hidden integrability condition. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} {m m0 : MeasurableSpace Ω}

theorem actual_condExp_nonneg_pullout (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    (hm : m ≤ m0) (u g : Ω→ℝ) (hum : Measurable[m] u) (hun : ∀ x,0≤u x)
    (hgi : Integrable g μ) (hgn : ∀ x,0≤g x) :
    (∫⁻ x,ENNReal.ofReal (u x*μ[g|m] x) ∂μ)=∫⁻ x,ENNReal.ofReal (u x*g x) ∂μ := by
  let U := fun (n:ℕ) x=>min (u x) (n:ℝ)
  let G := μ[g|m]
  have hU (n:ℕ) : StronglyMeasurable[m] (U n) := (hum.min measurable_const).stronglyMeasurable
  have hU0 (n:ℕ) (x:Ω) : 0≤U n x := le_min (hun x) (Nat.cast_nonneg n)
  have hUbd (n:ℕ) (x:Ω) : ‖U n x‖≤(n:ℝ) := by rw [Real.norm_of_nonneg (hU0 n x)]; exact min_le_right _ _
  have hG0 : 0≤ᵐ[μ] G := condExp_nonneg (Eventually.of_forall hgn)
  have hGi : Integrable G μ := integrable_condExp
  have hprod (n:ℕ) : Integrable (fun x=>U n x*g x) μ :=
    hgi.bdd_mul ((hU n).mono hm).aestronglyMeasurable (Eventually.of_forall (hUbd n))
  have hprod' (n:ℕ) : Integrable (fun x=>U n x*G x) μ :=
    hGi.bdd_mul ((hU n).mono hm).aestronglyMeasurable (Eventually.of_forall (hUbd n))
  have hEq (n:ℕ) : (∫⁻ x,ENNReal.ofReal (U n x*G x) ∂μ)=
        ∫⁻ x,ENNReal.ofReal (U n x*g x) ∂μ := by
    rw [←ofReal_integral_eq_lintegral_ofReal (hprod' n)
        (hG0.mono (fun x hx=>mul_nonneg (hU0 n x) hx)),
      ←ofReal_integral_eq_lintegral_ofReal (hprod n)
        (Eventually.of_forall (fun x=>mul_nonneg (hU0 n x) (hgn x)))]
    congr 1
    rw [←integral_condExp (μ:=μ) (f:=fun x=>U n x*g x) hm]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left (hU n) (hprod n) hgi).symm
  have hmono (n:ℕ) (x:Ω) : U n x≤U (n+1) x := min_le_min le_rfl (by exact_mod_cast Nat.le_succ n)
  have hlim (a : ℝ) (ha : 0≤a) (x : Ω) :
      (⨆ n:ℕ,ENNReal.ofReal (U n x*a))=ENNReal.ofReal (u x*a) := by
    apply le_antisymm
    · exact iSup_le (fun n=>ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) ha))
    obtain ⟨n,hn⟩ := exists_nat_ge (u x)
    apply le_iSup_of_le n
    change ENNReal.ofReal (u x*a)≤ENNReal.ofReal (min (u x) ↑n*a)
    rw [min_eq_left hn]
  have hMeas (n : ℕ) : AEMeasurable (fun x=>ENNReal.ofReal (U n x*G x)) μ :=
    ((hprod' n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have hMeas' (n : ℕ) : AEMeasurable (fun x=>ENNReal.ofReal (U n x*g x)) μ :=
    ((hprod n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have hL : (∫⁻ x,ENNReal.ofReal (u x*G x) ∂μ)=⨆ n:ℕ,∫⁻ x,ENNReal.ofReal (U n x*G x) ∂μ := by
    rw [←lintegral_iSup' hMeas
      (hG0.mono (fun x hx=>monotone_nat_of_le_succ (fun n=>ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hmono n x) hx))))]
    apply lintegral_congr_ae
    exact hG0.mono (fun x hx=>(hlim _ hx x).symm)
  have hR : (∫⁻ x,ENNReal.ofReal (u x*g x) ∂μ)=⨆ n:ℕ,∫⁻ x,ENNReal.ofReal (U n x*g x) ∂μ := by
    rw [←lintegral_iSup' hMeas'
      (Eventually.of_forall (fun x=>monotone_nat_of_le_succ (fun n=>ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hmono n x) (hgn x)))))]
    exact lintegral_congr (fun x=>(hlim _ (hgn x) x).symm)
  change (∫⁻ x,ENNReal.ofReal (u x*G x) ∂μ)=_
  rw [hL,hR]
  exact congrArg iSup (funext hEq)

end
end R256.Actual

end
