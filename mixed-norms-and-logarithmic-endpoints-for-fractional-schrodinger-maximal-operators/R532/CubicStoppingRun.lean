module
public import R532.CubicStoppingState

@[expose] public section
namespace R532
open MeasureTheory Set Finset FourierTransform
open scoped SchwartzMap FourierTransform ENNReal Classical BigOperators
noncomputable section
set_option maxHeartbeats 6000000

structure CubicStopRun (S:CubicStopSchedule)(W:CubicWeight)(U:CubicObservation)(A M:ℝ) where
  state : ℕ→CubicStopState
  initial_raw : (state 0).raw=0
  initial_set : cubicParentUnion (state 0).P=Icc (-S.B) S.B
  valid : ∀j,(state j).Valid S W U A M j
  step : ∀j,CubicStopTransition S W U A j (state j) (state (j+1))

theorem cubic_stop_run_exists (S:CubicStopSchedule)(W:CubicWeight)(U:CubicObservation)
    {A M:ℝ}(hA:0 ≤ A)(hM:0 ≤ M)(hAmp:∀j,S.amp j ≤ M)(hProducer:CubicStageProducer S W U):
    Nonempty (CubicStopRun S W U A M):=by
  obtain ⟨p₀,h₀,hRaw,hSet⟩:=cubic_state_initial S W U hA hM
  let D(j:ℕ):= {p:CubicStopState//p.Valid S W U A M j}
  have hExists:∀j:ℕ,∀p:D j,∃p':D (j+1),CubicStopTransition S W U A j p.val p'.val:=by
    intro j p
    obtain ⟨p',hP',hStep⟩:=cubic_state_next S W U hM hAmp hProducer j p.val p.property
    exact ⟨⟨p',hP'⟩,hStep⟩
  let X:∀j,D j:=fun j=>Nat.rec (motive:=D) ⟨p₀,h₀⟩ (fun j p=>Classical.choose (hExists j p)) j
  refine ⟨⟨fun j=>(X j).val,hRaw,hSet,fun j=>(X j).property,?_⟩⟩
  intro j
  exact Classical.choose_spec (hExists j (X j))

def CubicStopRun.increment {S W U A M}(R:CubicStopRun S W U A M)(j:ℕ):CubicSchwartz:=
  (R.state (j+1)).raw-(R.state j).raw

def CubicStopRun.trimmed {S W U A M}(R:CubicStopRun S W U A M)(j:ℕ):Set ℝ:=
  cubicParentUnion ((R.state j).good S W A) \ cubicParentUnion (R.state (j+1)).P

theorem CubicStopRun.raw_succ {S W U A M}(R:CubicStopRun S W U A M)(j:ℕ):
    (R.state (j+1)).raw=(R.state j).raw+R.increment j:=by
  unfold CubicStopRun.increment
  abel

theorem CubicStopRun.raw_sum {S W U A M}(R:CubicStopRun S W U A M)(j:ℕ):
    (R.state j).raw=∑k∈Finset.range j,R.increment k:=by
  induction j with
  |zero=>simp [R.initial_raw]
  |succ j ih=>rw [R.raw_succ,ih,Finset.sum_range_succ]

theorem CubicStopRun.band_monotone_lo (S:CubicStopSchedule):Monotone S.lo:=by
  apply monotone_nat_of_le_succ
  intro j
  have h:=S.band_pos j
  linarith [S.band_nonempty j,S.band_sep j]

theorem CubicStopRun.band_monotone_hi (S:CubicStopSchedule):Monotone S.hi:=by
  apply monotone_nat_of_le_succ
  intro j
  have h:=S.band_pos j
  linarith [S.band_nonempty j,S.band_nonempty (j+1),S.band_sep j]

theorem CubicStopRun.prefix_support {S W U A M}(R:CubicStopRun S W U A M)(j:ℕ)(ξ:ℝ)
    (hξ:S.hi j < |ξ|):
    (𝓕 (W (R.state (j+1)).raw)) ξ=0:=by
  rw [R.raw_sum,map_sum,←SchwartzMap.fourierTransformCLM_apply (𝕜:=ℂ),map_sum]
  simp only [SchwartzMap.fourierTransformCLM_apply,SchwartzMap.sum_apply]
  apply Finset.sum_eq_zero
  intro k hk
  have hk':k ≤ j:=by have H:=Finset.mem_range.mp hk;omega
  exact (R.step k).1.2.1 ξ (Or.inr ((CubicStopRun.band_monotone_hi S hk').trans_lt hξ))

theorem CubicStopRun.suffix_support {S W U A M}(R:CubicStopRun S W U A M){j n:ℕ}(hjn:j ≤ n)
    (ξ:ℝ)(hξ:|ξ| < S.lo j):
    (𝓕 (W ((R.state n).raw-(R.state j).raw))) ξ=0:=by
  induction n,hjn using Nat.le_induction with
  |base=>simp
  |succ n hjn ih=>
    rw [R.raw_succ]
    have H:(R.state n).raw+R.increment n-(R.state j).raw=
        (R.state n).raw-(R.state j).raw+R.increment n:=by abel
    rw [H,map_add,FourierTransform.fourier_add,SchwartzMap.add_apply,ih]
    rw [zero_add]
    exact (R.step n).1.2.1 ξ (Or.inl (hξ.trans_le (CubicStopRun.band_monotone_lo S hjn)))

theorem cubic_stop_run_HL:
    ∃C:ℝ,0 < C ∧ ∀S W U A M (R:CubicStopRun S W U A M) (n:ℕ)(t:ℝ),0 < t→
      ∀x, x∉cubicHLBad (fun y=>ENNReal.ofReal (‖W (R.state n).raw y‖^2)) (t^2) →
      ∀j ≤ n,‖W (R.state j).raw x‖ ≤ C*t:=by
  obtain ⟨C,hC,hBound⟩:=cubicLowpass_prefix_uniform
  refine ⟨C,hC,?_⟩
  intro S W U A M R n t ht x hx j hj
  cases j with
  |zero=>rw [R.initial_raw,map_zero];simpa using mul_nonneg hC.le ht.le
  |succ j=>
    have hHi:0 < S.hi j:=(S.band_pos j).trans_le (S.band_nonempty j)
    let s:ℝ:=(S.hi j)⁻¹
    have hs:0 < s:=inv_pos.mpr hHi
    let f:=W (R.state (j+1)).raw
    let g:=W ((R.state n).raw-(R.state (j+1)).raw)
    have hSum:f+g=W (R.state n).raw:=by dsimp [f,g];rw [←map_add];congr 1;abel
    apply hBound s hs f g t ht x
    · intro ξ hξ
      apply R.prefix_support
      have H:1 < |ξ|/S.hi j:=by
        rw [show |s*ξ|=|ξ|/S.hi j by rw [abs_mul,abs_of_pos hs];dsimp [s];ring] at hξ
        exact hξ
      simpa using (lt_div_iff₀ hHi).mp H
    · intro ξ hξ
      apply R.suffix_support hj
      have H:|ξ|/S.hi j < 2:=by
        rw [show |s*ξ|=|ξ|/S.hi j by rw [abs_mul,abs_of_pos hs];dsimp [s];ring] at hξ
        exact hξ
      exact ((div_lt_iff₀ hHi).mp H).trans_le (S.band_sep j)
    · rw [hSum];exact hx

end
end R532
