module
public import R564R566.ConvergenceEnumerate
@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators ENNReal Topology
namespace PTZ.R564R566

universe convU
variable {F:ℕ → ℕ} (G:ConvergenceGeometry.{convU} F)

def phaseCorrelation (n:ℤ) : ℂ :=
  ∫ω,phaseOrigin₀ ω*phaseOrigin₁ (planeShift (n,0) ω)*
        phaseOrigin₂ (planeShift (0,n) ω) ∂(G.ν:Measure PhaseSymbolSpace)

theorem phaseCorrelation_norm (n:ℤ) : ‖phaseCorrelation G n‖ ≤ 1 := by
  have h : ∀ω,‖phaseOrigin₀ ω*phaseOrigin₁ (planeShift (n,0) ω)*
      phaseOrigin₂ (planeShift (0,n) ω)‖ ≤ 1 := by
    intro ω
    simp [phaseOrigin₀,phaseOrigin₁,phaseOrigin₂,norm_mul,circleCharacter_norm]
  have hN:=norm_integral_le_of_norm_le_const (μ:=(G.ν:Measure PhaseSymbolSpace)) (ae_of_all _ h)
  simpa [phaseCorrelation,Measure.real,measure_univ] using hN

theorem geomGroup_phase (i t:ℕ) (ht:t < (geomPlan G).m i) (n:ℕ) (hn:n∈geomGroup G i t) :
    ‖phaseCorrelation G (n:ℤ)-circleCharacter (alternatingPhase (i+1))‖ ≤ 3/100 := by
  obtain ⟨a,ha,hN⟩:=mem_image.mp hn
  have hAllow:=geomSample_allowed G i (t+1) (by omega) ht a ha
  have hPhase:=G.phase (i+2) (sampleVector i (t+1:ℕ) a) hAllow
  have hPos := geom_sample_positive G i (t+1) 0 (by omega) ht a ha (by omega)
  have hTime : (n:ℤ)=sampledTime (geomPositions G) i (t+1:ℕ) a := by
    rw [←hN,Int.toNat_of_nonneg hPos.le]
  rw [hTime]
  have h1 : ‖phaseCorrelation G (sampledTime (geomPositions G) i (t+1:ℕ) a)-
      circleCharacter (blockPrefixLabel stageDim stageLabel (i+2) (sampleVector i (t+1:ℕ) a))‖ ≤ 2*(1/100:ℝ) := by
    simpa only [sampleVector_code,geomPositions,phaseCorrelation] using hPhase
  have h2:=sampleVector_phase i (t+1:ℕ) a ((geomSample G i).support a ha)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (circleCharacter (blockPrefixLabel stageDim stageLabel (i+2) (sampleVector i (t+1:ℕ) a))) _).trans (by linarith)

theorem geomStart_dominance (i:ℕ) :
    ((geomPlan G).start i:ℝ)/((geomPlan G).start (i+1):ℝ) ≤ (1/((i+3:ℕ):ℝ)^2) := by
  let R:=geomPlan G
  let M := convergenceM.{convU}
  let K := ∑ j∈range (i+1),M j
  have h1 : R.start i ≤ K^2 := by
    unfold RectPlan.start RectPlan.len
    have h (j:ℕ) (hj:j∈range i) : R.m j*R.b j ≤ M (j+1)*M j := by
      exact Nat.mul_le_mul_left _ (geomSample G j).cardLe
    refine (sum_le_sum h).trans ?_
    have hJ (j:ℕ) (hj:j∈range i) : M (j+1)*M j ≤ K*M j := by
      have hm : M (j+1) ≤ K := single_le_sum (s:=range (i+1)) (fun _ _=>Nat.zero_le _) (mem_range.mpr (by have :=mem_range.mp hj;omega))
      exact Nat.mul_le_mul_right _ hm
    refine (sum_le_sum hJ).trans ?_
    rw [←mul_sum,pow_two]
    exact Nat.mul_le_mul_left K (sum_le_sum_of_subset (range_mono (by omega)))
  have hGate := (convergenceM_gate.{convU} (i+1)).2.2.2.2.2.2.2
  have hK : (∑ j:Fin (i+1),M j.val)=K := Fin.sum_univ_eq_sum_range _ _
  rw [hK] at hGate
  have hLen : M (i+1) ≤ R.len i := Nat.le_mul_of_pos_right _ (R.b_pos i)
  have hEnd : M (i+1) ≤ R.start (i+1) := hLen.trans (by rw [R.start_succ];omega)
  have hP : 0 < (R.start (i+1):ℝ) := by exact_mod_cast (R.len_pos i).trans_le (by rw [R.start_succ];omega)
  have hQ : 0 < ((i+3:ℕ):ℝ)^2 := by positivity
  have hMul : ((i+3)^2)*(R.start i) ≤ R.start (i+1) := by
    have hh:=Nat.mul_le_mul_left ((i+3)^2) h1
    have hK' : K^2 ≤ (1+K)^2 := by gcongr;omega
    exact (hh.trans (Nat.mul_le_mul_left _ hK')).trans (hGate.le.trans hEnd)
  apply (div_le_div_iff₀ hP hQ).mpr
  have hM : (((i+3:ℕ):ℝ)^2)*(R.start i:ℝ) ≤ (R.start (i+1):ℝ) := by exact_mod_cast hMul
  linarith

def phaseCesaro (N:ℕ) : ℂ :=
  (∑n∈range N,phaseCorrelation G (geomSequence G n:ℤ))/(N:ℂ)

theorem phaseCesaro_at_end (i:ℕ) :
    ‖phaseCesaro G ((geomPlan G).start (i+1))-circleCharacter (alternatingPhase (i+1))‖ ≤ 1/2 := by
  let R:=geomPlan G
  let σ:=circleCharacter (alternatingPhase (i+1))
  let N:=R.start (i+1)
  have hN : 0 < N := (R.len_pos i).trans_le (by dsimp [N];rw [R.start_succ];omega)
  have hN0 : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  have hg (n:ℕ) : ‖phaseCorrelation G (geomSequence G n:ℤ)-σ‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [circleCharacter_norm];linarith [phaseCorrelation_norm G (geomSequence G n:ℤ)])
  have hCur (n:ℕ) (hn:n < R.len i) : ‖phaseCorrelation G (geomSequence G (R.start i+n):ℤ)-σ‖ ≤ 3/100 := by
    have hstage : R.stage (R.start i+n)=i := R.stage_eq (by omega) (by rw [R.start_succ];omega)
    have hMem:=geomSequence_mem G (R.start i+n)
    have hT:=R.groupAt_lt (R.start i+n)
    rw [hstage] at hMem hT
    exact geomGroup_phase G i (R.groupAt (R.start i+n)) hT _ hMem
  have hErr : ‖∑n∈range N,(phaseCorrelation G (geomSequence G n:ℤ)-σ)‖ ≤
      2*(R.start i:ℝ)+(3/100:ℝ)*(R.len i:ℝ) := by
    dsimp [N]
    rw [R.start_succ,sum_range_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ?_
      simpa [nsmul_eq_mul,mul_comm] using sum_le_sum (fun n (_:n∈range (R.start i))=>hg n)
    · refine (norm_sum_le _ _).trans ?_
      simpa [nsmul_eq_mul,mul_comm] using sum_le_sum (fun n hn=>hCur n (mem_range.mp hn))
  have hIdentity : phaseCesaro G N-σ=(1/(N:ℂ))*(∑n∈range N,(phaseCorrelation G (geomSequence G n:ℤ)-σ)) := by
    unfold phaseCesaro
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    field_simp [hN0] <;> ring
  change ‖phaseCesaro G N-σ‖ ≤ _
  rw [hIdentity,norm_mul,norm_div,norm_one,Complex.norm_natCast]
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hSum : 2*(R.start i:ℝ)+(3/100:ℝ)*(R.len i:ℝ) ≤ (1/2:ℝ)*(N:ℝ) := by
    have hD := geomStart_dominance G i
    have hd' := (div_le_iff₀ hNr).mp hD
    have hQ : (1:ℝ)/((i+3:ℕ):ℝ)^2 ≤ 1/9 := by
      apply (div_le_iff₀ (by positivity)).mpr
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) i]
    have hSmall : (R.start i:ℝ) ≤ (1/9:ℝ)*(N:ℝ) :=
      hd'.trans (mul_le_mul_of_nonneg_right hQ hNr.le)
    have hPart : (R.len i:ℝ) ≤ (N:ℝ) := by exact_mod_cast (show R.len i ≤ N by dsimp [N];rw [R.start_succ];omega)
    linarith
  exact (mul_le_mul_of_nonneg_left (hErr.trans hSum) (by positivity)).trans_eq (by field_simp)

theorem geomSequence_divergence : ¬∃ L:ℂ,Tendsto (phaseCesaro G) atTop (𝓝 L) := by
  rintro ⟨L,hL⟩
  obtain ⟨J,hJ⟩ := Metric.tendsto_atTop.mp hL (1/4:ℝ) (by norm_num)
  let R:=geomPlan G
  let i:=2*J
  have h1 : J ≤ R.start (i+1) := (show J ≤ i+1 by dsimp [i];omega).trans (R.start_ge _)
  have h2 : J ≤ R.start (i+2) := (show J ≤ i+2 by dsimp [i];omega).trans (R.start_ge _)
  have hA := hJ (R.start (i+1)) h1
  have hB := hJ (R.start (i+2)) h2
  rw [dist_eq_norm] at hA hB
  have hEven : (i+2)%2=0 := by dsimp [i];omega
  have hOdd : (i+1)%2≠0 := by dsimp [i];omega
  have hE := phaseCesaro_at_end G (i+1)
  have hO := phaseCesaro_at_end G i
  rw [alternatingPhase_even hEven] at hE
  rw [alternatingPhase_odd hOdd] at hO
  have he : ‖L-(1:ℂ)‖ ≤ ‖phaseCesaro G (R.start (i+2))-L‖+‖phaseCesaro G (R.start (i+2))-1‖ := by
    simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub L (phaseCesaro G (R.start (i+2))) 1
  have ho : ‖L-(-1:ℂ)‖ ≤ ‖phaseCesaro G (R.start (i+1))-L‖+‖phaseCesaro G (R.start (i+1))-(-1)‖ := by
    simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub L (phaseCesaro G (R.start (i+1))) (-1)
  have h := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) L (-1)
  rw [show (1:ℂ)-(-1)=2 by norm_num] at h
  have hNorm : ‖(2:ℂ)‖=2 := by
    change ‖((2:ℝ):ℂ)‖=2
    rw [Complex.norm_real]
    norm_num
  rw [hNorm] at h
  rw [norm_sub_rev (1:ℂ) L] at h
  linarith

end PTZ.R564R566
