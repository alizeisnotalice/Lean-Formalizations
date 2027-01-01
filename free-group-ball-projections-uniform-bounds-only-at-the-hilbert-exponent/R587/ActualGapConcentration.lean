module
public import R587.PublicPaperVocabulary
public import R587.ActualGapConcentrationBase
@[expose] public section
noncomputable section
namespace R587
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
-- R587.gapTruncA is defined in the literal public mathematical vocabulary.
-- R587.gapDeviationL is defined in the literal public mathematical vocabulary.
-- R587.gapMeanConstant is defined in the literal public mathematical vocabulary.
-- R587.gapConcentrationC is defined in the literal public mathematical vocabulary.

theorem gapConcentration_parameter_bounds {C₀ C₁ ε:ℝ}
    (h₀:0  ≤  C₀)(h₁:0  ≤  C₁)(hε:0  <  ε):
    1  ≤  gapTruncA C₀ C₁ ε ∧ 1  ≤  gapDeviationL C₀ C₁ ε ∧
    0  ≤  gapMeanConstant C₀ C₁ ε ∧ 0  <  gapConcentrationC C₀ C₁ ε :=by
  have hB:0 ≤ gapTailB C₀:=by unfold gapTailB gapTailConst;positivity
  have hA:1 ≤ gapTruncA C₀ C₁ ε:=by unfold gapTruncA;linarith [show 0≤2*C₁*gapTailB C₀/ε by positivity]
  have hL:1 ≤ gapDeviationL C₀ C₁ ε:=by unfold gapDeviationL;linarith [Real.sqrt_nonneg (4*C₁*gapTailB C₀*gapTruncA C₀ C₁ ε/ε)]
  have hlog:=Real.log_nonneg hA
  have hm:0 ≤ gapMeanConstant C₀ C₁ ε:=by unfold gapMeanConstant;positivity [Real.log_pos (show (1:ℝ) < 2 by norm_num)]
  exact ⟨hA,hL,hm,by unfold gapConcentrationC;linarith [mul_nonneg (show 0 ≤ 2*C₁ by positivity) hm]⟩

/-- Original common center: one truncation threshold depending only
on k, n and the fixed error/length constants, not on the law choices. -/
def actualGapCenter (C₀ C₁ ε:ℝ)(n:ℕ){k:ℕ}(D:SmallRadialProjection k)
    (ell:FreeRankTwo→ℝ):ℝ:=
  gapTruncatedCenter D ell (gapTruncA C₀ C₁ ε*n*gapRoot k)

theorem actualGapCenter_bound {C₀ C₁ ε:ℝ}
    (h₀:0 ≤ C₀)(h₁:0 ≤ C₁)(hε:0 < ε){n k:ℕ}(hn:2 ≤ n)
    (D:SmallRadialProjection k)(ell:FreeRankTwo→ℝ)(hell₀:∀g,0 ≤ ell g)(hell:∀g,ell g ≤ C₀*g.norm):
    0 ≤ actualGapCenter C₀ C₁ ε n D ell ∧
    actualGapCenter C₀ C₁ ε n D ell  ≤  gapMeanConstant C₀ C₁ ε*gapRoot k*Real.log (2*n):=by
  obtain ⟨hA,hL,hm,hC⟩:=gapConcentration_parameter_bounds h₀ h₁ hε
  let A:=gapTruncA C₀ C₁ ε
  have hR:=gapRoot_pos D
  have hn':(2:ℝ) ≤ n:=by exact_mod_cast hn
  have hB:0 ≤ gapTailB C₀:=by unfold gapTailB gapTailConst;positivity
  have hT:gapRoot k ≤ A*n*gapRoot k:=by
    apply le_mul_of_one_le_left hR.le
    nlinarith [mul_nonneg (show 0 ≤ A-1 by linarith) (show 0 ≤ (n:ℝ)-1 by linarith)]
  constructor
  · exact gapTruncatedCenter_nonneg D ell hell₀ (hR.le.trans hT)
  · unfold actualGapCenter
    have H:=gapTruncatedCenter_bound h₀ D ell hell₀ hell hT
    have hlog:Real.log (A*n*gapRoot k/gapRoot k)=Real.log A+Real.log n:=by
      rw [mul_div_cancel_right₀ _ hR.ne',Real.log_mul (show A≠0 by linarith) (show (n:ℝ)≠0 by linarith)]
    rw [hlog] at H
    refine H.trans ?_
    have hl2:0 < Real.log 2:=Real.log_pos (by norm_num)
    have hlogn:Real.log (n:ℝ) ≤ Real.log (2*n):=
      Real.log_le_log (by linarith) (by linarith)
    have hlog2:Real.log 2 ≤ Real.log (2*(n:ℝ)):=
      Real.log_le_log (by norm_num) (by linarith)
    have hLA:0 ≤ Real.log A:=Real.log_nonneg hA
    have hh:1+Real.log A ≤ ((1+Real.log A)/Real.log 2)*Real.log (2*n):=by
      calc
        _=((1+Real.log A)/Real.log 2)*Real.log 2:=by field_simp [hl2.ne']
        _ ≤ _:=mul_le_mul_of_nonneg_left hlog2 (by positivity)
    unfold gapMeanConstant
    have hsum:1+(Real.log A+Real.log n) ≤ (1+(1+Real.log A)/Real.log 2)*Real.log (2*n):=by
      nlinarith [hh,hlogn]
    calc
      _ ≤ gapTailB C₀*gapRoot k*((1+(1+Real.log A)/Real.log 2)*Real.log (2*n)):=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _=gapTailB C₀*(1+(1+Real.log A)/Real.log 2)*gapRoot k*Real.log (2*n):=by ring

/-- Literal (7.3) for all admissible n, every number of independent
draws d ≤ C₁ n and arbitrary choices of the two true gap laws. Constants
are explicit and independent of k, n, d, choices, or probability space. -/
theorem actual_gap_concentration {C₀ C₁ ε:ℝ}
    (h₀:0 ≤ C₀)(h₁:0 ≤ C₁)(hε:0 < ε){n k:ℕ}(hn:2 ≤ n)
    (D:SmallRadialProjection k)(ell:FreeRankTwo→ℝ)(hell₀:∀g,0 ≤ ell g)
    (hell:∀g,ell g ≤ C₀*g.norm)(he:ell 1=0)
    {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (d:ℕ)(hd:(d:ℝ) ≤ C₁*n)(b:Fin d→Bool)(X:Fin d→Ω→FreeRankTwo)
    (hX:∀i,Measurable (X i))(hLaw:∀i,HasLaw (X i) (gapLaw D (b i)).toMeasure P)
    (hind:Pairwise (fun i j=>IndepFun (X i) (X j) P)):
    P.real {ω|gapConcentrationC C₀ C₁ ε*n*gapRoot k*(1+Real.log (2*n)/k)  < 
      |(∑i:Fin d,ell (X i ω))-(d:ℝ)*actualGapCenter C₀ C₁ ε n D ell|} ≤ ε:=by
  obtain ⟨hA,hL,hM,hC⟩:=gapConcentration_parameter_bounds h₀ h₁ hε
  let A:=gapTruncA C₀ C₁ ε
  let L:=gapDeviationL C₀ C₁ ε
  let R:=gapRoot k
  let T:=A*n*R
  let Δ:=L*n*R
  let B:=gapTailB C₀
  let u:=actualGapCenter C₀ C₁ ε n D ell
  have hR:0 < R:=gapRoot_pos D
  have hn':(2:ℝ) ≤ n:=by exact_mod_cast hn
  have hAp:0 < A:=by linarith
  have hLp:0 < L:=by linarith
  have hT:0 < T:=by dsimp [T];positivity
  have hΔ:0 < Δ:=by dsimp [Δ];positivity
  have hB:0 ≤ B:=by unfold B gapTailB gapTailConst;positivity
  have hB' : 0 ≤ C₁*B:=by positivity
  have hfirst:(d:ℝ)*B*R/T ≤ ε/2:=by
    apply (div_le_iff₀ hT).mpr
    have hAA:2*C₁*B/ε ≤ A:=by unfold A gapTruncA B;linarith
    have H:2*C₁*B ≤ A*ε:=(div_le_iff₀ hε).mp hAA
    calc
      _ ≤ C₁*n*B*R:=by gcongr
      _= (2*C₁*B)*(n*R)/2:=by ring
      _ ≤  (A*ε)*(n*R)/2:=div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right H (by positivity)) (by norm_num)
      _=_:=by unfold T;ring
  have hLsq:4*C₁*B*A/ε ≤ L^2:=by
    have hZ:0 ≤ 4*C₁*B*A/ε:=by positivity
    unfold L gapDeviationL
    change 4*C₁*B*A/ε ≤ (1+Real.sqrt (4*C₁*B*A/ε))^2
    nlinarith [Real.sq_sqrt hZ,Real.sqrt_nonneg (4*C₁*B*A/ε)]
  have hsecond:(d:ℝ)*2*B*R*T/Δ^2 ≤ ε/2:=by
    apply (div_le_iff₀ (sq_pos_of_pos hΔ)).mpr
    have H:4*C₁*B*A ≤ L^2*ε:=(div_le_iff₀ hε).mp hLsq
    calc
      _ ≤ (C₁*n)*2*B*R*T:=by gcongr
      _=(4*C₁*B*A)*(n*R)^2/2:=by unfold T;ring
      _ ≤ (L^2*ε)*(n*R)^2/2:=div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right H (sq_nonneg _)) (by norm_num)
      _=_:=by unfold Δ;ring
  obtain ⟨hu,hu'⟩:=actualGapCenter_bound h₀ h₁ hε hn D ell hell₀ hell
  have hk:(2:ℝ) ≤ k:=by exact_mod_cast D.k_ge
  have hlog:0 ≤ Real.log (2*(n:ℝ)):=Real.log_nonneg (by linarith)
  have hk1:0 < (k:ℝ)-1:=by linarith
  have hshift:(d:ℝ)*u/((k:ℝ)-1) ≤ 
      2*C₁*gapMeanConstant C₀ C₁ ε*(n*R)*(Real.log (2*n)/k):=by
    have hk' : 1/((k:ℝ)-1) ≤ 2/(k:ℝ):=(div_le_div_iff₀ hk1 D.k_pos).mpr (by linarith)
    calc
      _ ≤ (C₁*n)*(gapMeanConstant C₀ C₁ ε*R*Real.log (2*n))/((k:ℝ)-1):=
        div_le_div_of_nonneg_right (mul_le_mul hd hu' hu (by positivity)) hk1.le
      _=((C₁*n)*(gapMeanConstant C₀ C₁ ε*R*Real.log (2*n)))*(1/((k:ℝ)-1)):=by ring
      _ ≤ ((C₁*n)*(gapMeanConstant C₀ C₁ ε*R*Real.log (2*n)))*(2/(k:ℝ)):=
        mul_le_mul_of_nonneg_left hk' (by positivity)
      _=_:=by ring
  have hthreshold:Δ+(d:ℝ)*u/((k:ℝ)-1) ≤ 
      gapConcentrationC C₀ C₁ ε*n*R*(1+Real.log (2*n)/k):=by
    let z:=Real.log (2*(n:ℝ))/k
    have hz:0 ≤ z:=by dsimp [z];positivity
    calc
      _ ≤ L*n*R+2*C₁*gapMeanConstant C₀ C₁ ε*(n*R)*z:=add_le_add le_rfl hshift
      _=(L+2*C₁*gapMeanConstant C₀ C₁ ε*z)*(n*R):=by ring
      _ ≤ (gapConcentrationC C₀ C₁ ε*(1+z))*(n*R):=by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        unfold gapConcentrationC
        have hh:0 ≤ 2*C₁*gapMeanConstant C₀ C₁ ε:=by positivity
        nlinarith [mul_nonneg hh hz,mul_nonneg hM hz,mul_nonneg hLp.le hz]
      _=_:=by ring
  have H:=gapConcentration_finite h₀ D ell hell₀ hell he hT hΔ P d b X hX hLaw hind
  have hsub:{ω|gapConcentrationC C₀ C₁ ε*n*R*(1+Real.log (2*n)/k)  < 
      |(∑i:Fin d,ell (X i ω))-(d:ℝ)*u|}⊆
      {ω|Δ+(d:ℝ)*u/((k:ℝ)-1) < |(∑i:Fin d,ell (X i ω))-(d:ℝ)*u|}:=by
    intro ω hω
    exact hthreshold.trans_lt hω
  exact (measureReal_mono hsub).trans (H.trans ((add_le_add hfirst hsecond).trans_eq (by ring)))

end R587
