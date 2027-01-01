module
public import R587.PublicPaperVocabulary
public import R587.ActualGapTruncatedMoments
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
@[expose] public section
noncomputable section
namespace R587
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
variable {k:ℕ}

-- R587.gapTailB is defined in the literal public mathematical vocabulary.

def gapTruncatedCenter (D:SmallRadialProjection k)(ell:FreeRankTwo→ℝ)(T:ℝ):ℝ:=
  ∫g,truncLength ell T g ∂(gapLaw D false).toMeasure

theorem gapTruncatedCenter_nonneg (D:SmallRadialProjection k)(ell:FreeRankTwo→ℝ)
    (hn:∀g,0 ≤ ell g){T:ℝ}(hT:0 ≤ T):0 ≤ gapTruncatedCenter D ell T:=by
  unfold gapTruncatedCenter
  exact integral_nonneg (fun g=>(truncLength_range hn hT g).1)

theorem gapTruncatedCenter_bound {C₀:ℝ}(hC₀:0 ≤ C₀)(D:SmallRadialProjection k)
    (ell:FreeRankTwo→ℝ)(hn:∀g,0 ≤ ell g)(hell:∀g,ell g ≤ C₀*g.norm)
    {T:ℝ}(hT:gapRoot k ≤ T):
    gapTruncatedCenter D ell T ≤ gapTailB C₀*gapRoot k*(1+Real.log (T/gapRoot k)):=by
  have hB:0 ≤ gapTailB C₀:=by unfold gapTailB gapTailConst;positivity
  apply truncated_first_moment (gapLaw D false).toMeasure ell (show Measurable ell from fun _ _=>trivial) hn hB (gapRoot_pos D) hT
  intro t ht
  exact actual_gap_single_tail hC₀ D ell hell t ht false

theorem gapTruncatedSecond_bound {C₀:ℝ}(hC₀:0 ≤ C₀)(D:SmallRadialProjection k)
    (ell:FreeRankTwo→ℝ)(hn:∀g,0 ≤ ell g)(hell:∀g,ell g ≤ C₀*g.norm)
    {T:ℝ}(hT:0  <  T)(b:Bool):
    (∫g,(truncLength ell T g)^2 ∂(gapLaw D b).toMeasure) ≤ 2*gapTailB C₀*gapRoot k*T:=by
  have hB:0 ≤ gapTailB C₀:=by unfold gapTailB gapTailConst;positivity
  apply truncated_second_moment (gapLaw D b).toMeasure ell (show Measurable ell from fun _ _=>trivial) hn hB (gapRoot_pos D) hT
  intro t ht
  exact actual_gap_single_tail hC₀ D ell hell t ht b

theorem gapTruncatedMean_shift (D:SmallRadialProjection k)(ell:FreeRankTwo→ℝ)
    (hn:∀g,0 ≤ ell g)(he:ell 1=0){T:ℝ}(hT:0 ≤ T)(b:Bool):
    let u:=gapTruncatedCenter D ell T
    let m:=∫g,truncLength ell T g ∂(gapLaw D b).toMeasure
    0 ≤ m-u ∧ m-u ≤ u/((k:ℝ)-1):=by
  dsimp only
  have hu:=gapTruncatedCenter_nonneg D ell hn hT
  have hk:(2:ℝ) ≤ k:=by exact_mod_cast D.k_ge
  cases b
  · change 0 ≤ gapTruncatedCenter D ell T-gapTruncatedCenter D ell T ∧ gapTruncatedCenter D ell T-gapTruncatedCenter D ell T ≤ gapTruncatedCenter D ell T/((k:ℝ)-1)
    rw [sub_self]
    exact ⟨le_rfl,div_nonneg hu (by linarith)⟩
  · rw [gapLaw_centered_expectation D (truncLength ell T)
      (by simp [truncLength,he,hT])
      (truncLength_integrable _ (show Measurable ell from fun _ _=>trivial) hn hT)
      (truncLength_integrable _ (show Measurable ell from fun _ _=>trivial) hn hT)]
    change 0 ≤ gapTruncatedCenter D ell T/(1-1/(k:ℝ))-gapTruncatedCenter D ell T ∧
      gapTruncatedCenter D ell T/(1-1/(k:ℝ))-gapTruncatedCenter D ell T ≤ _
    have hx:gapTruncatedCenter D ell T/(1-1/(k:ℝ))-gapTruncatedCenter D ell T=
        gapTruncatedCenter D ell T/((k:ℝ)-1):=by
      field_simp [D.k_pos.ne', (gapCenteredNormalizer_pos D).ne',show (k:ℝ)-1≠0 by linarith]
      ring
    rw [hx]
    exact ⟨div_nonneg hu (by linarith),le_rfl⟩

variable {Ω:Type*}[MeasurableSpace Ω]

/-- Actual finite independent product receiver, with an arbitrary
assignment of the two gap laws. The original common center is used,
and the shift accounts for every possible choice sequence. -/
theorem gapConcentration_finite {C₀:ℝ}(hC₀:0 ≤ C₀)(D:SmallRadialProjection k)
    (ell:FreeRankTwo→ℝ)(hn:∀g,0 ≤ ell g)(hell:∀g,ell g ≤ C₀*g.norm)(he:ell 1=0)
    {T Δ:ℝ}(hT:0  <  T)(hΔ:0  <  Δ)
    (P:Measure Ω)[IsProbabilityMeasure P](d:ℕ)(b:Fin d→Bool)(X:Fin d→Ω→FreeRankTwo)
    (hX:∀i,Measurable (X i))(hLaw:∀i,HasLaw (X i) (gapLaw D (b i)).toMeasure P)
    (hind:Pairwise (fun i j=>IndepFun (X i) (X j) P)):
    P.real {ω|Δ+(d:ℝ)*gapTruncatedCenter D ell T/((k:ℝ)-1)  < 
       |(∑i:Fin d,ell (X i ω))-(d:ℝ)*gapTruncatedCenter D ell T|} ≤ 
      (d:ℝ)*gapTailB C₀*gapRoot k/T+
        (d:ℝ)*2*gapTailB C₀*gapRoot k*T/Δ^2:=by
  let u:=gapTruncatedCenter D ell T
  let Y:Fin d→Ω→ℝ:=fun i ω=>truncLength ell T (X i ω)
  let S:Ω→ℝ:=∑i:Fin d,Y i
  let m:=∫ω,S ω ∂P
  have hY:∀i,Measurable (Y i):=fun i=>(truncLength_measurable (show Measurable ell from fun _ _=>trivial) T).comp (hX i)
  have hr:∀i ω,Y i ω∈Icc 0 T:=fun i ω=>truncLength_range hn hT.le (X i ω)
  have hp:∀i,MemLp (Y i) 2 P:=fun i=>memLp_of_bounded (Eventually.of_forall (hr i)) (hY i).aestronglyMeasurable 2
  have hI:∀i,Integrable (Y i) P:=fun i=>(hp i).integrable (by norm_num)
  have hiS:MemLp S 2 P:=by
    unfold S
    exact memLp_finsetSum' _ (fun i hi=>hp i)
  have hvar:variance S P ≤ (d:ℝ)*2*gapTailB C₀*gapRoot k*T:=by
    unfold S
    rw [IndepFun.variance_sum (fun i _=>hp i)]
    · calc
        _ ≤ ∑i:Fin d,2*gapTailB C₀*gapRoot k*T:=by
          apply Finset.sum_le_sum
          intro i hi
          have h:=variance_le_expectation_sq (hp i).aestronglyMeasurable
          change variance (Y i) P ≤ ∫ω,(Y i ω)^2 ∂P at h
          have H: (∫ ω,(Y i ω)^2 ∂P)=
              ∫g,(truncLength ell T g)^2 ∂(gapLaw D (b i)).toMeasure:=by
            exact (hLaw i).integral_comp ((truncLength_measurable (show Measurable ell from fun _ _=>trivial) T).pow_const 2).aestronglyMeasurable
          rw [H] at h
          exact h.trans (gapTruncatedSecond_bound hC₀ D ell hn hell hT (b i))
        _=_:=by simp [nsmul_eq_mul];ring
    · intro i _ j _ hij
      exact (hind hij).comp (truncLength_measurable (show Measurable ell from fun _ _=>trivial) T) (truncLength_measurable (show Measurable ell from fun _ _=>trivial) T)
  have hshift:0 ≤ m-(d:ℝ)*u ∧ m-(d:ℝ)*u ≤ (d:ℝ)*u/((k:ℝ)-1):=by
    have hmean:∀i,(∫ω,Y i ω ∂P)=∫g,truncLength ell T g ∂(gapLaw D (b i)).toMeasure:=
      fun i=>(hLaw i).integral_comp (truncLength_measurable (show Measurable ell from fun _ _=>trivial) T).aestronglyMeasurable
    have heq:m-(d:ℝ)*u=∑ i:Fin d,((∫ω,Y i ω ∂P)-u):=by
      unfold m S
      simp only [Finset.sum_apply]
      rw [integral_finsetSum _ (fun i _=>hI i),Finset.sum_sub_distrib,Finset.sum_const]
      simp [nsmul_eq_mul]
    rw [heq]
    constructor
    · apply Finset.sum_nonneg
      intro i hi
      rw [hmean]
      exact (gapTruncatedMean_shift D ell hn he hT.le (b i)).1
    · calc
        _ ≤ ∑i:Fin d,u/((k:ℝ)-1):=by
          apply Finset.sum_le_sum
          intro i hi
          rw [hmean]
          exact (gapTruncatedMean_shift D ell hn he hT.le (b i)).2
        _=_:=by simp [nsmul_eq_mul];ring
  let E:=⋃i:Fin d,{ω|T  <  ell (X i ω)}
  let F:={ω:Ω|Δ  ≤  |S ω-m|}
  have hE:P.real E ≤ (d:ℝ)*gapTailB C₀*gapRoot k/T:=by
    calc
      _ ≤ ∑i:Fin d,P.real {ω|T  <  ell (X i ω)}:=measureReal_iUnion_fintype_le _
      _ ≤ ∑i:Fin d,gapTailB C₀*gapRoot k/T:=by
        apply Finset.sum_le_sum
        intro i hi
        rw [(hLaw i).measureReal_eq (show MeasurableSet {g:FreeRankTwo|T  <  ell g} from trivial)]
        have H:=actual_gap_single_tail hC₀ D ell hell T hT (b i)
        exact H.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) (show 0 ≤ gapTailB C₀ by unfold gapTailB gapTailConst;positivity)).trans_eq (by ring))
      _=_:=by simp [nsmul_eq_mul];ring
  have hF:P.real F ≤ (d:ℝ)*2*gapTailB C₀*gapRoot k*T/Δ^2:=by
    have H:=meas_ge_le_variance_div_sq hiS hΔ
    have htop:ENNReal.ofReal (variance S P/Δ^2)≠⊤:=ENNReal.ofReal_ne_top
    have H':P.real F ≤ variance S P/Δ^2:=by
      unfold F m
      exact (ENNReal.toReal_mono htop H).trans_eq (ENNReal.toReal_ofReal (by positivity [variance_nonneg S P]))
    exact H'.trans (div_le_div_of_nonneg_right hvar (sq_nonneg _))
  have hsub:{ω|Δ+(d:ℝ)*u/((k:ℝ)-1) < |(∑i:Fin d,ell (X i ω))-(d:ℝ)*u|}⊆E∪F:=by
    intro ω hω
    by_contra! h
    have hnE:ω∉E:=fun H=>h (Or.inl H)
    have hnF:ω∉F:=fun H=>h (Or.inr H)
    have hsame: ∑i:Fin d,ell (X i ω)=S ω:=by
      unfold S
      simp only [Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro i hi
      have hh:ell (X i ω)  ≤  T :=by
        by_contra! hbad
        exact hnE (mem_iUnion.mpr ⟨i,hbad⟩)
      simp [Y,truncLength,min_eq_left hh]
    change Δ+(d:ℝ)*u/((k:ℝ)-1) < |(∑i:Fin d,ell (X i ω))-(d:ℝ)*u| at hω
    rw [hsame] at hω
    have htri:=abs_sub_le (S ω) m ((d:ℝ)*u)
    rw [abs_of_nonneg hshift.1] at htri
    have hnF':|S ω-m| < Δ:=lt_of_not_ge hnF
    change Δ+(d:ℝ)*u/((k:ℝ)-1) < |S ω-(d:ℝ)*u| at hω
    linarith [hshift.2]
  exact (measureReal_mono hsub).trans ((measureReal_union_le E F).trans (add_le_add hE hF))

end R587
