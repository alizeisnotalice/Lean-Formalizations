module
public import R545.ActualFejerBlockFamily
public import R545.ActualCountableGroupedMoment

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 8000000

def fejerSequenceWeight (n:ℕ):ℝ:=(63/64:ℝ)*(1/64:ℝ)^n
def fejerSequenceExponent (b:ℝ)(n:ℕ):ℝ:=b*(1-1/(n+2:ℝ))
def fejerSequenceExcess (n:ℕ):ℝ:=(64:ℝ)^((n+1)^2)

theorem fejerSequenceWeight_pos (n:ℕ):0<fejerSequenceWeight n:=by unfold fejerSequenceWeight;positivity
theorem fejerSequenceWeight_summable:Summable fejerSequenceWeight:=by
  unfold fejerSequenceWeight
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
theorem fejerSequenceWeight_sum:(∑'n,fejerSequenceWeight n)=1:=by
  unfold fejerSequenceWeight
  rw[tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem fejerSequenceWeight_tail (n:ℕ):
    (∑'j:ℕ,fejerSequenceWeight (j+n+1))=fejerSequenceWeight n/63:=by
  have h(j:ℕ):fejerSequenceWeight (j+n+1)=fejerSequenceWeight n*((1/64:ℝ)^j*(1/64:ℝ)):=by
    unfold fejerSequenceWeight
    rw[pow_succ,pow_add]
    ring
  simp_rw[h]
  rw[tsum_mul_left,tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

theorem actual_fejer_sequence {d:ℕ}(hd:0<d){α:ℝ}(hα:0<α)(hαd:α<(d:ℝ)/2):
    ∃C>0,∃X:ℕ→ActualFejerBlock d α C,
      (∀n:ℕ,(n+1:ℝ)≤(X n).N) ∧
      (∀n,fejerSequenceExcess n*(X n).radius^(fejerSequenceExponent (min ((d:ℝ)/2-α) 1) n)≤(X n).M) ∧
      ∀i j,i<j→∀t≥(X j).N,‖fourierMeasure (((X i).law).map (paraboloidMap (d:=d))) (graphAppend 0 t)‖≤
        fejerSequenceWeight j/32:=by
  obtain ⟨C,hC,H⟩:=actual_fejer_good_blocks hd hα hαd
  let b:=min ((d:ℝ)/2-α) 1
  have hb:0<b:=lt_min (by linarith) zero_lt_one
  let P (n:ℕ)(prev:Fin n→ActualFejerBlock d α C)(Y:ActualFejerBlock d α C):Prop:=
    (n+1:ℝ)≤Y.N ∧ fejerSequenceExcess n*Y.radius^(fejerSequenceExponent b n)≤Y.M ∧
    ∀i:Fin n,∀t≥Y.N,
      ‖fourierMeasure ((prev i).law.map (paraboloidMap (d:=d))) (graphAppend 0 t)‖≤fejerSequenceWeight n/32
  have h(n:ℕ)(prev:Fin n→ActualFejerBlock d α C):∃Y,P n prev Y:=by
    have hW:0<fejerSequenceWeight n/32:=by have h:=fejerSequenceWeight_pos n;positivity
    have hTail(i:Fin n):∃R:ℝ,∀t≥R,
        ‖fourierMeasure ((prev i).law.map (paraboloidMap (d:=d))) (graphAppend 0 t)‖≤fejerSequenceWeight n/32:=by
      have hT: Tendsto (fun s:ℝ=>‖fourierMeasure ((prev i).law.map (paraboloidMap (d:=d))) (graphAppend 0 s)‖) atTop (𝓝 0):=by
        simpa [ActualFejerBlock.law] using (prev i).tail.norm
      exact eventually_atTop.mp (hT.eventually (ge_mem_nhds hW))
    choose R hR using hTail
    let Rmax:ℝ:= (n+1:ℝ)+∑i:Fin n,max 0 (R i)
    have hRmax:1≤Rmax:=by
      dsimp[Rmax];have hh:0≤∑i:Fin n,max 0 (R i):=Finset.sum_nonneg fun i _=>le_max_left _ _
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hRmaxN:(n+1:ℝ)≤Rmax:=le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>le_max_left _ _)
    have hEach(i:Fin n):R i≤Rmax:= (le_max_right _ _).trans
      ((Finset.single_le_sum (fun i _=>le_max_left _ _) (Finset.mem_univ i)).trans
       (by dsimp[Rmax];linarith))
    have hβ:0<fejerSequenceExponent b n:=by
      unfold fejerSequenceExponent
      apply mul_pos hb
      have h:1< (n+2:ℝ):=by linarith
      linarith [(div_lt_iff₀ (by positivity : 0<(n+2:ℝ))).mpr (show (1:ℝ)<1*(n+2:ℝ) by linarith)]
    have hβlt:fejerSequenceExponent b n<b:=by
      unfold fejerSequenceExponent
      nlinarith [mul_pos hb (show 0<1/(n+2:ℝ) by positivity)]
    obtain ⟨Y,hYN,hYR⟩:=H (fejerSequenceExponent b n) hβ hβlt Rmax hRmax
      (fejerSequenceExcess n) (by unfold fejerSequenceExcess;positivity)
    exact ⟨Y,hRmaxN.trans hYN,hYR,fun i t ht=>hR i t ((hEach i).trans (hYN.trans ht))⟩
  obtain ⟨X,hX⟩:=actual_sequence_from_finite_history P h
  refine ⟨C,hC,X,fun n=>(hX n).1,fun n=>(hX n).2.1,fun i j hij t ht=>?_⟩
  exact (hX j).2.2 ⟨i,hij⟩ t ht

def actualFejerMixture {d:ℕ}{α C:ℝ}(X:ℕ→ActualFejerBlock d α C):Measure (EVec d):=
  countablePositiveSum fejerSequenceWeight (fun n=>(X n).law)

theorem actualFejerMixture_probability {d:ℕ}{α C:ℝ}(X:ℕ→ActualFejerBlock d α C):
    IsProbabilityMeasure (actualFejerMixture X):=by
  letI(n:ℕ):IsProbabilityMeasure (X n).law:=(X n).prob
  constructor
  rw[actualFejerMixture,countablePositiveSum,Measure.sum_apply _ MeasurableSet.univ]
  simp only[Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw[←ENNReal.ofReal_tsum_of_nonneg (fun n=>(fejerSequenceWeight_pos n).le) fejerSequenceWeight_summable,
    fejerSequenceWeight_sum,ENNReal.ofReal_one]

theorem actualFejerMixture_supported {d:ℕ}{α C:ℝ}(X:ℕ→ActualFejerBlock d α C):
    actualFejerMixture X (closedBall 0 2)ᶜ=0:=by
  rw[actualFejerMixture,countablePositiveSum,Measure.sum_apply _ measurableSet_closedBall.compl]
  simp only[Measure.smul_apply,smul_eq_mul]
  simp[ActualFejerBlock.law,normalFejerLaw_supported]

theorem actualFejerMixture_fourier {d:ℕ}{α C:ℝ}(X:ℕ→ActualFejerBlock d α C)(ξ:EVec d):
    fourierMeasure (actualFejerMixture X) ξ=∑'n,(fejerSequenceWeight n:ℂ)*fourierMeasure (X n).law ξ:=by
  letI:=actualFejerMixture_probability X
  have hI:=fourierPhase_integrable ξ (actualFejerMixture X)
  change Integrable _ (Measure.sum (fun n=>ENNReal.ofReal (fejerSequenceWeight n)•(X n).law)) at hI
  rw[actualFejerMixture,countablePositiveSum,fourierMeasure,charFun_apply,integral_sum_measure hI]
  apply tsum_congr
  intro n
  rw[integral_smul_measure,ENNReal.toReal_ofReal (fejerSequenceWeight_pos n).le]
  rfl

theorem actualFejerMixture_weighted_decay {d:ℕ}{α C:ℝ}(hC:0≤C)(X:ℕ→ActualFejerBlock d α C)(ξ:EVec d):
    (1+‖ξ‖)^α*‖fourierMeasure (actualFejerMixture X) ξ‖≤C:=by
  have hSummable:Summable (fun n=>‖(fejerSequenceWeight n:ℂ)*fourierMeasure (X n).law ξ‖):=by
    apply fejerSequenceWeight_summable.of_nonneg_of_le (fun n=>norm_nonneg _)
    intro n
    letI:IsProbabilityMeasure (X n).law:=(X n).prob
    rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (fejerSequenceWeight_pos n).le]
    exact mul_le_of_le_one_right (fejerSequenceWeight_pos n).le
      ((norm_charFun_le _).trans_eq (by simp[Measure.real,measure_univ]))
  rw[actualFejerMixture_fourier]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hSummable) (by positivity)).trans ?_
  rw[←tsum_mul_left]
  have hS:Summable (fun n=>(1+‖ξ‖)^α*‖(fejerSequenceWeight n:ℂ)*fourierMeasure (X n).law ξ‖):=
    hSummable.mul_left _
  have hBound (n:ℕ):(1+‖ξ‖)^α*‖(fejerSequenceWeight n:ℂ)*fourierMeasure (X n).law ξ‖≤fejerSequenceWeight n*C:=by
    rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (fejerSequenceWeight_pos n).le,
      show (1+‖ξ‖)^α*(fejerSequenceWeight n*‖fourierMeasure (X n).law ξ‖)=
        fejerSequenceWeight n*((1+‖ξ‖)^α*‖fourierMeasure (X n).law ξ‖) by ring]
    exact mul_le_mul_of_nonneg_left ((X n).base ξ) (fejerSequenceWeight_pos n).le
  exact (hS.tsum_le_tsum hBound (fejerSequenceWeight_summable.mul_right C)).trans_eq
    (by rw[tsum_mul_right,fejerSequenceWeight_sum,one_mul])

end
end R545.Actual
