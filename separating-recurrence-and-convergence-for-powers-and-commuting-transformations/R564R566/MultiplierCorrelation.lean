module
public import R564R566.ComplexCondition
public import R564R566.UniformMultiplier
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset MeasureTheory Set
namespace PTZ.R564R566

variable {p:ℕ} [Fact p.Prime] {X E α Ω:Type*} [AddCommGroup X] [Fintype E] [Fintype α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]

def actionMeasurableEquiv {G:Type*} [AddCommGroup G] (V:ProbabilityAction G Ω μ) (g:G) : Ω≃ᵐΩ where
  toFun:=V.shift g
  invFun:=V.shift (-g)
  left_inv x:=by rw [←V.shift_add,neg_add_cancel,V.shift_zero]
  right_inv x:=by rw [←V.shift_add,add_neg_cancel,V.shift_zero]
  measurable_toFun:=(V.preserving _).measurable
  measurable_invFun:=(V.preserving _).measurable

theorem action_integral_shift {G:Type*} [AddCommGroup G] (V:ProbabilityAction G Ω μ) (g:G) (F:Ω→ℂ) :
    (∫x,F (V.shift g x) ∂μ)=∫x,F x ∂μ :=
  (V.preserving g).integral_comp' (f:=actionMeasurableEquiv V g) F

def multiScale {r:ℕ} (t:Fin r→ℤ) : (Fin r→X)→+(Fin r→X) where
  toFun v:=fun j=>t j • v j
  map_zero' := by funext j; simp
  map_add' x y := by funext j; simp [smul_add]

def multiLabel {r:ℕ} (lab:E→ZMod p) (t:Fin r→ℤ) (e:Fin r→E) : ZMod p := ∑j,(t j:ZMod p)*lab (e j)

def powerPoint (V:ProbabilityAction ℤ Ω μ) (a:α→ℤ) (f:α→Ω→ℂ) (n:ℤ) (x:Ω) : ℂ :=
  ∏ i,f i (V.shift (a i*n) x)

def powerCorrelation (V:ProbabilityAction ℤ Ω μ) (a:α→ℤ) (f:α→Ω→ℂ) (n:ℤ) : ℂ :=
  ∫x,powerPoint V a f n x ∂μ

omit [DecidableEq α] [Nonempty α] in
theorem powerPoint_measurable (V:ProbabilityAction ℤ Ω μ) (a:α→ℤ) (f:α→Ω→ℂ) (hf:∀i,Measurable (f i)) (n:ℤ) :
    Measurable (powerPoint V a f n) := by
  unfold powerPoint
  exact Finset.measurable_prod _ (fun i hi=>(hf i).comp (V.preserving _).measurable)

omit [DecidableEq α] [Nonempty α] in
theorem powerPoint_norm (V:ProbabilityAction ℤ Ω μ) (a:α→ℤ) (f:α→Ω→ℂ) (hf:∀i x,‖f i x‖≤1) (n:ℤ) (x:Ω) :
    ‖powerPoint V a f n x‖≤1 := by
  rw [powerPoint,norm_prod]
  exact Finset.prod_le_one₀ (fun i hi=>norm_nonneg _) (fun i hi=>hf _ _)

omit [DecidableEq α] [Nonempty α] in
theorem powerPoint_integrable (V:ProbabilityAction ℤ Ω μ) (a:α→ℤ) (f:α→Ω→ℂ)
    (hf:∀i,Measurable (f i)) (hb:∀i x,‖f i x‖≤1) (n:ℤ) : Integrable (powerPoint V a f n) μ := by
  exact Integrable.of_bound (powerPoint_measurable V a f hf n).aestronglyMeasurable 1 (ae_of_all μ (powerPoint_norm V a f hb n))

omit [DecidableEq α] [Nonempty α] in
theorem powerCorrelation_norm (V:ProbabilityAction ℤ Ω μ) (a:α→ℤ) (f:α→Ω→ℂ) (hf:∀i x,‖f i x‖≤1) (n:ℤ) :
    ‖powerCorrelation V a f n‖≤1 := by
  simpa only [powerCorrelation,Measure.real,measure_univ,ENNReal.toReal_one,mul_one] using
    (norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all μ (powerPoint_norm V a f hf n)))

theorem multiplier_column_exponent {r:ℕ} (a:α→ℤ) (base step:E→X) (t:Fin r→ℤ) (e:Fin r→E)
    (φ:(Fin r→X)→+ℤ) (c:ℤ) (i:α) :
    a i*c+φ (multiScale t (fun j=>finiteTableColumns a base step (e j) i)) =
    a i*(c+φ (multiScale t (tableStepVec step e)))+φ (multiScale t (tableBaseVec base e)) := by
  rw [tableColumnVec_eq,map_add,map_zsmul,map_add,map_zsmul,zsmul_eq_mul]
  norm_cast
  ring

theorem multiplied_table_correlation {r:ℕ} (V:ProbabilityAction ℤ Ω μ) (a:α→ℤ) (f:α→Ω→ℂ)
    (hf:∀i,Measurable (f i)) (hb:∀i x,‖f i x‖≤1) (base step:E→X) (w:PMF E)
    (lab:E→ZMod p) (t:Fin r→ℤ) (φ:(Fin r→X)→+ℤ) (c:ℤ) (lam:ZMod p) :
    labelBiasC (rowPi w r) (multiLabel lab t) (fun e=>powerCorrelation V a f (c+φ (multiScale t (tableStepVec step e)))) lam =
      ∫x,tableTensor w (finiteTableRow a base step) lab (fun j=>lam*(t j:ZMod p))
        (fun i v=>f i (V.shift (a i*c+φ (multiScale t (fun j=>(v j).val))) x)) ∂μ := by
  classical
  unfold tableTensor labelBiasC pmfExpectC rowPi multiLabel
  simp_rw [Cslib.Probability.PMF.pi_apply,ENNReal.toReal_prod,Finset.mul_sum,stdChar_finset_sum]
  simp only [finiteTableRow]
  simp_rw [multiplier_column_exponent,V.shift_add]
  let K : (Fin r→E)→ℂ := fun e=>((∏j,(w (e j)).toReal:ℝ):ℂ)*(∏j,ZMod.stdAddChar (lam*(t j:ZMod p)*lab (e j)))
  have hInt : ∀e:Fin r→E,Integrable (fun x=>K e*powerPoint V a f (c+φ (multiScale t (tableStepVec step e)))
      (V.shift (φ (multiScale t (tableBaseVec base e))) x)) μ := by
    intro e
    have hM := (powerPoint_measurable V a f hf (c+φ (multiScale t (tableStepVec step e)))).comp (V.preserving (φ (multiScale t (tableBaseVec base e)))).measurable
    have hI := Integrable.of_bound (μ:=μ) hM.aestronglyMeasurable 1 (ae_of_all μ (fun x=>powerPoint_norm V a f hb _ _))
    exact hI.const_mul _
  simp_rw [←mul_assoc]
  change (∑ e:Fin r→E,K e*powerCorrelation V a f (c+φ (multiScale t (tableStepVec step e)))) =
    ∫ x,∑ e:Fin r→E,K e*powerPoint V a f (c+φ (multiScale t (tableStepVec step e))) (V.shift (φ (multiScale t (tableBaseVec base e))) x) ∂μ
  rw [integral_finsetSum _ (fun e he=>hInt e)]
  apply sum_congr rfl; intro e he
  rw [integral_const_mul,action_integral_shift]
  unfold K powerCorrelation
  ring

end PTZ.R564R566
