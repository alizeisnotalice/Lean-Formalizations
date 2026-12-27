module

public import R256.ActualBinaryPathLux
public import R256.ActualGoodLambdaMoment
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import R256.ActualBinaryMeasure
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! ## R256.ActualBinaryScale -/

@[expose] public section

/-! Actual spatial scaling of the finite symmetric martingale, its
squared energy, and genuine discrete Luxemburg variation; use the
proved continuous unit window moment to bound a finite subtree with
a prescribed total energy budget. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem binaryStep_smul (c:ℝ) (v:H) (b:Bool) :
    binaryStep (c•v) b=c•binaryStep v b := by cases b <;> simp [binaryStep]

theorem binaryWalk_smul (c:ℝ) (v:List Bool→H) (w p:List Bool) (x:H) :
    binaryWalk (fun a=>c•v a) w (c•x) p=c•binaryWalk v w x p := by
  induction p generalizing w x with
  |nil => rfl
  |cons b p ih =>
    simp only [binaryWalk,binaryStep_smul,←smul_add]
    exact ih _ _

theorem binaryEnergy_smul (c:ℝ) (hc:0≤c) (v:List Bool→H) (w p:List Bool) :
    binaryEnergy (fun a=>c•v a) w p=c^2*binaryEnergy v w p := by
  induction p generalizing w with
  |nil => simp [binaryEnergy]
  |cons b p ih =>
    simp only [binaryEnergy,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc,ih,mul_pow]
    ring

theorem binaryPath_smul (c:ℝ) (v:List Bool→H) (w p:List Bool) (k:ℕ) :
    binaryPath (fun a=>c•v a) w p k=c•binaryPath v w p k := by
  simpa only [binaryPath,smul_zero] using binaryWalk_smul c v w (p.take k) 0

theorem actual_discreteLux_smul_le (c:ℝ) (hc:0<c) (m:ℕ→H) (N:ℕ) :
    discreteIntervalLux orliczPsi (fun k=>c•m k) 0 N≤
      ENNReal.ofReal c*discreteIntervalLux orliczPsi m 0 N := by
  let V:=discreteIntervalLux orliczPsi m 0 N
  have hV : V≠⊤ := ((discreteIntervalLux_le_totalVariation m N).trans_lt ENNReal.ofReal_lt_top).ne
  change _≤ENNReal.ofReal c*V
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let t := c*V.toReal+(ε:ℝ)
  have ht : 0<t := by dsimp [t]; positivity
  have hVT : V<ENNReal.ofReal (t/c) := by
    rw [←ENNReal.ofReal_toReal hV]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0<t/c)).mpr
    apply (lt_div_iff₀ hc).mpr
    dsimp [t]
    linarith [show 0<(ε:ℝ) by exact_mod_cast hε]
  have he : ENNReal.ofReal t=ENNReal.ofReal c*V+ε := by
    dsimp [t]
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hc.le,ENNReal.ofReal_toReal hV,ENNReal.ofReal_coe_nnreal]
  rw [←he]
  apply discreteIntervalLux_le_of_modular _ _ ht
  intro n π hπ hI
  have H:=discreteIntervalLux_mono_modular actual_psi_monotone (by simp) m
    (show 0<t/c by positivity) π hπ.monotone hI hVT
  have heq : modular orliczPsi (fun k=>c•m k) π t=modular orliczPsi m π (t/c) := by
    unfold modular increment
    apply Finset.sum_congr rfl
    intro i hi
    simp only [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc.le]
    congr 1
    field_simp [hc.ne',ht.ne'] <;> ring
  rwa [heq]

theorem binaryVariation_smul_le (c:ℝ) (hc:0<c) (v:List Bool→H) (w p:List Bool) :
    binaryVariation (fun a=>c•v a) w p≤ENNReal.ofReal c*binaryVariation v w p := by
  unfold binaryVariation
  rw [funext (binaryPath_smul c v w p)]
  exact actual_discreteLux_smul_le c hc _ _

def binaryWindowD : ℝ :=
  (actualWindowSecondMomentBound (2*Real.exp 1) (1/64)).toReal

theorem binaryWindowD_nonneg : 0≤binaryWindowD := ENNReal.toReal_nonneg

theorem binaryWindowD_eq : ENNReal.ofReal binaryWindowD=
    actualWindowSecondMomentBound (2*Real.exp 1) (1/64) :=
  ENNReal.ofReal_toReal (actualWindowSecondMomentBound_finite _ _ (by positivity))

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_binary_energy_variation_tail (n:ℕ) (v:List Bool→H) (w:List Bool)
    {B r:ℝ} (hB:0<B) (hr:0<r) :
    binaryProbability n (fun p=>binaryEnergy v w p≤B ∧
        ENNReal.ofReal r<binaryVariation v w p)≤binaryWindowD*B/r^2 := by
  let s:=Real.sqrt B
  have hs : 0<s := Real.sqrt_pos.mpr hB
  have hs2 : s^2=B := Real.sq_sqrt hB.le
  let v' := fun a=>s⁻¹•v a
  have hvec : (fun a=>s•v' a)=v := by
    funext a
    simp [v',smul_smul,hs.ne']
  let U := fun p:BinaryLeaf n=>continuousLux orliczPsi (binaryInterp v' w p.val)
  let b := ENNReal.ofReal (r/s)
  have hb : 0<b := ENNReal.ofReal_pos.mpr (by positivity)
  have hbf : b≠⊤ := ENNReal.ofReal_ne_top
  have hUm : Measurable U := fun _ _=>MeasurableSpace.measurableSet_top
  have hUI : (∫⁻ p,U p^2 ∂binaryLeafMeasure n)≤ENNReal.ofReal binaryWindowD := by
    rw [binaryWindowD_eq]
    exact actual_binary_unit_window_L2 n v' w
  have hinc : ∀ p:BinaryLeaf n,binaryEnergy v w p.val≤B ∧
        ENNReal.ofReal r<binaryVariation v w p.val→b^2≤U p^2 := by
    intro p hp
    have hclock : binaryEnergy v' w p.val≤1 := by
      dsimp [v']
      rw [binaryEnergy_smul _ (by positivity),inv_pow]
      have H := mul_le_mul_of_nonneg_left hp.1 (show 0≤(s^2)⁻¹ by positivity)
      rw [←hs2,inv_mul_cancel₀ (pow_ne_zero _ hs.ne')] at H
      exact H
    have hV := binaryVariation_smul_le s hs v' w p.val
    rw [hvec] at hV
    have HV := hV.trans (mul_le_mul_right (binaryVariation_le_continuous_unit v' w p.val hclock) _)
    apply pow_le_pow_left' _ 2
    by_contra! hbad
    have H' := HV.trans (mul_le_mul_right hbad.le (ENNReal.ofReal s))
    change binaryVariation v w p.val≤ENNReal.ofReal s*ENNReal.ofReal (r/s) at H'
    rw [←ENNReal.ofReal_mul hs.le,show s*(r/s)=r by field_simp [hs.ne']] at H'
    exact (not_lt_of_ge H') hp.2
  have H :
      binaryLeafMeasure n {p | binaryEnergy v w p.val≤B ∧
        ENNReal.ofReal r<binaryVariation v w p.val}≤ENNReal.ofReal (binaryWindowD*B/r^2) := by
    apply (measure_mono (t:={p:BinaryLeaf n|b^2≤U p^2}) (fun p hp=>show b^2≤U p^2 from hinc p hp)).trans
    apply (meas_ge_le_lintegral_div (hUm.pow_const (2:ℕ)).aemeasurable
      (pow_ne_zero _ hb.ne') (ENNReal.pow_ne_top hbf)).trans
    apply (ENNReal.div_le_div_right hUI (b^2)).trans
    dsimp [b]
    rw [←ENNReal.ofReal_pow (by positivity : 0≤r/s),
      ←ENNReal.ofReal_div_of_pos (by positivity : 0<(r/s)^2)]
    apply ENNReal.ofReal_le_ofReal
    have he : binaryWindowD/(r/s)^2=binaryWindowD*B/r^2 := by
      rw [←hs2]
      field_simp [hs.ne',hr.ne'] <;> ring
    exact he.le
  rw [binaryLeafMeasure_event n (fun p=>binaryEnergy v w p≤B ∧ ENNReal.ofReal r<binaryVariation v w p)] at H
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (mul_nonneg binaryWindowD_nonneg hB.le) (sq_nonneg r))).mp H

end
end R256.Actual

end

/-! ## R256.ActualBinaryGoodLambda -/

@[expose] public section

/-! First-crossing good-lambda on a genuine finite binary prefix tree.
The only probabilistic ingredient is the proved capped-energy subtree
estimate, not a continuous stopping-time embedding or DDS. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

theorem binaryProbability_first_crossing (P E:List Bool→Prop) {e:ℝ}
    (he:0≤e)
    (hEnd:∀ a,E a→P a)
    (hPersist:∀ a b,P a→P (a++b))
    (hLocal:∀ a (b:Bool) m,¬P a→P (a++[b])→
      binaryProbability m (fun p=>E ((a++[b])++p))≤e)
    (n:ℕ) (w:List Bool) (hw:¬P w) :
    binaryProbability n (fun p=>E (w++p))≤e*binaryProbability n (fun p=>P (w++p)) := by
  induction n generalizing w with
  |zero =>
    have hE : ¬E w := fun h=>hw (hEnd _ h)
    simp [binaryProbability,binaryAverage,hw,hE]
  |succ n ih =>
    rw [binaryProbability_succ,binaryProbability_succ]
    have H (b:Bool) : binaryProbability n (fun p=>E (w++b::p))≤
        e*binaryProbability n (fun p=>P (w++b::p)) := by
      have hEq : ∀ p : List Bool,w++b::p=(w++[b])++p := by simp [List.append_assoc]
      by_cases hp:P (w++[b])
      · have h1 : binaryProbability n (fun p=>P (w++b::p))=1 := by
          rw [binaryProbability_congr n _ (fun _=>True)
            (fun p _=>iff_true_intro (hEq p ▸ hPersist _ p hp))]
          simp [binaryProbability_const]
        rw [h1,mul_one]
        have h2 : binaryProbability n (fun p=>E (w++b::p))=
            binaryProbability n (fun p=>E ((w++[b])++p)) :=
          binaryProbability_congr n _ _ (fun p hp=>by rw [hEq p])
        rw [h2]
        exact hLocal w b n hw hp
      · have h := ih (w++[b]) hp
        simpa only [List.append_assoc,List.singleton_append] using h
    calc
      _≤(e*binaryProbability n (fun p=>P (w++false::p))+
        e*binaryProbability n (fun p=>P (w++true::p)))/2 := by linarith [H false,H true]
      _=_ := by ring

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem binaryVariation_crossing_local (v:List Bool→H) (w a:List Bool) (b:Bool)
    {ell δ:ℝ} (hell:0<ell) (hδ:0<δ) (hδ2:δ≤1/2)
    (hn:¬ENNReal.ofReal ell<binaryVariation v w a)
    (m:ℕ) :
    binaryProbability m (fun p=>binaryEnergy v w ((a++[b])++p)≤(δ*ell)^2 ∧
      ENNReal.ofReal (2*ell)<binaryVariation v w ((a++[b])++p))≤4*binaryWindowD*δ^2 := by
  let z:=(a++[b])
  let B:=(δ*ell)^2
  have hB : 0<B := by dsimp [B]; positivity
  have hsub : ∀ p:List Bool,binaryEnergy v w (z++p)≤B ∧
      ENNReal.ofReal (2*ell)<binaryVariation v w (z++p) →
      binaryEnergy v (w++z) p≤B ∧ ENNReal.ofReal (ell/2)<binaryVariation v (w++z) p := by
    intro p hp
    have he := hp.1
    rw [binaryEnergy_append] at he
    have htail : binaryEnergy v (w++z) p≤B := by linarith [binaryEnergy_nonneg v w z]
    have hpre : binaryEnergy v w z≤B := by linarith [binaryEnergy_nonneg v (w++z) p]
    have hstep : ‖v (w++a)‖^2≤B := by
      dsimp [z] at hpre
      rw [binaryEnergy_append] at hpre
      simp only [binaryEnergy,add_zero] at hpre
      linarith [binaryEnergy_nonneg v w a]
    have hj : ‖v (w++a)‖≤δ*ell := by
      rw [←Real.sqrt_sq (norm_nonneg _),←Real.sqrt_sq (by positivity : 0≤δ*ell)]
      exact Real.sqrt_le_sqrt hstep
    have hVz : binaryVariation v w z≤ENNReal.ofReal ell+ENNReal.ofReal (δ*ell) :=
      (binaryVariation_append_le v w a [b]).trans (add_le_add (le_of_not_gt hn)
        ((binaryVariation_single_le v (w++a) b).trans (ENNReal.ofReal_le_ofReal hj)))
    refine ⟨htail,?_⟩
    by_contra! ht
    have H := (binaryVariation_append_le v w z p).trans (add_le_add hVz ht)
    rw [←ENNReal.ofReal_add hell.le (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)] at H
    have H' := H.trans (ENNReal.ofReal_le_ofReal (show ell+δ*ell+ell/2≤2*ell by nlinarith [mul_le_mul_of_nonneg_right hδ2 hell.le]))
    exact (not_lt_of_ge H') hp.2
  apply (binaryProbability_mono m _ _ (fun p hp h=>hsub p h)).trans
  have H := actual_binary_energy_variation_tail m v (w++z) (B:=B) (r:=ell/2) hB (by positivity)
  convert H using 1
  dsimp [B]
  field_simp [hell.ne'] <;> ring

theorem actual_binary_goodLambda_probability (n:ℕ) (v:List Bool→H) (w:List Bool)
    {ell δ:ℝ} (hell:0<ell) (hδ:0<δ) (hδ2:δ≤1/2) :
    binaryProbability n (fun p=>binaryEnergy v w p≤(δ*ell)^2 ∧
        ENNReal.ofReal (2*ell)<binaryVariation v w p)≤
      (4*binaryWindowD*δ^2)*binaryProbability n (fun p=>ENNReal.ofReal ell<binaryVariation v w p) := by
  have hD:=binaryWindowD_nonneg
  let P:=fun p:List Bool=>ENNReal.ofReal ell<binaryVariation v w p
  let E:=fun p:List Bool=>binaryEnergy v w p≤(δ*ell)^2 ∧ ENNReal.ofReal (2*ell)<binaryVariation v w p
  have h := binaryProbability_first_crossing P E (e:=4*binaryWindowD*δ^2)
    (by positivity) (fun p hp=>(ENNReal.ofReal_le_ofReal (by linarith : ell≤2*ell)).trans_lt hp.2)
    (fun a b h=>h.trans_le (binaryVariation_prefix_mono v w a b))
    (fun a b m hn hp=>binaryVariation_crossing_local v w a b hell hδ hδ2 hn m)
    n [] (by simp [P,binaryVariation_empty])
  simpa only [List.nil_append,P,E] using h

theorem actual_binary_goodLambda_distribution (n:ℕ) (v:List Bool→H) (w:List Bool)
    {ell δ:ℝ} (hell:0<ell) (hδ:0<δ) (hδ2:δ≤1/2) :
    binaryLeafMeasure n {p|2*ell<(binaryVariation v w p.val).toReal}≤
      binaryLeafMeasure n {p|δ*ell<Real.sqrt (binaryEnergy v w p.val)}+
        ENNReal.ofReal (4*binaryWindowD*δ^2)*
          binaryLeafMeasure n {p|ell≤(binaryVariation v w p.val).toReal} := by
  have hD:=binaryWindowD_nonneg
  let E:= {p:BinaryLeaf n|2*ell<(binaryVariation v w p.val).toReal}
  let A:= {p:BinaryLeaf n|δ*ell<Real.sqrt (binaryEnergy v w p.val)}
  let B:= {p:BinaryLeaf n|binaryEnergy v w p.val≤(δ*ell)^2 ∧
        ENNReal.ofReal (2*ell)<binaryVariation v w p.val}
  let V:= {p:BinaryLeaf n|ell≤(binaryVariation v w p.val).toReal}
  let V':= {p:BinaryLeaf n|ENNReal.ofReal ell<binaryVariation v w p.val}
  have hinc : E⊆A∪B := by
    intro p hp
    by_cases ha:p∈A
    · exact Or.inl ha
    · apply Or.inr
      have hA : Real.sqrt (binaryEnergy v w p.val)≤δ*ell := le_of_not_gt ha
      refine ⟨?_,?_⟩
      · have H:=mul_self_le_mul_self (Real.sqrt_nonneg (binaryEnergy v w p.val)) hA
        rw [←pow_two,←pow_two,Real.sq_sqrt (binaryEnergy_nonneg v w p.val)] at H
        exact H
      · rw [←ENNReal.ofReal_toReal (binaryVariation_lt_top v w p.val).ne]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity : 0≤2*ell)).mpr hp
  have hV : V'⊆V := by
    intro p hp
    change ENNReal.ofReal ell<binaryVariation v w p.val at hp
    rw [←ENNReal.ofReal_toReal (binaryVariation_lt_top v w p.val).ne] at hp
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hell.le).mp hp).le
  have hb :
      binaryLeafMeasure n B≤ENNReal.ofReal (4*binaryWindowD*δ^2)*binaryLeafMeasure n V' := by
    dsimp [B,V']
    rw [binaryLeafMeasure_event n (fun p=>binaryEnergy v w p≤(δ*ell)^2 ∧
      ENNReal.ofReal (2*ell)<binaryVariation v w p),
      binaryLeafMeasure_event n (fun p=>ENNReal.ofReal ell<binaryVariation v w p),
      ←ENNReal.ofReal_mul (by positivity : 0≤4*binaryWindowD*δ^2)]
    exact ENNReal.ofReal_le_ofReal (actual_binary_goodLambda_probability n v w hell hδ hδ2)
  change binaryLeafMeasure n E≤binaryLeafMeasure n A+ENNReal.ofReal (4*binaryWindowD*δ^2)*binaryLeafMeasure n V
  exact ((measure_mono hinc).trans (measure_union_le _ _)).trans
    (add_le_add_right (hb.trans (mul_le_mul_right (measure_mono hV) _)) _)

end
end R256.Actual

end

/-! ## R256.ActualBinaryStrong2 -/

@[expose] public section

/-! Unconditional genuine critical strong L² on all finite symmetric
binary Hilbert martingale trees, with actual finite uniform measure.
The terminal square-energy identity is exact. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators InnerProductSpace
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

theorem binaryAverage_add (n:ℕ) (F G:List Bool→ℝ) :
    binaryAverage n (fun p=>F p+G p)=binaryAverage n F+binaryAverage n G := by
  induction n generalizing F G with
  |zero => rfl
  |succ n ih =>
    simp only [binaryAverage,ih]
    ring

theorem binaryAverage_const_add (n:ℕ) (c:ℝ) (F:List Bool→ℝ) :
    binaryAverage n (fun p=>c+F p)=c+binaryAverage n F := by
  rw [binaryAverage_add n (fun _=>c) F,binaryAverage_const]

theorem binaryLeafMeasure_singleton (n:ℕ) (p:BinaryLeaf n) :
    binaryLeafMeasure n {p}=((2:ℝ≥0∞)^n)⁻¹ := by
  unfold binaryLeafMeasure
  rw [Measure.uniformOfFinset_apply_singleton_of_mem (by simp)]
  simp [Fintype.card_congr (Equiv.vectorEquivFin Bool n),Fintype.card_fun]

theorem actual_binaryAverage_lintegral (n:ℕ) (F:List Bool→ℝ)
    (hF:∀ p,0≤F p) :
    (∫⁻ p:BinaryLeaf n,ENNReal.ofReal (F p.val) ∂binaryLeafMeasure n)
      =ENNReal.ofReal (binaryAverage n F) := by
  rw [lintegral_fintype,binaryAverage_eq_sum,ENNReal.ofReal_div_of_pos (by positivity)]
  simp_rw [binaryLeafMeasure_singleton]
  rw [←Finset.sum_mul,←ENNReal.ofReal_sum_of_nonneg (fun p _=>hF p.val),
    ENNReal.ofReal_pow (by norm_num : 0≤(2:ℝ))]
  norm_num [div_eq_mul_inv]

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem binaryAverage_energy_identity (n:ℕ) (v:List Bool→H) (w:List Bool) (x:H) :
    binaryAverage n (fun p=>‖binaryWalk v w x p‖^2)=
      ‖x‖^2+binaryAverage n (binaryEnergy v w) := by
  induction n generalizing w x with
  |zero => simp [binaryAverage,binaryWalk,binaryEnergy]
  |succ n ih =>
    simp only [binaryAverage,binaryWalk,binaryEnergy,binaryStep,Bool.false_eq_true,if_false,if_true,←sub_eq_add_neg]
    rw [ih (w++[false]) (x - v w),ih (w++[true]) (x+v w),
      binaryAverage_const_add,binaryAverage_const_add]
    linarith [norm_sub_sq_real x (v w),norm_add_sq_real x (v w)]

theorem actual_binary_energy_lintegral (n:ℕ) (v:List Bool→H) (w:List Bool) :
    (∫⁻ p:BinaryLeaf n,ENNReal.ofReal (binaryEnergy v w p.val) ∂binaryLeafMeasure n)=
      ∫⁻ p:BinaryLeaf n,ENNReal.ofReal (‖binaryWalk v w 0 p.val‖^2) ∂binaryLeafMeasure n := by
  rw [actual_binaryAverage_lintegral n (binaryEnergy v w) (binaryEnergy_nonneg v w),
      actual_binaryAverage_lintegral n (fun p=>‖binaryWalk v w 0 p‖^2) (fun _=>sq_nonneg _),
      binaryAverage_energy_identity]
  simp

def binaryGoodDelta : ℝ := 1/(8*(binaryWindowD+1))
def binaryGoodA : ℝ := 4*binaryWindowD*binaryGoodDelta^2
def binaryCriticalD : ℝ := (binaryGoodDelta^2)⁻¹/(1/4-binaryGoodA)

theorem binaryGoodDelta_pos : 0<binaryGoodDelta := by
  unfold binaryGoodDelta
  have H:=binaryWindowD_nonneg
  positivity

theorem binaryGoodDelta_le : binaryGoodDelta≤1/8 := by
  unfold binaryGoodDelta
  have h:=binaryWindowD_nonneg
  apply (div_le_iff₀ (by positivity : 0<8*(binaryWindowD+1))).mpr
  linarith

theorem binaryGoodA_nonneg : 0≤binaryGoodA := by
  unfold binaryGoodA
  have h:=binaryWindowD_nonneg
  positivity

theorem binaryGoodA_small : binaryGoodA≤1/16 := by
  have hD:=binaryWindowD_nonneg
  have hδ:=binaryGoodDelta_pos
  have hδD : binaryWindowD*binaryGoodDelta≤1/8 := by
    unfold binaryGoodDelta
    rw [←mul_div_assoc,mul_one]
    apply (div_le_iff₀ (by positivity : 0<8*(binaryWindowD+1))).mpr
    linarith
  have H := mul_le_mul hδD binaryGoodDelta_le hδ.le (by norm_num : 0≤(1:ℝ)/8)
  unfold binaryGoodA
  nlinarith

theorem binaryCriticalD_nonneg : 0≤binaryCriticalD := by
  unfold binaryCriticalD
  have H:=binaryGoodA_small
  exact div_nonneg (inv_nonneg.mpr (sq_nonneg _)) (by linarith)

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_binary_critical_strong2 (n:ℕ) (v:List Bool→H) (w:List Bool) :
    (∫⁻ p:BinaryLeaf n,(binaryVariation v w p.val)^2 ∂binaryLeafMeasure n)≤
      ENNReal.ofReal binaryCriticalD*
        ∫⁻ p:BinaryLeaf n,ENNReal.ofReal (‖binaryWalk v w 0 p.val‖^2) ∂binaryLeafMeasure n := by
  let U := fun p:BinaryLeaf n=>(binaryVariation v w p.val).toReal
  let V := fun p:BinaryLeaf n=>Real.sqrt (binaryEnergy v w p.val)
  have hU : ∀ p,0≤U p := fun _=>ENNReal.toReal_nonneg
  have hV : ∀ p,0≤V p := fun _=>Real.sqrt_nonneg _
  have hUm : Measurable U := fun _ _=>MeasurableSpace.measurableSet_top
  have hVm : Measurable V := fun _ _=>MeasurableSpace.measurableSet_top
  have hfin : (∫⁻ p,ENNReal.ofReal (U p^(2:ℝ)) ∂binaryLeafMeasure n)≠⊤ := by
    rw [lintegral_fintype]
    apply ENNReal.sum_ne_top.mpr
    intro p hp
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hδ2 : binaryGoodDelta≤1/2 := binaryGoodDelta_le.trans (by norm_num)
  have ha : binaryGoodA<((2:ℝ)^(2:ℝ))⁻¹ := by
    rw [Real.rpow_two]
    exact binaryGoodA_small.trans_lt (by norm_num)
  have H := actual_goodLambda_moment (binaryLeafMeasure n) U V hU hV hUm hVm
    (p:=2) (δ:=binaryGoodDelta) (a:=binaryGoodA)
    (by norm_num) binaryGoodDelta_pos binaryGoodA_nonneg ha hfin
    (fun s hs=>actual_binary_goodLambda_distribution n v w hs binaryGoodDelta_pos hδ2)
  simp only [Real.rpow_two] at H
  have heU : (∫⁻ p,ENNReal.ofReal (U p^2) ∂binaryLeafMeasure n)=
      ∫⁻ p:BinaryLeaf n,(binaryVariation v w p.val)^2 ∂binaryLeafMeasure n := by
    apply lintegral_congr
    intro p
    simp only [U,ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (binaryVariation_lt_top v w p.val).ne]
  have heV : (∫⁻ p,ENNReal.ofReal (V p^2) ∂binaryLeafMeasure n)=
      ∫⁻ p:BinaryLeaf n,ENNReal.ofReal (‖binaryWalk v w 0 p.val‖^2) ∂binaryLeafMeasure n := by
    rw [←actual_binary_energy_lintegral]
    apply lintegral_congr
    intro p
    simp [V,Real.sq_sqrt (binaryEnergy_nonneg v w p.val)]
  rw [heU,heV] at H
  convert H using 3
  unfold binaryCriticalD
  norm_num

end
end R256.Actual

end

/-! ## R256.ActualBinaryTerminal -/

@[expose] public section

/-! Every genuine terminal vector on the finite Boolean cube yields
its full binary conditional mean tree, and every branch increment is
exactly symmetric around the parent. This is the terminal-function
form needed for multibranch refinement. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators 
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def binaryVectorAverage : ℕ→(List Bool→H)→H
  | 0,F => F []
  | n+1,F => (1/2:ℝ)•(binaryVectorAverage n (fun p=>F (false::p))+
      binaryVectorAverage n (fun p=>F (true::p)))

def binaryNodeMean (N:ℕ) (F:List Bool→H) (w:List Bool) : H :=
  binaryVectorAverage (N-w.length) (fun p=>F (w++p))

def binaryNodeInc (N:ℕ) (F:List Bool→H) (w:List Bool) : H :=
  (1/2:ℝ)•(binaryNodeMean N F (w++[true])-binaryNodeMean N F (w++[false]))

theorem binaryNodeMean_terminal (N:ℕ) (F:List Bool→H) (w:List Bool)
    (hw:w.length=N) : binaryNodeMean N F w=F w := by
  simp [binaryNodeMean,hw,binaryVectorAverage]

theorem binaryNodeMean_children (N:ℕ) (F:List Bool→H) (w:List Bool)
    (hw:w.length<N) :
    binaryNodeMean N F w=(1/2:ℝ)•(binaryNodeMean N F (w++[false])+binaryNodeMean N F (w++[true])) := by
  unfold binaryNodeMean
  have he : N-w.length=(N-(w.length+1))+1 := by omega
  rw [he]
  simp only [binaryVectorAverage,List.length_append,List.length_singleton,List.append_assoc,List.singleton_append]

theorem binaryNodeMean_step (N:ℕ) (F:List Bool→H) (w:List Bool)
    (hw:w.length<N) (b:Bool) :
    binaryNodeMean N F w+binaryStep (binaryNodeInc N F w) b=
      binaryNodeMean N F (w++[b]) := by
  rw [binaryNodeMean_children N F w hw]
  cases b <;> simp only [binaryStep,binaryNodeInc,if_true,Bool.false_eq_true,if_false] <;> module

theorem binaryWalk_mean (N:ℕ) (F:List Bool→H) (w p:List Bool)
    (h:w.length+p.length≤N) :
    binaryWalk (binaryNodeInc N F) w (binaryNodeMean N F w) p=
      binaryNodeMean N F (w++p) := by
  induction p generalizing w with
  |nil => simp [binaryWalk]
  |cons b p ih =>
    simp only [binaryWalk]
    have hw:w.length<N := by simp only [List.length_cons] at h; omega
    rw [binaryNodeMean_step N F w hw b,ih]
    simp [List.append_assoc]
    simp only [List.length_append,List.length_singleton,List.length_cons,List.length_nil] at *
    omega

theorem binaryPath_mean (N:ℕ) (F:List Bool→H) (p:List Bool) (k:ℕ)
    (hp:p.length≤N) :
    binaryPath (binaryNodeInc N F) [] p k+binaryNodeMean N F []=
      binaryNodeMean N F (p.take k) := by
  have h := binaryWalk_mean N F [] (p.take k) (by simp; omega)
  rw [binaryWalk_translate,List.nil_append] at h
  unfold binaryPath
  rw [add_comm]
  exact h

def binaryTerminalVariation (N:ℕ) (F:List Bool→H) (p:List Bool) : ℝ≥0∞ :=
  discreteIntervalLux orliczPsi (fun k=>binaryNodeMean N F (p.take k)) 0 N

theorem binaryTerminalVariation_eq (N:ℕ) (F:List Bool→H) (p:List Bool)
    (hp:p.length=N) :
    binaryTerminalVariation N F p=binaryVariation (binaryNodeInc N F) [] p := by
  unfold binaryTerminalVariation binaryVariation
  rw [hp,←discreteIntervalLux_translate (binaryPath (binaryNodeInc N F) [] p) (binaryNodeMean N F []) 0 N]
  congr 1
  exact (funext (fun k=>binaryPath_mean N F p k hp.le)).symm

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_binary_terminal_energy (N:ℕ) (F:List Bool→H) :
    (∫⁻ p:BinaryLeaf N,ENNReal.ofReal (‖binaryWalk (binaryNodeInc N F) [] 0 p.val‖^2) ∂binaryLeafMeasure N)≤
      ∫⁻ p:BinaryLeaf N,ENNReal.ofReal (‖F p.val‖^2) ∂binaryLeafMeasure N := by
  let v:=binaryNodeInc N F
  let x:=binaryNodeMean N F []
  rw [actual_binaryAverage_lintegral N (fun p=>‖binaryWalk v [] 0 p‖^2) (fun _=>sq_nonneg _),
    actual_binaryAverage_lintegral N (fun p=>‖F p‖^2) (fun _=>sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have H := binaryAverage_congr N (fun p=>‖binaryWalk v [] x p‖^2) (fun p=>‖F p‖^2)
    (fun p hp=>by dsimp [v,x]; rw [binaryWalk_mean N F [] p (by simpa using hp.le),List.nil_append,binaryNodeMean_terminal N F p hp])
  rw [←H,binaryAverage_energy_identity,binaryAverage_energy_identity]
  simp

theorem actual_binary_terminal_strong2 (N:ℕ) (F:List Bool→H) :
    (∫⁻ p:BinaryLeaf N,(binaryTerminalVariation N F p.val)^2 ∂binaryLeafMeasure N)≤
      ENNReal.ofReal binaryCriticalD*(∫⁻ p:BinaryLeaf N,ENNReal.ofReal (‖F p.val‖^2) ∂binaryLeafMeasure N) := by
  have he : (∫⁻ p:BinaryLeaf N,(binaryTerminalVariation N F p.val)^2 ∂binaryLeafMeasure N)=
      ∫⁻ p:BinaryLeaf N,(binaryVariation (binaryNodeInc N F) [] p.val)^2 ∂binaryLeafMeasure N :=
    lintegral_congr (fun p=>by rw [binaryTerminalVariation_eq N F p.val p.property])
  rw [he]
  exact (actual_binary_critical_strong2 N (binaryNodeInc N F) []).trans
    (mul_le_mul_right (actual_binary_terminal_energy N F) _)

end
end R256.Actual

end

/-! ## R256.ActualBinaryBlock -/

@[expose] public section

/-! A finite multiway probability tree encoded by fair-bit blocks.
The exact average identities are purely finite (no independence assumed
for the decoded labels). Each transition may depend on the entire
earlier decoded history. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {α:Type*} [Fintype α] [DecidableEq α]

theorem binaryVectorAverage_congr (n:ℕ) (F G:List Bool→H)
    (h:∀ p,p.length=n→F p=G p) : binaryVectorAverage n F=binaryVectorAverage n G := by
  induction n generalizing F G with
  |zero => exact h [] rfl
  |succ n ih =>
    simp only [binaryVectorAverage]
    rw [ih (fun p=>F (false::p)) (fun p=>G (false::p)) (fun p hp=>h _ (by simp [hp])),
      ih (fun p=>F (true::p)) (fun p=>G (true::p)) (fun p hp=>h _ (by simp [hp]))]

theorem binaryVectorAverage_add (n:ℕ) (F G:List Bool→H) :
    binaryVectorAverage n (fun p=>F p+G p)=binaryVectorAverage n F+binaryVectorAverage n G := by
  induction n generalizing F G with
  |zero => rfl
  |succ n ih =>
    simp only [binaryVectorAverage,ih,smul_add]
    abel

theorem binaryVectorAverage_zero (n:ℕ) :
    binaryVectorAverage n (fun _=>(0:H))=0 := by
  induction n with
  |zero=>rfl
  |succ n ih=>simp [binaryVectorAverage,ih]

theorem binaryVectorAverage_sum {ι:Type*} (n:ℕ) (s:Finset ι) (F:ι→List Bool→H) :
    binaryVectorAverage n (fun p=>∑ i∈s,F i p)=∑ i∈s,binaryVectorAverage n (F i) := by
  classical
  induction s using Finset.induction with
  |empty=>simp [binaryVectorAverage_zero]
  |insert i s hi ih=>simp only [Finset.sum_insert hi,binaryVectorAverage_add,ih]

theorem binaryVectorAverage_indicator (n:ℕ) (P:List Bool→Prop) (x:H) :
    binaryVectorAverage n (fun p=>if P p then x else 0)=binaryProbability n P•x := by
  induction n generalizing P with
  |zero=>simp only [binaryVectorAverage,binaryProbability,binaryAverage]; split <;> simp
  |succ n ih =>
    rw [binaryProbability_succ]
    simp only [binaryVectorAverage,ih]
    module

theorem binaryVectorAverage_real (n:ℕ) (F:List Bool→ℝ) :
    binaryVectorAverage n F=binaryAverage n F := by
  induction n generalizing F with
  |zero=>rfl
  |succ n ih=>simp only [binaryVectorAverage,binaryAverage,ih,smul_eq_mul]; ring

theorem binaryVectorAverage_block (a b:ℕ) (F:List Bool→H) :
    binaryVectorAverage (a+b) F=
      binaryVectorAverage a (fun p=>binaryVectorAverage b (fun q=>F (p++q))) := by
  induction a generalizing F with
  |zero=>simp [binaryVectorAverage]
  |succ a ih =>
    rw [Nat.succ_add]
    simp only [binaryVectorAverage,ih,List.cons_append]

def binaryKernel (L:ℕ) (d:List α→List Bool→α) (w:List α) (a:α) : ℝ :=
  binaryProbability L (fun p=>d w p=a)

theorem binaryVectorAverage_decode (L:ℕ) (d:List α→List Bool→α) (w:List α) (g:α→H) :
    binaryVectorAverage L (fun p=>g (d w p))=∑ a:α,binaryKernel L d w a•g a := by
  have he : (fun p=>g (d w p))=(fun p=>∑ a:α,if d w p=a then g a else 0) := by
    funext p
    simp [eq_comm]
  rw [he,binaryVectorAverage_sum]
  unfold binaryKernel
  apply Finset.sum_congr rfl
  intro a ha
  exact (binaryVectorAverage_congr L _ _ (fun p hp=>by by_cases h:d w p=a <;> simp [h])).trans
    (binaryVectorAverage_indicator L (fun p=>d w p=a) (g a))

def kernelAverage (q:List α→α→ℝ) : ℕ→List α→(List α→H)→H
  | 0, w, F => F w
  | n+1, w, F => ∑ a:α,q w a•kernelAverage q n (w++[a]) F

def decodeBlocks (L:ℕ) (d:List α→List Bool→α) : ℕ→List α→List Bool→List α
  | 0, w, _ => w
  | n+1, w, p => decodeBlocks L d n (w++[d w (p.take L)]) (p.drop L)

theorem decodeBlocks_append (L:ℕ) (d:List α→List Bool→α) (n:ℕ) (w:List α) (p:List Bool) :
    ∃ a:List α,decodeBlocks L d n w p=w++a ∧ a.length=n := by
  induction n generalizing w p with
  |zero=>exact ⟨[],by simp [decodeBlocks]⟩
  |succ n ih =>
    obtain ⟨a,ha,hen⟩ := ih (w++[d w (p.take L)]) (p.drop L)
    exact ⟨d w (p.take L)::a,by simp [decodeBlocks,ha,List.append_assoc,hen]⟩

theorem decodeBlocks_length (L:ℕ) (d:List α→List Bool→α) (n:ℕ) (w:List α) (p:List Bool) :
    (decodeBlocks L d n w p).length=w.length+n := by
  obtain ⟨a,ha,hen⟩ := decodeBlocks_append L d n w p
  simp [ha,hen]

theorem decodeBlocks_concat (L:ℕ) (d:List α→List Bool→α) (n m:ℕ) (w:List α)
    (a b:List Bool) (ha:a.length=n*L) :
    decodeBlocks L d (n+m) w (a++b)=decodeBlocks L d m (decodeBlocks L d n w a) b := by
  induction n generalizing w a with
  |zero =>
    simp only [Nat.zero_mul] at ha
    have he:=List.length_eq_zero_iff.mp ha
    simp [he,decodeBlocks]
  |succ n ih=>
    have hL : L≤a.length := by rw [ha,Nat.succ_mul]; omega
    have hdrop : (a.drop L).length=n*L := by rw [List.length_drop,ha,Nat.succ_mul]; omega
    simp only [Nat.succ_add,decodeBlocks,List.take_append_of_le_length hL,List.drop_append_of_le_length hL]
    exact ih _ _ hdrop

theorem kernelAverage_binary_blocks (L:ℕ) (d:List α→List Bool→α)
    (n:ℕ) (w:List α) (F:List α→H) :
    binaryVectorAverage (n*L) (fun p=>F (decodeBlocks L d n w p))=
      kernelAverage (binaryKernel L d) n w F := by
  induction n generalizing w with
  |zero=>simp [binaryVectorAverage,kernelAverage,decodeBlocks]
  |succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm,binaryVectorAverage_block]
    have hh : (binaryVectorAverage L
      (fun p=>binaryVectorAverage (n*L) (fun q=>F (decodeBlocks L d (n+1) w (p++q)))))=
      binaryVectorAverage L (fun p=>kernelAverage (binaryKernel L d) n (w++[d w p]) F) := by
      apply binaryVectorAverage_congr
      intro p hp
      rw [←ih (w++[d w p])]
      apply binaryVectorAverage_congr
      intro q hq
      simp [decodeBlocks,hp,List.take_append,List.drop_append]
    rw [hh,binaryVectorAverage_decode L d w (fun a=>kernelAverage (binaryKernel L d) n (w++[a]) F)]
    rfl

end
end R256.Actual

end

/-! ## R256.ActualKernelDyadic -/

@[expose] public section
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {α:Type*} [Fintype α] [DecidableEq α]
def kernelNodeMean (q:List α→α→ℝ) (N:ℕ) (F:List α→H) (w:List α) : H :=
  kernelAverage q (N-w.length) w F
def kernelTerminalVariation (q:List α→α→ℝ) (N:ℕ) (F:List α→H) (p:List α) : ℝ≥0∞ :=
  discreteIntervalLux orliczPsi (fun k=>kernelNodeMean q N F (p.take k)) 0 N
theorem kernelTerminalVariation_lt_top (q:List α→α→ℝ) (N:ℕ) (F:List α→H) (p:List α) :
    kernelTerminalVariation q N F p<⊤ :=
  (discreteIntervalLux_le_totalVariation _ N).trans_lt ENNReal.ofReal_lt_top
theorem binaryTerminalVariation_lt_top (N:ℕ) (F:List Bool→H) (p:List Bool) :
    binaryTerminalVariation N F p<⊤ :=
  (discreteIntervalLux_le_totalVariation _ N).trans_lt ENNReal.ofReal_lt_top
theorem decodeBlocks_prefix (L:ℕ) (d:List α→List Bool→α) (N k:ℕ) (p:List Bool)
    (hp:p.length=N*L) (hk:k≤N) :
    (decodeBlocks L d N [] p).take k=decodeBlocks L d k [] (p.take (k*L)) := by
  let a:=p.take (k*L)
  let b:=p.drop (k*L)
  have ha : a.length=k*L := by
    dsimp [a]
    rw [List.length_take,hp,min_eq_left (Nat.mul_le_mul_right _ hk)]
  have he : decodeBlocks L d N [] p=decodeBlocks L d (N-k) (decodeBlocks L d k [] a) b := by
    have H:=decodeBlocks_concat L d k (N-k) [] a b ha
    rw [Nat.add_sub_of_le hk] at H
    dsimp [a,b] at H
    rw [List.take_append_drop] at H
    exact H
  obtain ⟨c,hc,hcl⟩ := decodeBlocks_append L d (N-k) (decodeBlocks L d k [] a) b
  rw [he,hc,List.take_append_of_le_length (by rw [decodeBlocks_length]; simp),
    List.take_of_length_le (by rw [decodeBlocks_length]; simp)]
theorem binaryNodeMean_block (L:ℕ) (d:List α→List Bool→α) (N k:ℕ) (F:List α→H)
    (p:List Bool) (hp:p.length=N*L) (hk:k≤N) :
    binaryNodeMean (N*L) (fun r=>F (decodeBlocks L d N [] r)) (p.take (k*L))=
      kernelNodeMean (binaryKernel L d) N F ((decodeBlocks L d N [] p).take k) := by
  let a:=p.take (k*L)
  have ha : a.length=k*L := by
    dsimp [a]
    rw [List.length_take,hp,min_eq_left (Nat.mul_le_mul_right _ hk)]
  let w:=decodeBlocks L d k [] a
  have hw:w.length=k := by simp [w,decodeBlocks_length]
  rw [decodeBlocks_prefix L d N k p hp hk]
  change binaryNodeMean _ _ a=kernelNodeMean _ _ _ w
  unfold binaryNodeMean kernelNodeMean
  rw [ha,hw,←Nat.sub_mul]
  have he : (fun r=>F (decodeBlocks L d N [] (a++r)))=
      (fun r=>F (decodeBlocks L d (N-k) w r)) := by
    funext r
    have H:=decodeBlocks_concat L d k (N-k) [] a r ha
    rw [Nat.add_sub_of_le hk] at H
    rw [H]
  rw [he,kernelAverage_binary_blocks]
theorem actual_discreteLux_subsequence_le (m z:ℕ→H) (τ:ℕ→ℕ) (N M:ℕ)
    (hτ:StrictMono τ) (hM:∀ k≤N,τ k≤M) (hz:∀ k≤N,m k=z (τ k)) :
    discreteIntervalLux orliczPsi m 0 N≤discreteIntervalLux orliczPsi z 0 M := by
  unfold discreteIntervalLux
  apply iSup_le
  intro n
  apply iSup_le
  intro π
  split_ifs with hπ
  · let r:=τ∘π
    have hr : StrictMono r := hτ.comp hπ.1
    have hrI (i:Fin (n+1)) : r i∈Icc (0:ℕ) M := ⟨Nat.zero_le _,hM _ (hπ.2 i).2⟩
    refine le_iSup_of_le n (le_iSup_of_le r ?_)
    rw [if_pos ⟨hr,hrI⟩]
    have he (i:Fin (n+1)) : m (π i)=z (r i) := hz _ (hπ.2 i).2
    simp [luxPartition,modular,increment,he]
  · exact bot_le
theorem kernelVariation_binary_block_le (L:ℕ) (hL:0<L) (d:List α→List Bool→α)
    (N:ℕ) (F:List α→H) (p:List Bool) (hp:p.length=N*L) :
    kernelTerminalVariation (binaryKernel L d) N F (decodeBlocks L d N [] p)≤
      binaryTerminalVariation (N*L) (fun r=>F (decodeBlocks L d N [] r)) p := by
  unfold kernelTerminalVariation binaryTerminalVariation
  exact actual_discreteLux_subsequence_le _ _ (fun k=>k*L) N (N*L)
    (fun i j h=>Nat.mul_lt_mul_of_pos_right h hL)
    (fun k hk=>Nat.mul_le_mul_right _ hk)
    (fun k hk=>(binaryNodeMean_block L d N k F p hp hk).symm)
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
theorem actual_kernel_dyadic_strong2 (L:ℕ) (hL:0<L) (d:List α→List Bool→α)
    (N:ℕ) (F:List α→H) :
    kernelAverage (binaryKernel L d) N []
      (fun p=>(kernelTerminalVariation (binaryKernel L d) N F p).toReal^2)
    ≤binaryCriticalD*kernelAverage (binaryKernel L d) N [] (fun p=>‖F p‖^2) := by
  let F' := fun p=>F (decodeBlocks L d N [] p)
  let G := fun p=>(binaryTerminalVariation (N*L) F' p).toReal^2
  let K := fun p=>‖F' p‖^2
  have H := actual_binary_terminal_strong2 (N*L) F'
  have hG : (∫⁻ p:BinaryLeaf (N*L),(binaryTerminalVariation (N*L) F' p.val)^2 ∂binaryLeafMeasure (N*L))=
      ENNReal.ofReal (binaryAverage (N*L) G) := by
    rw [←actual_binaryAverage_lintegral (N*L) G (fun p=>sq_nonneg _)]
    apply lintegral_congr
    intro p
    simp [G,ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (binaryTerminalVariation_lt_top (N*L) F' p.val).ne]
  rw [hG,actual_binaryAverage_lintegral (N*L) K (fun p=>sq_nonneg _),
    ←ENNReal.ofReal_mul binaryCriticalD_nonneg] at H
  have hK : 0≤binaryAverage (N*L) K := by
    refine (le_of_eq (binaryAverage_const (N*L) 0).symm).trans ?_
    exact binaryAverage_mono _ _ _ (fun p hp=>sq_nonneg _)
  have hH := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg binaryCriticalD_nonneg hK)).mp H
  rw [←kernelAverage_binary_blocks L d N [],binaryVectorAverage_real,
    ←kernelAverage_binary_blocks L d N [],binaryVectorAverage_real]
  apply le_trans ?_ hH
  apply binaryAverage_mono
  intro p hp
  have h := ENNReal.toReal_mono (binaryTerminalVariation_lt_top (N*L) F' p).ne
    (kernelVariation_binary_block_le L hL d N F p hp)
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg h _
end
end R256.Actual

end

/-! ## R256.ActualDyadicKernelApprox -/

@[expose] public section

/-! Genuine dyadic transition probability approximation by integer
counts and explicit finite cardinality equivalences. No assumption
that the probabilities in the original finite tree are dyadic. -/
namespace R256.Actual
open Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
variable {α:Type*} [Fintype α] [DecidableEq α]

theorem actual_integer_probability_counts (q:α→ℝ) (a0:α) (B:ℕ) (hB:0<B)
    (hq:∀ a,0≤q a) (hs:∑ a:α,q a=1) :
    ∃ c:α→ℕ,(∑ a:α,c a)=B ∧
      ∀ a,|(c a:ℝ)/(B:ℝ)-q a|≤(Fintype.card α:ℝ)/(B:ℝ) := by
  let S:=Finset.univ.erase a0
  let f:=fun a:α=>⌊(B:ℝ)*q a⌋₊
  let T:=∑ a∈S,f a
  have hBr : 0<(B:ℝ) := by exact_mod_cast hB
  have hf (a:α) : (f a:ℝ)≤(B:ℝ)*q a := Nat.floor_le (mul_nonneg hBr.le (hq a))
  have hfU (a:α) : (B:ℝ)*q a<(f a:ℝ)+1 := Nat.lt_floor_add_one _
  have hsumq : (∑ a∈S,q a)+q a0=1 := by
    dsimp [S]
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ a0),hs]
  have hTr : (T:ℝ)≤B := by
    dsimp [T]
    push_cast
    calc
      _≤∑ a∈S,(B:ℝ)*q a := Finset.sum_le_sum (fun a _=>hf a)
      _=(B:ℝ)*(∑ a∈S,q a) := (Finset.mul_sum ..).symm
      _≤B := by nlinarith [mul_nonneg hBr.le (hq a0),hsumq]
  have hT : T≤B := by exact_mod_cast hTr
  let c := fun a:α=>if a=a0 then B-T else f a
  have hcs : (∑ a∈S,c a)=T := by
    dsimp [T]
    apply Finset.sum_congr rfl
    intro a ha
    exact if_neg (Finset.ne_of_mem_erase ha)
  have hc : (∑ a:α,c a)=B := by
    rw [←Finset.sum_erase_add Finset.univ c (Finset.mem_univ a0)]
    change (∑ a∈S,c a)+c a0=B
    rw [hcs,show c a0=B-T by simp [c],Nat.add_sub_of_le hT]
  have hcR : (∑ a:α,(c a:ℝ)/(B:ℝ))=1 := by
    rw [←Finset.sum_div,←Nat.cast_sum,hc]
    exact div_self hBr.ne'
  have hother (a:α) (ha:a≠a0) : 0≤q a-(c a:ℝ)/(B:ℝ) ∧
      q a-(c a:ℝ)/(B:ℝ)≤1/(B:ℝ) := by
    rw [show c a=f a by exact if_neg ha]
    constructor
    · apply sub_nonneg.mpr
      exact (div_le_iff₀ hBr).mpr (by simpa [mul_comm] using hf a)
    · apply (le_div_iff₀ hBr).mpr
      rw [sub_mul,div_mul_cancel₀ _ hBr.ne']
      linarith [hfU a]
  have hcard : (S.card:ℝ)≤Fintype.card α := by
    exact_mod_cast (Finset.card_le_univ S)
  have hcardpos : 1≤(Fintype.card α:ℝ) := by
    haveI : Nonempty α:=⟨a0⟩
    exact_mod_cast Fintype.card_pos
  refine ⟨c,hc,?_⟩
  intro a
  by_cases ha:a=a0
  · subst a
    have hs' : (∑ a∈S,(c a:ℝ)/(B:ℝ))+(c a0:ℝ)/(B:ℝ)=1 := by
      dsimp [S]
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ a0),hcR]
    have he : (c a0:ℝ)/(B:ℝ)-q a0=∑ a∈S,(q a-(c a:ℝ)/(B:ℝ)) := by
      rw [Finset.sum_sub_distrib]
      linarith
    rw [he,abs_of_nonneg (Finset.sum_nonneg (fun a ha=>(hother a (Finset.ne_of_mem_erase ha)).1))]
    calc
      _≤∑ a∈S,(1:ℝ)/(B:ℝ) := Finset.sum_le_sum (fun a ha=>(hother a (Finset.ne_of_mem_erase ha)).2)
      _=(S.card:ℝ)/(B:ℝ) := by simp; ring
      _≤_ := div_le_div_of_nonneg_right hcard hBr.le
  · rw [abs_sub_comm,abs_of_nonneg (hother a ha).1]
    exact (hother a ha).2.trans (div_le_div_of_nonneg_right hcardpos hBr.le)

theorem actual_binary_decoder_counts (L:ℕ) (c:α→ℕ) (a0:α)
    (hc:∑ a:α,c a=2^L) :
    ∃ d:List Bool→α,∀ a,binaryProbability L (fun p=>d p=a)=(c a:ℝ)/(2:ℝ)^L := by
  let e : BinaryLeaf L ≃ (Σ a:α,Fin (c a)) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_congr (Equiv.vectorEquivFin Bool L),Fintype.card_fun,hc])
  let d:=fun p:List Bool=>if h:p.length=L then (e ⟨p,h⟩).1 else a0
  refine ⟨d,?_⟩
  intro a
  rw [binaryProbability,binaryAverage_eq_sum]
  congr 1
  calc
    _=∑ j:(Σ b:α,Fin (c b)),if j.1=a then (1:ℝ) else 0 := by
      apply Fintype.sum_equiv e
      intro p
      simp [d,p.property]
      rfl
    _=∑ b:α,∑ j:Fin (c b),if b=a then (1:ℝ) else 0 := Fintype.sum_sigma _
    _=c a := by simp

theorem actual_binary_kernel_approx (q:List α→α→ℝ) (a0:α)
    (hq:∀ w a,0≤q w a) (hs:∀ w,∑ a:α,q w a=1) :
    ∃ d:ℕ→List α→List Bool→α,∀ w a,
      Tendsto (fun L=>binaryKernel (L+1) (d L) w a) atTop (𝓝 (q w a)) := by
  have H (L:ℕ) (w:List α) : ∃ d:List Bool→α,∀ a,
      |binaryProbability (L+1) (fun p=>d p=a)-q w a|≤(Fintype.card α:ℝ)/(2:ℝ)^(L+1) := by
    obtain ⟨c,hc,herr⟩ := actual_integer_probability_counts (q w) a0 (2^(L+1)) (by positivity) (hq w) (hs w)
    obtain ⟨d,hd⟩ := actual_binary_decoder_counts (L+1) c a0 hc
    refine ⟨d,fun a=>?_⟩
    rw [hd]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using herr a
  choose d hd using H
  refine ⟨d,fun w a=>?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq,binaryKernel]
  apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) (Eventually.of_forall (fun L=>hd L w a))
  have hgeo : Tendsto (fun L:ℕ=>(1/2:ℝ)^L) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have H' := (tendsto_const_nhds (x:=(Fintype.card α:ℝ)/2)).mul hgeo
  convert H' using 2
  · simp [pow_succ,div_pow]
    field_simp <;> simp [mul_comm]
  · simp

end
end R256.Actual

end

/-! ## R256.ActualFiniteLuxContinuity -/

@[expose] public section

/-! Uniform finite-horizon variation continuity in original endpoints.
No bound on the number of partitions or input coordinates is assumed. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000
variable {H:Type*} [NormedAddCommGroup H]

def finiteLuxReal (m:ℕ→H) (N:ℕ) : ℝ :=
  (discreteIntervalLux orliczPsi m 0 N).toReal

theorem finiteLuxReal_nonneg (m:ℕ→H) (N:ℕ) : 0≤finiteLuxReal m N := ENNReal.toReal_nonneg

theorem finiteLux_ne_top (m:ℕ→H) (N:ℕ) :
    discreteIntervalLux orliczPsi m 0 N≠⊤ :=
  ((discreteIntervalLux_le_totalVariation m N).trans_lt ENNReal.ofReal_lt_top).ne

theorem finiteLuxReal_diff_one (m z:ℕ→H) (N:ℕ) :
    finiteLuxReal m N≤finiteLuxReal z N+
      ∑ k∈Finset.range N,‖(m (k+1)-z (k+1))-(m k-z k)‖ := by
  have H := discreteIntervalLux_add_paths z (fun k=>m k-z k) 0 N
  have he : (fun k=>z k+(m k-z k))=m := by funext k; abel
  rw [he] at H
  have H' := H.trans (add_le_add_right (discreteIntervalLux_le_totalVariation (fun k=>m k-z k) N) _)
  have H'':=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finiteLux_ne_top z N,ENNReal.ofReal_ne_top⟩) H'
  rw [ENNReal.toReal_add (finiteLux_ne_top z N) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _=>norm_nonneg _))] at H''
  exact H''

theorem finiteLuxReal_diff (m z:ℕ→H) (N:ℕ) :
    |finiteLuxReal m N-finiteLuxReal z N|≤
      ∑ k∈Finset.range N,‖(m (k+1)-z (k+1))-(m k-z k)‖ := by
  have H := finiteLuxReal_diff_one m z N
  have H' := finiteLuxReal_diff_one z m N
  have he : (∑ k∈Finset.range N,‖(z (k+1)-m (k+1))-(z k-m k)‖)=
      ∑ k∈Finset.range N,‖(m (k+1)-z (k+1))-(m k-z k)‖ := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [show (z (k+1)-m (k+1))-(z k-m k)=-((m (k+1)-z (k+1))-(m k-z k)) by abel,norm_neg]
  rw [he] at H'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem finiteLuxReal_tendsto {ι:Type*} {l:Filter ι} (m:ι→ℕ→H) (z:ℕ→H) (N:ℕ)
    (h:∀ k≤N,Tendsto (fun i=>m i k) l (𝓝 (z k))) :
    Tendsto (fun i=>finiteLuxReal (m i) N) l (𝓝 (finiteLuxReal z N)) := by
  have hsum : Tendsto (fun i=>∑ k∈Finset.range N,‖(m i (k+1)-z (k+1))-(m i k-z k)‖) l (𝓝 0) := by
    have H : Tendsto (fun i=>∑ k∈Finset.range N,‖(m i (k+1)-z (k+1))-(m i k-z k)‖) l
        (𝓝 (∑ k∈Finset.range N,(0:ℝ))) := by
      apply tendsto_finsetSum
      intro k hk
      have hkn : k<N := Finset.mem_range.mp hk
      have H1 : Tendsto (fun i=>m i (k+1)-z (k+1)) l (𝓝 0) := by
        simpa using (h (k+1) (by omega)).sub (tendsto_const_nhds (x:=z (k+1)))
      have H2 : Tendsto (fun i=>m i k-z k) l (𝓝 0) := by
        simpa using (h k hkn.le).sub (tendsto_const_nhds (x:=z k))
      have H3 := (H1.sub H2).norm
      simpa using H3
    simpa using H
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  exact squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _))
    (Eventually.of_forall (fun i=>finiteLuxReal_diff (m i) z N)) hsum

end
end R256.Actual

end

/-! ## R256.ActualKernelStrong2 -/

@[expose] public section

/-! Critical strong L² for every finite stochastic transition tree,
including arbitrary real (not necessarily rational or dyadic)
probabilities and arbitrary terminal Hilbert vectors. -/
namespace R256.Actual
open Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {α:Type*} [Fintype α] [DecidableEq α]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem kernelAverage_tendsto {ι:Type*} {l:Filter ι}
    (Q:ι→List α→α→ℝ) (q:List α→α→ℝ)
    (F:ι→List α→H) (f:List α→H)
    (hQ:∀ w a,Tendsto (fun j=>Q j w a) l (𝓝 (q w a)))
    (hF:∀ w,Tendsto (fun j=>F j w) l (𝓝 (f w))) (n:ℕ) (w:List α) :
    Tendsto (fun j=>kernelAverage (Q j) n w (F j)) l (𝓝 (kernelAverage q n w f)) := by
  induction n generalizing w with
  |zero=>exact hF w
  |succ n ih=>
    simp only [kernelAverage]
    apply tendsto_finsetSum
    intro a ha
    exact (hQ w a).smul (ih (w++[a]))

theorem kernelNodeMean_tendsto {ι:Type*} {l:Filter ι}
    (Q:ι→List α→α→ℝ) (q:List α→α→ℝ)
    (F:ι→List α→H) (f:List α→H)
    (hQ:∀ w a,Tendsto (fun j=>Q j w a) l (𝓝 (q w a)))
    (hF:∀ w,Tendsto (fun j=>F j w) l (𝓝 (f w))) (N:ℕ) (w:List α) :
    Tendsto (fun j=>kernelNodeMean (Q j) N (F j) w) l (𝓝 (kernelNodeMean q N f w)) :=
  kernelAverage_tendsto Q q F f hQ hF (N-w.length) w

theorem kernelTerminalVariation_tendsto {ι:Type*} {l:Filter ι}
    (Q:ι→List α→α→ℝ) (q:List α→α→ℝ)
    (F:ι→List α→H) (f:List α→H)
    (hQ:∀ w a,Tendsto (fun j=>Q j w a) l (𝓝 (q w a)))
    (hF:∀ w,Tendsto (fun j=>F j w) l (𝓝 (f w))) (N:ℕ) (p:List α) :
    Tendsto (fun j=>(kernelTerminalVariation (Q j) N (F j) p).toReal) l
      (𝓝 (kernelTerminalVariation q N f p).toReal) :=
  finiteLuxReal_tendsto (fun j k=>kernelNodeMean (Q j) N (F j) (p.take k))
    (fun k=>kernelNodeMean q N f (p.take k)) N
    (fun k hk=>kernelNodeMean_tendsto Q q F f hQ hF N (p.take k))

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_kernel_strong2 (q:List α→α→ℝ) (a0:α)
    (hq:∀ w a,0≤q w a) (hs:∀ w,∑ a:α,q w a=1)
    (N:ℕ) (F:List α→H) :
    kernelAverage q N [] (fun p=>(kernelTerminalVariation q N F p).toReal^2)≤
      binaryCriticalD*kernelAverage q N [] (fun p=>‖F p‖^2) := by
  obtain ⟨d,hd⟩ := actual_binary_kernel_approx q a0 hq hs
  let Q := fun L:ℕ=>binaryKernel (L+1) (d L)
  have hF (p:List α) : Tendsto (fun j:ℕ=>(kernelTerminalVariation (Q j) N F p).toReal^2)
      atTop (𝓝 ((kernelTerminalVariation q N F p).toReal^2)) :=
    (kernelTerminalVariation_tendsto Q q (fun _=>F) F hd (fun _=>tendsto_const_nhds) N p).pow 2
  have h1 := kernelAverage_tendsto Q q (fun j p=>(kernelTerminalVariation (Q j) N F p).toReal^2)
    (fun p=>(kernelTerminalVariation q N F p).toReal^2) hd hF N []
  have h2 := (tendsto_const_nhds (x:=binaryCriticalD)).mul
    (kernelAverage_tendsto Q q (fun (_:ℕ) p=>‖F p‖^2) (fun p=>‖F p‖^2) hd
      (fun p=>tendsto_const_nhds) N [])
  exact le_of_tendsto_of_tendsto' h1 h2 (fun L=>actual_kernel_dyadic_strong2 (L+1) (by omega) (d L) N F)

end
end R256.Actual

end

/-! ## R256.ActualAtomKernel -/

@[expose] public section

/-! Actual finite measurable atom tree, with exact true measure ratios,
zero-mass fibers, true vector integrals and conditional means. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
variable {Ω:Type*} [MeasurableSpace Ω]
variable {α:Type*} [Fintype α] [DecidableEq α]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def actualAtom (p:Ω→List α) (w:List α) : Set Ω := {x|(p x).take w.length=w}

def actualAtomMass (μ:Measure Ω) (p:Ω→List α) (w:List α) : ℝ :=
  (μ (actualAtom p w)).toReal

def actualAtomKernel (μ:Measure Ω) (p:Ω→List α) (N:ℕ) (a0:α) (w:List α) (a:α) : ℝ :=
  if w.length<N ∧ 0<actualAtomMass μ p w then actualAtomMass μ p (w++[a])/actualAtomMass μ p w
  else if a=a0 then 1 else 0

def actualAtomMean (μ:Measure Ω) (p:Ω→List α) (f:Ω→H) (w:List α) : H :=
  (actualAtomMass μ p w)⁻¹•(∫ x in actualAtom p w,f x ∂μ)

theorem actualAtom_empty (p:Ω→List α) : actualAtom p []=Set.univ := by
  ext x
  simp [actualAtom]

theorem actualAtom_child_subset (p:Ω→List α) (w:List α) (a:α) :
    actualAtom p (w++[a])⊆actualAtom p w := by
  intro x hx
  change (p x).take (w++[a]).length=w++[a] at hx
  have h:=congrArg (List.take w.length) hx
  simpa [actualAtom,List.take_take,min_eq_left,List.take_append_of_le_length] using h

theorem actualAtom_children_disjoint (p:Ω→List α) (w:List α) :
    Pairwise (fun a b:α=>Disjoint (actualAtom p (w++[a])) (actualAtom p (w++[b]))) := by
  intro a b hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  change (p x).take (w++[a]).length=w++[a] at hx
  change (p x).take (w++[b]).length=w++[b] at hy
  simp only [List.length_append,List.length_singleton] at hx hy
  have he : w++[a]=w++[b] := hx.symm.trans hy
  exact hne (List.cons.inj ((List.append_right_inj w).mp he)).1

theorem actualAtom_children_union (p:Ω→List α) (N:ℕ) (hp:∀ x,(p x).length=N)
    (w:List α) (hw:w.length<N) :
    actualAtom p w=⋃ a:α,actualAtom p (w++[a]) := by
  apply le_antisymm
  · intro x hx
    change (p x).take w.length=w at hx
    have hidx : w.length<(p x).length := by rw [hp]; exact hw
    let a:=(p x)[w.length]
    apply Set.mem_iUnion.mpr
    refine ⟨a,?_⟩
    change (p x).take (w++[a]).length=w++[a]
    rw [List.length_append,List.length_singleton,List.take_succ_eq_append_getElem hidx,hx]
  · intro x hx
    obtain ⟨a,ha⟩:=Set.mem_iUnion.mp hx
    exact actualAtom_child_subset p w a ha

theorem actualAtomMass_nonneg (μ:Measure Ω) (p:Ω→List α) (w:List α) :
    0≤actualAtomMass μ p w := ENNReal.toReal_nonneg

theorem actualAtomMass_children_sum (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (N:ℕ) (hp:∀ x,(p x).length=N)
    (hA:∀ w,MeasurableSet (actualAtom p w)) (w:List α) (hw:w.length<N) :
    (∑ a:α,actualAtomMass μ p (w++[a]))=actualAtomMass μ p w := by
  unfold actualAtomMass
  rw [actualAtom_children_union p N hp w hw,measure_iUnion (actualAtom_children_disjoint p w)
    (fun a=>hA (w++[a])),tsum_fintype,ENNReal.toReal_sum (fun a _=>measure_ne_top μ _)]

theorem actualAtomIntegral_children_sum (μ:Measure Ω) (p:Ω→List α) (N:ℕ)
    (hp:∀ x,(p x).length=N) (hA:∀ w,MeasurableSet (actualAtom p w))
    (f:Ω→H) (hf:Integrable f μ) (w:List α) (hw:w.length<N) :
    (∑ a:α,∫ x in actualAtom p (w++[a]),f x ∂μ)=∫ x in actualAtom p w,f x ∂μ := by
  rw [actualAtom_children_union p N hp w hw,
    integral_iUnion (fun a=>hA (w++[a])) (actualAtom_children_disjoint p w) hf.integrableOn,tsum_fintype]

theorem actualAtomKernel_nonneg (μ:Measure Ω) (p:Ω→List α) (N:ℕ) (a0:α) (w:List α) (a:α) :
    0≤actualAtomKernel μ p N a0 w a := by
  unfold actualAtomKernel
  split
  · exact div_nonneg (actualAtomMass_nonneg _ _ _) (actualAtomMass_nonneg _ _ _)
  · split <;> norm_num

theorem actualAtomKernel_sum (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (N:ℕ) (hp:∀ x,(p x).length=N)
    (hA:∀ w,MeasurableSet (actualAtom p w)) (a0:α) (w:List α) :
    (∑ a:α,actualAtomKernel μ p N a0 w a)=1 := by
  unfold actualAtomKernel
  split_ifs with h
  · rw [←Finset.sum_div,actualAtomMass_children_sum μ p N hp hA w h.1]
    exact div_self h.2.ne'
  · simp

theorem actualAtomMass_zero_measure (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (w:List α) (h:actualAtomMass μ p w=0) :
    μ (actualAtom p w)=0 := by
  unfold actualAtomMass at h
  rw [←ENNReal.ofReal_toReal (measure_ne_top μ _),h,ENNReal.ofReal_zero]

theorem actualAtomMean_mass (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (f:Ω→H) (w:List α) :
    actualAtomMass μ p w•actualAtomMean μ p f w=∫ x in actualAtom p w,f x ∂μ := by
  by_cases h:actualAtomMass μ p w=0
  · rw [h,zero_smul,setIntegral_measure_zero f (actualAtomMass_zero_measure μ p w h)]
  · simp [actualAtomMean,smul_smul,h]

theorem actualAtomKernel_weighted_average_eq_integral (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (N:ℕ) (hp:∀ x,(p x).length=N)
    (hA:∀ w,MeasurableSet (actualAtom p w)) (a0:α)
    (f:Ω→H) (hf:Integrable f μ) (F:List α→H)
    (hF:∀ w,w.length=N→actualAtomMass μ p w•F w=∫ x in actualAtom p w,f x ∂μ)
    (n:ℕ) (w:List α) (hw:w.length+n=N) :
    actualAtomMass μ p w•kernelAverage (actualAtomKernel μ p N a0) n w F=
      ∫ x in actualAtom p w,f x ∂μ := by
  induction n generalizing w with
  |zero => exact hF w (by simpa using hw)
  |succ n ih=>
    have hlen:w.length<N := by omega
    by_cases hm:actualAtomMass μ p w=0
    · rw [hm,zero_smul,setIntegral_measure_zero f (actualAtomMass_zero_measure μ p w hm)]
    · have hm' : 0<actualAtomMass μ p w := lt_of_le_of_ne (actualAtomMass_nonneg _ _ _) (Ne.symm hm)
      rw [kernelAverage,Finset.smul_sum,←actualAtomIntegral_children_sum μ p N hp hA f hf w hlen]
      apply Finset.sum_congr rfl
      intro a ha
      rw [smul_smul,actualAtomKernel,if_pos ⟨hlen,hm'⟩,
        show actualAtomMass μ p w*(actualAtomMass μ p (w++[a])/actualAtomMass μ p w)=actualAtomMass μ p (w++[a]) by field_simp [hm]]
      exact ih (w++[a]) (by simp; omega)

theorem actualAtomKernel_mean (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (N:ℕ) (hp:∀ x,(p x).length=N)
    (hA:∀ w,MeasurableSet (actualAtom p w)) (a0:α)
    (f:Ω→H) (hf:Integrable f μ) (w:List α) (hw:w.length≤N) (hm:0<actualAtomMass μ p w) :
    kernelNodeMean (actualAtomKernel μ p N a0) N (actualAtomMean μ p f) w=actualAtomMean μ p f w := by
  unfold kernelNodeMean
  have H := actualAtomKernel_weighted_average_eq_integral μ p N hp hA a0 f hf
    (actualAtomMean μ p f) (fun w _=>actualAtomMean_mass μ p f w) (N-w.length) w (by omega)
  calc
    _=(actualAtomMass μ p w)⁻¹•(actualAtomMass μ p w•
      kernelAverage (actualAtomKernel μ p N a0) (N-w.length) w (actualAtomMean μ p f)) := by
      simp [smul_smul,hm.ne']
    _=_ := by rw [H]; rfl

end
end R256.Actual

end

/-! ## R256.ActualAtomAverage -/

@[expose] public section

/-! True finite-prefix atom functions, actual integral decomposition,
a.e. non-null prefixes, and the genuine L² contraction of atom
averaging. No assumed finite conditional law. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
variable {Ω:Type*} [MeasurableSpace Ω]
variable {α:Type*} [Fintype α] [DecidableEq α]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem actualAtom_prefix_partition (p:Ω→List α) (k:ℕ)
    (hp:∀ x,k≤(p x).length) :
    (⋃ w:List.Vector α k,actualAtom p w.val)=Set.univ := by
  ext x
  constructor
  · intro; trivial
  · intro _
    let w:List.Vector α k:=⟨(p x).take k,by rw [List.length_take,min_eq_left (hp x)]⟩
    exact mem_iUnion.mpr ⟨w,by simp [actualAtom,w]⟩

theorem actualAtom_prefix_disjoint (p:Ω→List α) (k:ℕ) :
    Pairwise (fun a b:List.Vector α k=>Disjoint (actualAtom p a.val) (actualAtom p b.val)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro x hx hy
  change (p x).take a.val.length=a.val at hx
  change (p x).take b.val.length=b.val at hy
  rw [a.property] at hx
  rw [b.property] at hy
  exact hab (Subtype.ext (hx.symm.trans hy))

theorem actualAtom_prefix_eq_sum (p:Ω→List α) (k:ℕ)
    (hp:∀ x,k≤(p x).length) (F:List α→H) :
    (fun x=>F ((p x).take k))=
      fun x=>∑ w:List.Vector α k,(actualAtom p w.val).indicator (fun _=>F w.val) x := by
  funext x
  let w:List.Vector α k:=⟨(p x).take k,by rw [List.length_take,min_eq_left (hp x)]⟩
  have hw:x∈actualAtom p w.val := by simp [actualAtom,w]
  rw [Finset.sum_eq_single w]
  · rw [Set.indicator_of_mem hw]
  · intro a ha hne
    apply Set.indicator_of_notMem
    intro hx
    have H:=actualAtom_prefix_disjoint p k hne
    exact Set.disjoint_left.mp H hx hw
  · simp

theorem actualAtom_prefix_integrable (μ:Measure Ω) [IsFiniteMeasure μ] (p:Ω→List α) (k:ℕ)
    (hp:∀ x,k≤(p x).length) (hA:∀ w,MeasurableSet (actualAtom p w)) (F:List α→H) :
    Integrable (fun x=>F ((p x).take k)) μ := by
  rw [actualAtom_prefix_eq_sum p k hp F]
  exact integrable_finsetSum _ (fun w _=>(integrable_const _).indicator (hA w.val))

theorem actualAtom_prefix_integral (μ:Measure Ω) [IsFiniteMeasure μ] (p:Ω→List α) (k:ℕ)
    (hp:∀ x,k≤(p x).length) (hA:∀ w,MeasurableSet (actualAtom p w)) (F:List α→H) :
    ∫ x,F ((p x).take k) ∂μ=∑ w:List.Vector α k,actualAtomMass μ p w.val•F w.val := by
  rw [actualAtom_prefix_eq_sum p k hp F,integral_finsetSum _
    (fun w _=>(integrable_const (F w.val)).indicator (hA w.val))]
  apply Finset.sum_congr rfl
  intro w hw
  rw [integral_indicator (hA w.val),setIntegral_const,measureReal_def]
  rfl

theorem actualAtom_prefix_mass_pos_ae (μ:Measure Ω) [IsFiniteMeasure μ] (p:Ω→List α) (k:ℕ)
    (hp:∀ x,k≤(p x).length) :
    ∀ᵐ x ∂μ,0<actualAtomMass μ p ((p x).take k) := by
  rw [ae_iff]
  apply measure_mono_null (t:=⋃ w:List.Vector α k,if actualAtomMass μ p w.val=0 then actualAtom p w.val else ∅)
  · intro x hx
    change ¬0<actualAtomMass μ p ((p x).take k) at hx
    let w:List.Vector α k:=⟨(p x).take k,by rw [List.length_take,min_eq_left (hp x)]⟩
    have hzero : actualAtomMass μ p w.val=0 := le_antisymm (le_of_not_gt hx) (actualAtomMass_nonneg _ _ _)
    apply mem_iUnion.mpr
    refine ⟨w,?_⟩
    rw [if_pos hzero]
    simp [actualAtom,w]
  · apply measure_iUnion_null
    intro w
    split_ifs with h
    · exact actualAtomMass_zero_measure μ p w.val h
    · simp

theorem actualAtomKernel_integral_label (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (N:ℕ) (hp:∀ x,(p x).length=N)
    (hA:∀ w,MeasurableSet (actualAtom p w)) (a0:α) (F:List α→H) :
    actualAtomMass μ p []•kernelAverage (actualAtomKernel μ p N a0) N [] F=
      ∫ x,F (p x) ∂μ := by
  have htake (x:Ω) : (p x).take N=p x := List.take_of_length_le (hp x).le
  have hf : Integrable (fun x=>F (p x)) μ := by
    simpa only [htake] using actualAtom_prefix_integrable μ p N (fun x=>(hp x).ge) hA F
  have H := actualAtomKernel_weighted_average_eq_integral μ p N hp hA a0
    (fun x=>F (p x)) hf F ?_ N [] (by simp)
  · rwa [actualAtom_empty,setIntegral_univ] at H
  · intro w hw
    change μ.real (actualAtom p w)•F w=∫ x in actualAtom p w,F (p x) ∂μ
    rw [←setIntegral_const]
    apply setIntegral_congr_fun (hA w)
    intro x hx
    change (p x).take w.length=w at hx
    rw [hw,htake] at hx
    change F w=F (p x)
    rw [hx]

theorem actualAtomMean_sq_weight_le (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (w:List α) (f:Ω→H) (hf:MemLp f 2 μ) :
    actualAtomMass μ p w*‖actualAtomMean μ p f w‖^2≤
      ∫ x in actualAtom p w,‖f x‖^2 ∂μ := by
  let ν:=μ.restrict (actualAtom p w)
  let mass0 : ℝ := actualAtomMass μ p w
  have hm0 : 0 ≤ mass0 := actualAtomMass_nonneg _ _ _
  by_cases hm:mass0=0
  · change mass0*‖actualAtomMean μ p f w‖^2≤_
    rw [hm,zero_mul]
    exact integral_nonneg (fun _=>sq_nonneg _)
  · have hm' : 0 < mass0 := lt_of_le_of_ne hm0 (Ne.symm hm)
    have hfν : MemLp f 2 ν := hf.restrict _
    have hnorm : ‖∫ x,f x ∂ν‖≤∫ x,‖f x‖ ∂ν := norm_integral_le_integral_norm _
    have H := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=ν) (p:=2) (q:=2)
      (by rw [Real.holderConjugate_iff]; norm_num : (2:ℝ).HolderConjugate 2)
      (Eventually.of_forall (fun x=>norm_nonneg (f x))) (Eventually.of_forall (fun _=>(zero_le_one:0≤(1:ℝ))))
      (show MemLp (fun x=>‖f x‖) (ENNReal.ofReal 2) ν by simpa using hfν.norm)
      (memLp_const (1:ℝ))
    simp only [mul_one,Real.rpow_two,Real.one_rpow,integral_const,smul_eq_mul,mul_one] at H
    have hmass : ν.real univ=mass0 := by simp [ν,mass0,actualAtomMass,measureReal_def]
    rw [hmass,one_pow,mul_one] at H
    let I:=∫ x,‖f x‖^2 ∂ν
    change (∫ x,‖f x‖ ∂ν)≤I ^ ((1:ℝ)/2) * mass0 ^ ((1:ℝ)/2) at H
    have hI:0≤I := integral_nonneg (fun _=>sq_nonneg _)
    rw [←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at H
    have hnorm' := hnorm.trans H
    have hsq:=mul_self_le_mul_self (norm_nonneg _) hnorm'
    have he : (Real.sqrt I*Real.sqrt mass0)^2=I*mass0 := by rw [mul_pow,Real.sq_sqrt hI,Real.sq_sqrt hm0]
    rw [←pow_two,←pow_two,he] at hsq
    change mass0*‖mass0⁻¹•(∫ x,f x ∂ν)‖^2≤I
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hm0),mul_pow,inv_pow]
    calc
      _=‖∫ x,f x ∂ν‖^2/mass0 := by field_simp [hm] <;> ring
      _≤I := (div_le_iff₀ hm').mpr hsq

theorem actualAtomMean_sq_integral_le (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (k:ℕ) (hp:∀ x,k≤(p x).length)
    (hA:∀ w,MeasurableSet (actualAtom p w)) (f:Ω→H) (hf:MemLp f 2 μ) :
    (∫ x,‖actualAtomMean μ p f ((p x).take k)‖^2 ∂μ)≤∫ x,‖f x‖^2 ∂μ := by
  rw [actualAtom_prefix_integral μ p k hp hA (fun w=>‖actualAtomMean μ p f w‖^2)]
  simp only [smul_eq_mul]
  apply (Finset.sum_le_sum (fun (w:List.Vector α k) _=>actualAtomMean_sq_weight_le μ p w.val f hf)).trans_eq
  have H := integral_iUnion (s:=fun w:List.Vector α k=>actualAtom p w.val) (f:=fun x=>‖f x‖^2)
    (fun w=>hA w.val) (actualAtom_prefix_disjoint p k)
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).integrableOn
  rw [←tsum_fintype (L:=.unconditional (List.Vector α k)),←H,actualAtom_prefix_partition p k hp,setIntegral_univ]

end
end R256.Actual

end

/-! ## R256.ActualAtomStrong2 -/

@[expose] public section

/-! Exact critical strong L² for the original finite measurable-prefix
atom means of an arbitrary actual square-integrable Hilbert input. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000
variable {Ω:Type*} [MeasurableSpace Ω]
variable {α:Type*} [Fintype α] [DecidableEq α]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_atom_strong2 (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (N:ℕ) (hp:∀ x,(p x).length=N)
    (hA:∀ w,MeasurableSet (actualAtom p w)) (a0:α)
    (f:Ω→H) (hf:MemLp f 2 μ) :
    (∫ x,(finiteLuxReal (fun k=>actualAtomMean μ p f ((p x).take k)) N)^2 ∂μ)≤
      binaryCriticalD*∫ x,‖f x‖^2 ∂μ := by
  let q:=actualAtomKernel μ p N a0
  let F:=actualAtomMean μ p f
  let G:=fun r=>(kernelTerminalVariation q N F r).toReal^2
  let K:=fun r=>‖F r‖^2
  let massR:=actualAtomMass μ p []
  have H := actual_kernel_strong2 q a0
    (actualAtomKernel_nonneg μ p N a0) (actualAtomKernel_sum μ p N hp hA a0) N F
  have H' := mul_le_mul_of_nonneg_left H (actualAtomMass_nonneg μ p [])
  change massR * kernelAverage q N [] G ≤ massR * (binaryCriticalD*kernelAverage q N [] K) at H'
  rw [show massR * (binaryCriticalD*kernelAverage q N [] K)=binaryCriticalD*(massR * kernelAverage q N [] K) by ring] at H'
  have hG := actualAtomKernel_integral_label μ p N hp hA a0 G
  have hK := actualAtomKernel_integral_label μ p N hp hA a0 K
  change massR * kernelAverage q N [] G=∫ x,G (p x) ∂μ at hG
  change massR * kernelAverage q N [] K=∫ x,K (p x) ∂μ at hK
  rw [hG,hK] at H'
  have hmass : ∀ᵐ x ∂μ,∀ k≤N,0 < actualAtomMass μ p ((p x).take k) := by
    apply ae_all_iff.mpr
    intro k
    by_cases hk:k≤N
    · exact (actualAtom_prefix_mass_pos_ae μ p k (fun x=>by rw [hp]; exact hk)).mono (fun _ h _=>h)
    · exact Eventually.of_forall (fun _ h=>False.elim (hk h))
  have hf1 : Integrable f μ := (memLp_one_iff_integrable.mp (hf.mono_exponent one_le_two))
  have hpath : (fun x=>G (p x))=ᵐ[μ] fun x=>(finiteLuxReal (fun k=>actualAtomMean μ p f ((p x).take k)) N)^2 := by
    filter_upwards [hmass] with x hx
    have hm (k:ℕ) (hk:k≤N) : kernelNodeMean q N F ((p x).take k)=actualAtomMean μ p f ((p x).take k) := by
      apply actualAtomKernel_mean μ p N hp hA a0 f hf1 _ ?_ (hx k hk)
      exact (List.length_take_le _ _).trans hk
    dsimp [G,kernelTerminalVariation,finiteLuxReal]
    rw [discreteIntervalLux_congr_on orliczPsi _ _ (a:=0) (b:=N) (fun k hk=>hm k hk.2)]
  rw [integral_congr_ae hpath] at H'
  have hI := actualAtomMean_sq_integral_le μ p N (fun x=>(hp x).ge) hA f hf
  have htake (x:Ω) : (p x).take N=p x := List.take_of_length_le (hp x).le
  simp only [htake] at hI
  exact H'.trans (mul_le_mul_of_nonneg_left hI binaryCriticalD_nonneg)

end
end R256.Actual

end

/-! ## R256.ActualSimpleLabels -/

@[expose] public section

/-! All finitely many original adapted simple functions encoded as
one finite alphabet. True prefix atoms are measurable at the latest
revealed filtration time, and the corresponding simple function is
constant on each of its own prefix atoms. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
variable {Ω:Type*} {H:Type*}
variable {N:ℕ} {m:ℕ→MeasurableSpace Ω}
variable (g:∀ i:Fin (N+1),@SimpleFunc Ω (m i.val) H)

abbrev SimpleLabel := Σ i:Fin (N+1),(@SimpleFunc.range Ω H (m i.val) (g i))

def adaptedSimpleValue (i:Fin (N+1)) (x:Ω) : H := @SimpleFunc.toFun Ω (m i.val) H (g i) x

def simpleLabelAt (i:Fin (N+1)) (x:Ω) : SimpleLabel g :=
  ⟨i,⟨adaptedSimpleValue g i x,@SimpleFunc.mem_range_self Ω H (m i.val) (g i) x⟩⟩

def simpleLabelPath (x:Ω) : List (SimpleLabel g) :=
  List.ofFn (fun i=>simpleLabelAt g i x)

theorem simpleLabelPath_length (x:Ω) : (simpleLabelPath g x).length=N+1 := List.length_ofFn

theorem simpleLabelAt_value (i:Fin (N+1)) (x:Ω) :
    (simpleLabelAt g i x).2.val=adaptedSimpleValue g i x := rfl

theorem simpleLabelAt_measurable_eq (i:Fin (N+1)) (a:SimpleLabel g) :
    MeasurableSet[m i.val] {x|simpleLabelAt g i x=a} := by
  rcases a with ⟨j,y⟩
  by_cases h:i=j
  · subst j
    have heq : {x|simpleLabelAt g i x=⟨i,y⟩}=(adaptedSimpleValue g i)⁻¹' {y.val} := by
      ext x
      change simpleLabelAt g i x=⟨i,y⟩↔adaptedSimpleValue g i x=y.val
      constructor
      · intro h
        exact congrArg (fun a:SimpleLabel g=>a.2.val) h
      · intro h
        unfold simpleLabelAt
        congr 1
        exact Subtype.ext h
    rw [heq]
    exact @SimpleFunc.measurableSet_fiber Ω H (m i.val) (g i) y.val
  · have H : {x|simpleLabelAt g i x=⟨j,y⟩}=(∅:Set Ω) := by
      ext x
      simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      intro he
      exact h (congrArg Sigma.fst he)
    rw [H]
    exact @MeasurableSet.empty Ω (m i.val)

theorem simpleLabelAtom_eq_iInter (w:List (SimpleLabel g)) (hw:w.length≤N+1) :
    actualAtom (simpleLabelPath g) w=
      ⋂ i:Fin w.length,{x|simpleLabelAt g ⟨i.val,i.isLt.trans_le hw⟩ x=w.get i} := by
  ext x
  constructor
  · intro hx
    change (simpleLabelPath g x).take w.length=w at hx
    apply mem_iInter.mpr
    intro i
    have hi : i.val<((simpleLabelPath g x).take w.length).length := by rw [hx]; exact i.isLt
    have H := congrArg (fun l:List (SimpleLabel g)=>l[i.val]?) hx
    change ((simpleLabelPath g x).take w.length)[i.val]?=w[i.val]? at H
    rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem i.isLt,Option.some.injEq,
      List.getElem_take] at H
    simpa only [simpleLabelPath,List.getElem_ofFn,List.get_eq_getElem,Set.mem_ofPred_eq] using H
  · intro hx
    change (simpleLabelPath g x).take w.length=w
    apply List.ext_getElem (by rw [List.length_take,simpleLabelPath_length,min_eq_left hw])
    intro i h1 h2
    rw [List.getElem_take]
    have H:=mem_iInter.mp hx (⟨i,h2⟩:Fin w.length)
    simpa only [simpleLabelPath,List.getElem_ofFn,List.get_eq_getElem,Set.mem_ofPred_eq] using H

theorem simpleLabelAtom_measurable (hm:Monotone m) (k:ℕ) (hk:k≤N) (w:List (SimpleLabel g))
    (hw:w.length≤k+1) :
    MeasurableSet[m k] (actualAtom (simpleLabelPath g) w) := by
  rw [simpleLabelAtom_eq_iInter g w (by omega)]
  apply MeasurableSet.iInter
  intro i
  exact hm (show i.val≤k by omega) _ (simpleLabelAt_measurable_eq g ⟨i.val,by omega⟩ (w.get i))

theorem simpleLabelAt_constant_on_prefix (i:Fin (N+1)) (x y:Ω)
    (hy:y∈actualAtom (simpleLabelPath g) ((simpleLabelPath g x).take (i.val+1))) :
    adaptedSimpleValue g i y=adaptedSimpleValue g i x := by
  have hn (z:Ω) : ((simpleLabelPath g z).take (i.val+1)).length=i.val+1 := by
    rw [List.length_take,simpleLabelPath_length,min_eq_left (by omega)]
  change (simpleLabelPath g y).take ((simpleLabelPath g x).take (i.val+1)).length=
    (simpleLabelPath g x).take (i.val+1) at hy
  rw [hn] at hy
  have he:=congrArg (fun l:List (SimpleLabel g)=>l[i.val]?) hy
  have H (z:Ω) : ((simpleLabelPath g z).take (i.val+1))[i.val]?=
      some (simpleLabelAt g i z) := by
    rw [List.getElem?_eq_getElem (by rw [hn]; omega),List.getElem_take]
    simp only [simpleLabelPath,List.getElem_ofFn]
  change ((simpleLabelPath g y).take (i.val+1))[i.val]?=((simpleLabelPath g x).take (i.val+1))[i.val]? at he
  rw [H y,H x,Option.some.injEq] at he
  exact congrArg (fun a:SimpleLabel g=>a.2.val) he

end
end R256.Actual

end

/-! ## R256.ActualAtomProjectionError -/

@[expose] public section

/-! Actual finite atom means approximate an original conditional
expectation whenever the approximating simple function is constant
on its own atom, which is measurable at the true filtration level. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
variable {Ω:Type*} [m0:MeasurableSpace Ω]
variable {α:Type*} [Fintype α] [DecidableEq α]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem actualAtomMean_memLp (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (k:ℕ) (hp:∀ x,k≤(p x).length)
    (hA:∀ w,MeasurableSet (actualAtom p w)) (f:Ω→H) :
    MemLp (fun x=>actualAtomMean μ p f ((p x).take k)) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm
    (actualAtom_prefix_integrable μ p k hp hA (actualAtomMean μ p f)).1).mpr
  exact actualAtom_prefix_integrable μ p k hp hA (fun w=>‖actualAtomMean μ p f w‖^2)

theorem actualAtomMean_sub (μ:Measure Ω)
    (p:Ω→List α) (f g:Ω→H) (hf:Integrable f μ) (hg:Integrable g μ) (w:List α) :
    actualAtomMean μ p (fun x=>f x-g x) w=
      actualAtomMean μ p f w-actualAtomMean μ p g w := by
  unfold actualAtomMean
  rw [integral_sub hf.integrableOn hg.integrableOn,smul_sub]

theorem actualAtomMean_of_constant (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (w:List α) (hA:MeasurableSet (actualAtom p w))
    (g:Ω→H) (c:H) (h0:0<actualAtomMass μ p w) (hc:∀ y∈actualAtom p w,g y=c) :
    actualAtomMean μ p g w=c := by
  unfold actualAtomMean
  rw [setIntegral_congr_fun hA hc,setIntegral_const,←show actualAtomMass μ p w=μ.real (actualAtom p w) from rfl,smul_smul]
  simp [h0.ne']

theorem actual_atom_projection_error (μ:Measure Ω) [IsFiniteMeasure μ]
    (p:Ω→List α) (k:ℕ) (hp:∀ x,k≤(p x).length)
    (hA:∀ w,MeasurableSet (actualAtom p w)) (m:MeasurableSpace Ω) (hm:m ≤ m0)
    (hAm:∀ x,MeasurableSet[m] (actualAtom p ((p x).take k)))
    (f g:Ω→H) (hf:MemLp f 2 μ) (hg:MemLp g 2 μ)
    (hconst:∀ x y, y∈actualAtom p ((p x).take k) → g y = g x) :
    (∫ x,‖@actualAtomMean Ω m0 α H _ _ μ p f ((p x).take k)-μ[f|m] x‖^2 ∂μ)
      ≤4*∫ x,‖μ[f|m] x-g x‖^2 ∂μ := by
  letI : MeasurableSpace Ω := m0
  let M:=μ[f|m]
  let A:=fun x=>actualAtomMean μ p f ((p x).take k)
  let B:=fun x=>actualAtomMean μ p (fun y=>M y-g y) ((p x).take k)
  have hM:MemLp M 2 μ := hf.condExp one_le_two
  have hA2 : MemLp A 2 μ := actualAtomMean_memLp μ p k hp hA f
  have hB2 : MemLp B 2 μ := actualAtomMean_memLp μ p k hp hA (fun y=>M y-g y)
  have hint (h:Ω→H) (hh:MemLp h 2 μ) : Integrable (fun x=>‖h x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
  have hL1 (h:Ω→H) (hh:MemLp h 2 μ) : Integrable h μ :=
    memLp_one_iff_integrable.mp (hh.mono_exponent one_le_two)
  have he : ∀ᵐ x ∂μ,A x-M x=B x+(g x-M x) := by
    filter_upwards [actualAtom_prefix_mass_pos_ae μ p k hp] with x hx
    let w:=(p x).take k
    have Hf : actualAtomMean μ p f w=actualAtomMean μ p M w := by
      unfold actualAtomMean
      rw [setIntegral_condExp hm (hL1 f hf) (hAm x)]
    have Hg := actualAtomMean_of_constant μ p w (hA w) g (g x) hx (hconst x)
    have HB := actualAtomMean_sub μ p M g (hL1 M hM) (hL1 g hg) w
    rw [Hg,←Hf] at HB
    change A x-M x=actualAtomMean μ p (fun y=>M y-g y) w+(g x-M x)
    rw [HB]
    change actualAtomMean μ p f w-M x=_ 
    abel
  have hpoint : ∀ᵐ x ∂μ,‖A x-M x‖^2≤2*‖B x‖^2+2*‖g x-M x‖^2 := by
    filter_upwards [he] with x hx
    rw [hx]
    have H:=norm_add_le (B x) (g x-M x)
    have HH:=mul_self_le_mul_self (norm_nonneg _) H
    nlinarith [sq_nonneg (‖B x‖-‖g x-M x‖)]
  have hR : (∫ x,‖A x-M x‖^2 ∂μ)≤∫ x,2*‖B x‖^2+2*‖g x-M x‖^2 ∂μ :=
    integral_mono_ae (hint _ (hA2.sub hM)) (((hint _ hB2).const_mul 2).add ((hint _ (hg.sub hM)).const_mul 2)) hpoint
  have hadd : (∫ x,2*‖B x‖^2+2*‖g x-M x‖^2 ∂μ)=
      (∫ x,2*‖B x‖^2 ∂μ)+(∫ x,2*‖g x-M x‖^2 ∂μ) :=
    integral_add ((hint _ hB2).const_mul 2) ((hint _ (hg.sub hM)).const_mul 2)
  rw [hadd,integral_const_mul,integral_const_mul] at hR
  have hBB := actualAtomMean_sq_integral_le μ p k hp hA (fun y=>M y-g y) (hM.sub hg)
  have hrev : (∫ x,‖g x-M x‖^2 ∂μ)=∫ x,‖M x-g x‖^2 ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun x=>by change ‖g x-M x‖^2=‖M x-g x‖^2; rw [norm_sub_rev])
  rw [hrev] at hR
  change (∫ x,‖A x-M x‖^2 ∂μ)≤4*∫ x,‖M x-g x‖^2 ∂μ
  exact hR.trans (by dsimp [B] at *; linarith)

end
end R256.Actual

end

/-! ## R256.ActualCondExpSimple -/

@[expose] public section

/-! Actual L² conditional expectations approximated by genuine finite
simple functions measurable at the same original filtration level.
Trimmed measure is used only for the approximation; error is returned
to the original probability space. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {Ω:Type*} [m0:MeasurableSpace Ω]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The extended norm is infinite for a function having no strongly measurable representative. -/
theorem actual_L2_lintegral (μ : Measure Ω) (f : Ω → H) :
    (if AEStronglyMeasurable f μ then ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ else ⊤) =
      (eLpNorm f 2 μ) ^ 2 := by
  by_cases hm : AEStronglyMeasurable f μ
  · rw [if_pos hm, eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hm]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    norm_num only [ENNReal.toReal_ofNat]
    simpa only [ENNReal.rpow_two] using
      (lintegral_rpow_eNorm_eq_rpow_eLpNorm' (μ := μ) (f := f) (q := 2) (by norm_num))
  · simp [hm, eLpNorm_of_not_aestronglyMeasurable hm]

/-- The L² input supplies the measurability needed in the extended norm identity. -/
theorem actual_L2_square_integral (μ:Measure Ω) (f:Ω→H) (hf:MemLp f 2 μ) :
    ENNReal.ofReal (∫ x,‖f x‖^2 ∂μ)=(eLpNorm f 2 μ)^2 := by
  rw [ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
    (Eventually.of_forall (fun _ => sq_nonneg _)), ← actual_L2_lintegral μ f,
    if_pos hf.aestronglyMeasurable]

theorem actual_condExp_simple_L2_approx (μ:Measure Ω) [IsFiniteMeasure μ]
    (m:MeasurableSpace Ω) (hm:m ≤ m0) (f:Ω→H) (hf:MemLp f 2 μ)
    {ε:ℝ} (hε:0 < ε) :
    ∃ g:@SimpleFunc Ω m H,
      MemLp (@SimpleFunc.toFun Ω m H g) 2 μ ∧
      (∫ x,‖μ[f|m] x-@SimpleFunc.toFun Ω m H g x‖^2 ∂μ)≤ε^2 := by
  let M:=μ[f|m]
  have hM:MemLp M 2 μ := hf.condExp one_le_two
  have hMs:StronglyMeasurable[m] M := stronglyMeasurable_condExp
  let ν:=μ.trim hm
  have hMt:MemLp M 2 ν := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0), eLpNorm_trim hm hMs]
    exact hM.eLpNorm_lt_top
  obtain ⟨g,hg,hgP⟩ := hMt.exists_simpleFunc_eLpNorm_sub_lt (by norm_num : (2:ℝ≥0∞)≠⊤)
    (ε:=ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε).ne'
  let g' := @SimpleFunc.toFun Ω m H g
  have hgS : StronglyMeasurable[m] g' := @SimpleFunc.stronglyMeasurable Ω H m _ g
  have hgLp : MemLp g' 2 μ := memLp_of_memLp_trim hm hgP
  have hErr : eLpNorm (M-g') 2 μ<ENNReal.ofReal ε := by
    rw [←eLpNorm_trim hm (hMs.sub hgS)]
    exact hg
  have HH := pow_le_pow_left' hErr.le 2
  have heq := actual_L2_square_integral (m0:=m0) μ (M-g') (hM.sub hgLp)
  rw [←heq,←ENNReal.ofReal_pow hε.le] at HH
  exact ⟨g,hgLp,(ENNReal.ofReal_le_ofReal_iff (sq_nonneg ε)).mp HH⟩

end
end R256.Actual

end

/-! ## R256.ActualFiniteLuxL2 -/

@[expose] public section

/-! Genuine finite-path measurable critical variation and squared L²
continuity under endpoint perturbations, with no stochastic premise. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
variable {Ω:Type*} [MeasurableSpace Ω]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem finiteLuxReal_measurable (m:ℕ→Ω→H) (hm:∀ k,Measurable (m k)) (N:ℕ) :
    Measurable (fun x=>finiteLuxReal (fun k=>m k x) N) := by
  unfold finiteLuxReal
  apply Measurable.ennreal_toReal
  unfold discreteIntervalLux
  apply Measurable.iSup
  intro n
  apply Measurable.iSup
  intro π
  by_cases hπ : StrictMono π ∧ ∀ i,π i∈Icc (0:ℕ) N
  · simpa [hπ,psiAlpha_one_eq] using measurable_luxPartition_PsiAlpha (α:=1) (by norm_num) m π hm
  · simp only [if_neg hπ]; exact measurable_const

theorem finiteLuxReal_le_total (m:ℕ→H) (N:ℕ) :
    finiteLuxReal m N≤∑ k∈Finset.range N,‖m (k+1)-m k‖ := by
  unfold finiteLuxReal
  have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top (discreteIntervalLux_le_totalVariation m N)
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _=>norm_nonneg _))] at H

theorem finiteLuxReal_memLp (μ:Measure Ω) (m:ℕ→Ω→H) (N:ℕ)
    (hm:∀ k,Measurable (m k)) (hLp:∀ k≤N,MemLp (m k) 2 μ) :
    MemLp (fun x=>finiteLuxReal (fun k=>m k x) N) 2 μ := by
  let G := fun x=>∑ k∈Finset.range N,‖m (k+1) x-m k x‖
  have hG:MemLp G 2 μ := memLp_finsetSum _ (fun k hk=>
    ((hLp (k+1) (by have H:=Finset.mem_range.mp hk; omega)).sub
      (hLp k (Finset.mem_range.mp hk).le)).norm)
  exact hG.mono' (finiteLuxReal_measurable m hm N).aestronglyMeasurable
    (Eventually.of_forall (fun x=>by rw [Real.norm_of_nonneg (finiteLuxReal_nonneg _ _)]; exact finiteLuxReal_le_total _ _))

theorem finiteLuxReal_diff_sq_integral (μ:Measure Ω) (m z:ℕ→Ω→H) (N:ℕ)
    (hm:∀ k,Measurable (m k)) (hz:∀ k,Measurable (z k))
    (hmLp:∀ k≤N,MemLp (m k) 2 μ) (hzLp:∀ k≤N,MemLp (z k) 2 μ)
    {e:ℝ} (he:0≤e)
    (herror:∀ k≤N,(∫ x,‖m k x-z k x‖^2 ∂μ)≤e) :
    (∫ x,(finiteLuxReal (fun k=>m k x) N-finiteLuxReal (fun k=>z k x) N)^2 ∂μ)≤
      4*(N:ℝ)^2*e := by
  let U:=fun x=>finiteLuxReal (fun k=>m k x) N
  let V:=fun x=>finiteLuxReal (fun k=>z k x) N
  let E:=fun k x=>‖m k x-z k x‖^2
  have hU := finiteLuxReal_memLp μ m N hm hmLp
  have hV := finiteLuxReal_memLp μ z N hz hzLp
  have hI (k:ℕ) (hk:k≤N) : Integrable (E k) μ :=
    (memLp_two_iff_integrable_sq_norm ((hmLp k hk).sub (hzLp k hk)).aestronglyMeasurable).mp ((hmLp k hk).sub (hzLp k hk))
  have hUV : Integrable (fun x=>(U x-V x)^2) μ :=
    (memLp_two_iff_integrable_sq (hU.sub hV).aestronglyMeasurable).mp (hU.sub hV)
  have hpoint (x:Ω) : (U x-V x)^2≤(2*(N:ℝ))*∑ k∈Finset.range N,(E (k+1) x+E k x) := by
    let d := fun k=> (m k x-z k x)
    let a := fun k=>‖d (k+1)-d k‖
    have H:=finiteLuxReal_diff (fun k=>m k x) (fun k=>z k x) N
    change |U x-V x|≤∑ k∈Finset.range N,a k at H
    have H0:=mul_self_le_mul_self (abs_nonneg _) H
    rw [←pow_two,sq_abs,←pow_two] at H0
    have HCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun _=>(1:ℝ)) a
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at HCS
    have H2 (k:ℕ) : a k^2≤2*(E (k+1) x+E k x) := by
      have HH:=mul_self_le_mul_self (norm_nonneg (d (k+1)-d k)) (norm_sub_le (d (k+1)) (d k))
      dsimp [a,E]
      nlinarith [sq_nonneg (‖d (k+1)‖-‖d k‖)]
    calc
      _≤(∑ k∈Finset.range N,a k)^2 := H0
      _≤(N:ℝ)*∑ k∈Finset.range N,a k^2 := HCS
      _≤(N:ℝ)*∑ k∈Finset.range N,2*(E (k+1) x+E k x) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _=>H2 k)) (by positivity)
      _=_ := by rw [←Finset.mul_sum]; ring
  have hEI : Integrable (fun x=>∑ k∈Finset.range N,(E (k+1) x+E k x)) μ :=
    integrable_finsetSum (Finset.range N) (fun k hk=>
      (hI (k+1) (by have H:=Finset.mem_range.mp hk; omega)).add (hI k (Finset.mem_range.mp hk).le))
  have HI := integral_mono_ae hUV (hEI.const_mul (2*(N:ℝ))) (Eventually.of_forall hpoint)
  rw [integral_const_mul,integral_finsetSum (f:=fun k x=>E (k+1) x+E k x) _ (fun k hk=>
    (hI (k+1) (by have H:=Finset.mem_range.mp hk; omega)).add (hI k (Finset.mem_range.mp hk).le))] at HI
  apply HI.trans
  have HH : (∑ k∈Finset.range N,∫ x,E (k+1) x+E k x ∂μ)≤∑ k∈Finset.range N,2*e := by
    apply Finset.sum_le_sum
    intro k hk
    have hkn := Finset.mem_range.mp hk
    rw [integral_add (hI (k+1) (by omega)) (hI k hkn.le)]
    exact (add_le_add (herror (k+1) (by omega)) (herror k hkn.le)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left HH (by positivity)).trans_eq ?_
  simp
  ring

theorem actual_square_with_error (x y η:ℝ) (hη:0<η) :
    x^2≤(1+η)*y^2+(1+η⁻¹)*(x-y)^2 := by
  have he : (((1+η)*y^2+(1+η⁻¹)*(x-y)^2)-x^2)*η=(η*y-(x-y))^2 := by
    field_simp [hη.ne'] <;> ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (he.symm ▸ sq_nonneg _) hη)

theorem actual_remove_two_error_parameters (U B C:ℝ)
    (h:∀ η>0,∀ ε>0,U≤(1+η)*B+(1+η⁻¹)*C*ε^2) : U≤B := by
  let e := fun n:ℕ=>1/(n+1:ℝ)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n:ℕ):0<e n := by dsimp [e]; positivity
  have Hη (η:ℝ) (hη:0<η) : U≤(1+η)*B := by
    have H := (tendsto_const_nhds (x:=(1+η)*B)).add (tendsto_const_nhds.mul (he.pow 2) : Tendsto
      (fun n=>(1+η⁻¹)*C*(e n)^2) atTop (𝓝 (((1+η⁻¹)*C)*0^2)))
    have H' : Tendsto (fun n=>(1+η)*B+(1+η⁻¹)*C*(e n)^2) atTop (𝓝 ((1+η)*B)) := by
      simpa using H
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds H' (fun n=>h η hη (e n) (hp n))
  have H : Tendsto (fun n=>(1+e n)*B) atTop (𝓝 B) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add he).mul (tendsto_const_nhds (x:=B))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds H (fun n=>Hη (e n) (hp n))

end
end R256.Actual

end

/-! ## R256.ActualCriticalStrong2 -/

@[expose] public section

/-! Actual arbitrary discrete filtration, finite-horizon strong L²
at the critical Luxemburg gauge, via genuine finite measurable
simple approximation of each conditional mean and exact atom tree
receivers. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
variable {Ω:Type*} [m0:MeasurableSpace Ω]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actualAtom_prefix_measurable {α:Type*} [Fintype α] [DecidableEq α]
    (p:Ω→List α) (k:ℕ) (hp:∀ x,k≤(p x).length)
    (hA:∀ w,MeasurableSet (actualAtom p w)) (F:List α→H) :
    Measurable (fun x=>F ((p x).take k)) := by
  rw [actualAtom_prefix_eq_sum p k hp F]
  exact Finset.measurable_sum _ (fun w _=>measurable_const.indicator (hA w.val))

theorem actual_condExp_finite_simple_receiver (μ:Measure Ω) [IsFiniteMeasure μ] [Nonempty Ω]
    (filt:Filtration ℕ m0) (f:Ω→H) (hf:MemLp f 2 μ) (N:ℕ)
    {ε:ℝ} (hε:0<ε) :
    ∃ z:ℕ→Ω→H,
      (∀ k,Measurable (z k)) ∧ (∀ k≤N,MemLp (z k) 2 μ) ∧
      (∀ k≤N,(∫ x,‖μ[f|filt k] x-z k x‖^2 ∂μ)≤4*ε^2) ∧
      (∫ x,(finiteLuxReal (fun k=>z k x) N)^2 ∂μ)≤binaryCriticalD*∫ x,‖f x‖^2 ∂μ := by
  have hex (i:Fin (N+1)) :
      ∃ g:@SimpleFunc Ω (filt i.val) H,
        MemLp (@SimpleFunc.toFun Ω (filt i.val) H g) 2 μ ∧
          (∫ x,‖μ[f|filt i.val] x-@SimpleFunc.toFun Ω (filt i.val) H g x‖^2 ∂μ)≤ε^2 :=
    actual_condExp_simple_L2_approx μ (filt i.val) (filt.le i.val) f hf hε
  choose g hg using hex
  let α:=SimpleLabel (m:=fun k=>filt k) g
  letI : Fintype α := inferInstance
  letI : DecidableEq α := Classical.decEq _
  let p := simpleLabelPath (m:=fun k=>filt k) g
  have hp (x:Ω) : (p x).length=N+1 := simpleLabelPath_length (m:=fun k=>filt k) g x
  have hA (w:List α) : MeasurableSet (actualAtom p w) := by
    by_cases h:w.length≤N+1
    · exact filt.le N _ (simpleLabelAtom_measurable (m:=fun k=>filt k) g (fun _ _ h=>filt.mono h) N le_rfl w h)
    · have H:actualAtom p w=∅ := by
        ext x
        simp only [actualAtom,mem_setOf_eq,mem_empty_iff_false,iff_false]
        intro he
        have HH:=congrArg List.length he
        rw [List.length_take,hp] at HH
        omega
      rw [H]
      exact MeasurableSet.empty
  let z := fun k x=>actualAtomMean μ p f ((p x).take (min k N+1))
  have hz (k:ℕ) : Measurable (z k) :=
    actualAtom_prefix_measurable p (min k N+1) (fun x=>by rw [hp]; omega) hA _
  have hzLp (k:ℕ) (hk:k≤N) : MemLp (z k) 2 μ :=
    actualAtomMean_memLp μ p (min k N+1) (fun x=>by rw [hp]; omega) hA f
  have hErr (k:ℕ) (hk:k≤N) : (∫ x,‖μ[f|filt k] x-z k x‖^2 ∂μ)≤4*ε^2 := by
    let i:Fin (N+1):=⟨k,by omega⟩
    let b:=adaptedSimpleValue (m:=fun k=>filt k) g i
    have hbLp:MemLp b 2 μ := (hg i).1
    have hbErr : (∫ x,‖μ[f|filt k] x-b x‖^2 ∂μ)≤ε^2 := (hg i).2
    have hAm (x:Ω) : MeasurableSet[filt k] (actualAtom p ((p x).take (k+1))) := by
      apply simpleLabelAtom_measurable (m:=fun k=>filt k) g (fun _ _ h=>filt.mono h) k hk
      exact List.length_take_le _ _
    have hc (x y:Ω) (hy:y∈actualAtom p ((p x).take (k+1))) : b y=b x :=
      simpleLabelAt_constant_on_prefix (m:=fun k=>filt k) g i x y hy
    have H := actual_atom_projection_error μ p (k+1) (fun x=>by rw [hp]; omega) hA
      (filt k) (filt.le k) hAm f b hf hbLp hc
    have H' : (∫ x,‖μ[f|filt k] x-z k x‖^2 ∂μ)=
        ∫ x,‖actualAtomMean μ p f ((p x).take (k+1))-μ[f|filt k] x‖^2 ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x=>by simp only [z,min_eq_left hk]; rw [norm_sub_rev])
    rw [H']
    exact H.trans (mul_le_mul_of_nonneg_left hbErr (by norm_num))
  let y:= fun k x=>actualAtomMean μ p f ((p x).take (min k (N+1)))
  let a0:α:=simpleLabelAt (m:=fun k=>filt k) g ⟨0,by omega⟩ (Classical.choice (inferInstance:Nonempty Ω))
  have hy (k:ℕ) : Measurable (y k) :=
    actualAtom_prefix_measurable p (min k (N+1)) (fun x=>by rw [hp]; exact min_le_right _ _) hA _
  have hyLp (k:ℕ) (hk:k≤N+1) : MemLp (y k) 2 μ :=
    actualAtomMean_memLp μ p (min k (N+1)) (fun x=>by rw [hp]; exact min_le_right _ _) hA f
  have hyInt : Integrable (fun x=>(finiteLuxReal (fun k=>y k x) (N+1))^2) μ :=
    (memLp_two_iff_integrable_sq (finiteLuxReal_memLp μ y (N+1) hy hyLp).aestronglyMeasurable).mp (finiteLuxReal_memLp μ y (N+1) hy hyLp)
  have hzInt : Integrable (fun x=>(finiteLuxReal (fun k=>z k x) N)^2) μ :=
    (memLp_two_iff_integrable_sq (finiteLuxReal_memLp μ z N hz hzLp).aestronglyMeasurable).mp (finiteLuxReal_memLp μ z N hz hzLp)
  have hyBound := actual_atom_strong2 μ p (N+1) hp hA a0 f hf
  have hYE : (∫ x,(finiteLuxReal (fun k=>y k x) (N+1))^2 ∂μ)=
      ∫ x,(finiteLuxReal (fun k=>actualAtomMean μ p f ((p x).take k)) (N+1))^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with x
    unfold finiteLuxReal
    rw [discreteIntervalLux_congr_on orliczPsi _ _ (a:=0) (b:=N+1)]
    intro k hk
    simp [y,min_eq_left hk.2]
  have hZY (x:Ω) : finiteLuxReal (fun k=>z k x) N≤finiteLuxReal (fun k=>y k x) (N+1) := by
    unfold finiteLuxReal
    apply ENNReal.toReal_mono (finiteLux_ne_top _ _)
    apply actual_discreteLux_subsequence_le _ _ (fun k=>k+1) N (N+1)
    · intro i j hij; change i+1<j+1; omega
    · intro k hk; omega
    · intro k hk
      simp [z,y,min_eq_left hk,min_eq_left (show k+1≤N+1 by omega)]
  have hzBound := integral_mono_ae hzInt hyInt
    (Eventually.of_forall (fun x=>pow_le_pow_left₀ (finiteLuxReal_nonneg _ _) (hZY x) 2))
  rw [hYE] at hzBound
  exact ⟨z,hz,hzLp,hErr,hzBound.trans hyBound⟩

theorem actual_critical_strong2_finite_real (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) (f:Ω→H) (hf:MemLp f 2 μ) (N:ℕ) :
    (∫ x,(finiteLuxReal (fun k=>μ[f|filt k] x) N)^2 ∂μ)≤
      binaryCriticalD*∫ x,‖f x‖^2 ∂μ := by
  rcases isEmpty_or_nonempty Ω with h|h
  · letI : IsEmpty Ω:=h
    rw [integral_of_isEmpty,integral_of_isEmpty,mul_zero]
  · letI : Nonempty Ω:=h
    let M := fun k=>μ[f|filt k]
    have hM (k:ℕ) : Measurable (M k) := (stronglyMeasurable_condExp.mono (filt.le k)).measurable
    have hMLp (k:ℕ) (hk:k≤N) : MemLp (M k) 2 μ := hf.condExp one_le_two
    let U:=fun x=>finiteLuxReal (fun k=>M k x) N
    have hU2 := finiteLuxReal_memLp μ M N hM hMLp
    have hUi:Integrable (fun x=>(U x)^2) μ := (memLp_two_iff_integrable_sq hU2.aestronglyMeasurable).mp hU2
    apply actual_remove_two_error_parameters _ _ (16*(N:ℝ)^2)
    intro η hη ε hε
    obtain ⟨z,hz,hzLp,herr,hzb⟩ := actual_condExp_finite_simple_receiver μ filt f hf N hε
    let V:=fun x=>finiteLuxReal (fun k=>z k x) N
    have hV2 := finiteLuxReal_memLp μ z N hz hzLp
    have hVi:Integrable (fun x=>(V x)^2) μ := (memLp_two_iff_integrable_sq hV2.aestronglyMeasurable).mp hV2
    have hUV:Integrable (fun x=>(U x-V x)^2) μ :=
      (memLp_two_iff_integrable_sq (hU2.sub hV2).aestronglyMeasurable).mp (hU2.sub hV2)
    have Hdiff := finiteLuxReal_diff_sq_integral μ M z N hM hz hMLp hzLp
      (e:=4*ε^2) (by positivity) herr
    have H := integral_mono_ae hUi ((hVi.const_mul (1+η)).add (hUV.const_mul (1+η⁻¹)))
      (Eventually.of_forall (fun x=>actual_square_with_error (U x) (V x) η hη))
    change (∫ x,U x^2 ∂μ)≤∫ x,(1+η)*V x^2+(1+η⁻¹)*(U x-V x)^2 ∂μ at H
    have heq : (∫ x,(1+η)*V x^2+(1+η⁻¹)*(U x-V x)^2 ∂μ)=
      (∫ x,(1+η)*V x^2 ∂μ)+(∫ x,(1+η⁻¹)*(U x-V x)^2 ∂μ) := integral_add (hVi.const_mul _) (hUV.const_mul _)
    rw [heq,integral_const_mul,integral_const_mul] at H
    change (∫ x,V x^2 ∂μ)≤_ at hzb
    change (∫ x,(U x-V x)^2 ∂μ)≤_ at Hdiff
    apply H.trans
    have H' := add_le_add (mul_le_mul_of_nonneg_left hzb (by positivity : 0≤1+η))
      (mul_le_mul_of_nonneg_left Hdiff (by positivity : 0≤1+η⁻¹))
    exact H'.trans_eq (by ring)

end
end R256.Actual

end

/-! ## R256.ActualGundyGoodSets -/

@[expose] public section

/-! Direct Hilbert Gundy stopping sets for arbitrary integrable terminal
input and finite horizon. Before a true crossing the conditional norm
is bounded; the crossing layers are disjoint and are measured at the
actual crossed filtration level. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H]

def gundyGood (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a : ℝ) (k : ℕ) : Set Ω :=
  {x|∀ j≤k,μ[fun x=>‖f x‖|filt j] x≤a}

def gundyCross (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a : ℝ) (k : ℕ) : Set Ω :=
  gundyGood μ filt f a k\gundyGood μ filt f a (k+1)

theorem gundyGood_measurable (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a : ℝ) (k : ℕ) :
    MeasurableSet[filt k] (gundyGood μ filt f a k) := by
  have he : gundyGood μ filt f a k=⋂ j:Fin (k+1),{x|μ[fun x=>‖f x‖|filt j.val] x≤a} := by
    ext x
    simp only [gundyGood,mem_setOf_eq,mem_iInter]
    exact ⟨fun h j=>h j.val (Nat.le_of_lt_succ j.isLt),fun h j hj=>h ⟨j,Nat.lt_succ_of_le hj⟩⟩
  rw [he]
  letI : MeasurableSpace Ω := filt k
  exact MeasurableSet.iInter (fun j=>measurableSet_le
    ((stronglyMeasurable_condExp (μ:=μ) (m:=filt j.val) (f:=fun x=>‖f x‖)).mono
      (filt.mono (Nat.le_of_lt_succ j.isLt))).measurable measurable_const)

theorem gundyGood_antitone (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a : ℝ) :
    Antitone (gundyGood μ filt f a) :=
  fun i j hij x hx n hn=>hx n (hn.trans hij)

theorem gundyCross_measurable (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a : ℝ) (k : ℕ) :
    MeasurableSet[filt (k+1)] (gundyCross μ filt f a k) :=
  ((filt.mono (Nat.le_succ k)) _ (gundyGood_measurable μ filt f a k)).diff
      (gundyGood_measurable μ filt f a (k+1))

theorem gundyCross_pairwiseDisjoint (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a : ℝ) :
    Pairwise (Function.onFun Disjoint (gundyCross μ filt f a)) := by
  intro i j hij
  rw [Function.onFun,Set.disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne hij with H|H
  · exact hi.2 (gundyGood_antitone μ filt f a (Nat.succ_le_of_lt H) hj.1)
  · exact hj.2 (gundyGood_antitone μ filt f a (Nat.succ_le_of_lt H) hi.1)

theorem gundyCross_subset_bad (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a : ℝ)
    {N k : ℕ} (hk : k<N) :
    gundyCross μ filt f a k⊆(gundyGood μ filt f a N)ᶜ := by
  intro x hx hb
  exact hx.2 (gundyGood_antitone μ filt f a (Nat.succ_le_of_lt hk) hb)

theorem gundyBad_weak (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0<a) (N:ℕ) :
    μ (gundyGood μ filt f a N)ᶜ≤ENNReal.ofReal ((∫ x,‖f x‖ ∂μ)/a) := by
  have he : (gundyGood μ filt f a N)ᶜ={x|∃ j≤N,a<μ[fun x=>‖f x‖|filt j] x} := by
    ext x
    simp [gundyGood,not_forall,not_le]
  rw [he]
  exact actual_doob_condExp_weak μ filt _ hf.norm (fun _=>norm_nonneg _) N ha

theorem gundyBad_real_measure (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0<a) (N:ℕ) :
    a*(μ (gundyGood μ filt f a N)ᶜ).toReal≤∫ x,‖f x‖ ∂μ := by
  have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top (gundyBad_weak μ filt f hf ha N)
  have hI : 0≤∫ x,‖f x‖ ∂μ := integral_nonneg (fun _=>norm_nonneg _)
  rw [ENNReal.toReal_ofReal (div_nonneg hI ha.le)] at H
  rw [mul_comm]
  exact (le_div_iff₀ ha).1 H

/-- All genuine first-crossing increments, summed over the disjoint
actual crossing layers, have L1 budget at most twice the terminal mass. -/
theorem gundyCross_jump_budget (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0<a) (N:ℕ) :
    (∑ k ∈ Finset.range N,∫ x in gundyCross μ filt f a k,
        ‖μ[f|filt (k+1)] x-μ[f|filt k] x‖ ∂μ)≤2*∫ x,‖f x‖ ∂μ := by
  let A := gundyGood μ filt f a
  let D := gundyCross μ filt f a
  let F := fun n=>μ[fun x=>‖f x‖|filt n]
  let M := fun n=>μ[f|filt n]
  have hD (k:ℕ) : MeasurableSet (D k) := (filt.le (k+1)) _ (gundyCross_measurable μ filt f a k)
  have hM (k:ℕ) := actual_hilbert_condExp_norm_le (E:=H) μ (filt.le k) f hf
  have hI (k:ℕ) : Integrable (M k) μ := integrable_condExp
  have hFi (k:ℕ) : Integrable (F k) μ := integrable_condExp
  have hb (k:ℕ) : (∫ x in D k,‖M (k+1) x-M k x‖ ∂μ)≤
      (∫ x in D k,‖f x‖ ∂μ)+a*(μ (D k)).toReal := by
    have hdom : ∀ᵐ x ∂μ.restrict (D k),‖M (k+1) x-M k x‖≤F (k+1) x+a := by
      filter_upwards [ae_restrict_of_ae (hM (k+1)),ae_restrict_of_ae (hM k),ae_restrict_mem (μ:=μ) (hD k)]
        with x h1 h2 hx
      exact (norm_sub_le _ _).trans (add_le_add h1 (h2.trans (hx.1 k le_rfl)))
    calc
      _ ≤ ∫ x in D k,F (k+1) x+a ∂μ :=
        integral_mono_ae ((hI (k+1)).sub (hI k)).norm.integrableOn ((hFi (k+1)).add (integrable_const a)).integrableOn hdom
      _ = _ := by
        rw [integral_add (hFi (k+1)).integrableOn integrableOn_const,
          setIntegral_condExp (filt.le (k+1)) hf.norm (gundyCross_measurable μ filt f a k),setIntegral_const]
        simp [measureReal_def,smul_eq_mul,mul_comm,D]
  let U := ⋃ k : Fin N,D k.val
  have hU : MeasurableSet U := MeasurableSet.iUnion (fun k=>hD k.val)
  have hd : Pairwise (Function.onFun Disjoint (fun k:Fin N=>D k.val)) :=
    fun i j h=>gundyCross_pairwiseDisjoint μ filt f a (fun H=>h (Fin.ext H))
  have hUb : U⊆(A N)ᶜ := iUnion_subset (fun k=>gundyCross_subset_bad μ filt f a k.isLt)
  have hs1 : (∑ k ∈ Finset.range N,∫ x in D k,‖f x‖ ∂μ)≤∫ x,‖f x‖ ∂μ := by
    rw [←Fin.sum_univ_eq_sum_range (fun k=>∫ x in D k,‖f x‖ ∂μ) N]
    rw [←tsum_fintype (L:=.unconditional (Fin N)),←integral_iUnion (fun k:Fin N=>hD k.val) hd hf.norm.integrableOn,show (⋃ k:Fin N,D k.val)=U from rfl]
    exact setIntegral_le_integral hf.norm (Eventually.of_forall (fun x=>norm_nonneg _))
  have hs2 : (∑ k ∈ Finset.range N,a*(μ (D k)).toReal)≤∫ x,‖f x‖ ∂μ := by
    rw [←Finset.mul_sum,←Fin.sum_univ_eq_sum_range (fun k=>(μ (D k)).toReal) N,
      ←ENNReal.toReal_sum (fun k _=>measure_ne_top μ _),←tsum_fintype (L:=.unconditional (Fin N)),←measure_iUnion hd (fun k=>hD k.val)]
    exact (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hUb)) ha.le).trans
      (gundyBad_real_measure μ filt f hf ha N)
  calc
    _ ≤ ∑ k ∈ Finset.range N,((∫ x in D k,‖f x‖ ∂μ)+a*(μ (D k)).toReal) := Finset.sum_le_sum (fun k _=>hb k)
    _ ≤ _ := by rw [Finset.sum_add_distrib,two_mul]; exact add_le_add hs1 hs2

end
end R256.Actual

end
