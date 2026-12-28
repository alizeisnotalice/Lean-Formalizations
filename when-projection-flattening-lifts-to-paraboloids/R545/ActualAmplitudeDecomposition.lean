module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Finset Filter
open scoped ENNReal BigOperators Topology ComplexConjugate
noncomputable section

def actualBandCut (j:ℕ):ℝ:=(1/2:ℝ)^j

def actualAmplitudeLow {X:Type*}(G:X → ℂ)(j:ℕ):X → ℂ :=
  {x|‖G x‖≤actualBandCut j}.indicator G

def actualAmplitudeBand {X:Type*}(G:X → ℂ)(j:ℕ):X → ℂ :=
  fun x=>actualAmplitudeLow G j x-actualAmplitudeLow G (j+1) x

theorem actualBandCut_pos (j:ℕ):0<actualBandCut j:=by unfold actualBandCut;positivity

theorem actualBandCut_next (j:ℕ):actualBandCut j=2*actualBandCut (j+1):=by
  unfold actualBandCut;rw[pow_succ];ring

theorem actualAmplitudeLow_measurable {X:Type*}[MeasurableSpace X](G:X → ℂ)(hG:Measurable G)(j:ℕ):
    Measurable (actualAmplitudeLow G j) :=
  hG.indicator (measurableSet_le hG.norm measurable_const)

theorem actualAmplitudeBand_measurable {X:Type*}[MeasurableSpace X](G:X → ℂ)(hG:Measurable G)(j:ℕ):
    Measurable (actualAmplitudeBand G j) :=
  (actualAmplitudeLow_measurable G hG j).sub (actualAmplitudeLow_measurable G hG (j+1))

theorem actualAmplitudeLow_norm {X:Type*}(G:X → ℂ)(j:ℕ)(x:X):
    ‖actualAmplitudeLow G j x‖≤actualBandCut j := by
  by_cases h:‖G x‖≤actualBandCut j
  · simpa[actualAmplitudeLow,h] using h
  · simp[actualAmplitudeLow,h,(actualBandCut_pos j).le]

theorem actualAmplitudeBand_value {X:Type*}(G:X → ℂ)(j:ℕ)(x:X):
    actualAmplitudeBand G j x=0 ∨
      (actualAmplitudeBand G j x=G x ∧ actualBandCut (j+1)≤‖G x‖ ∧ ‖G x‖≤2*actualBandCut (j+1)) := by
  by_cases h:‖G x‖≤actualBandCut (j+1)
  · have h' : ‖G x‖≤actualBandCut j:=h.trans (by rw [actualBandCut_next j];linarith [actualBandCut_pos (j+1)])
    left;simp[actualAmplitudeBand,actualAmplitudeLow,h,h']
  · by_cases h':‖G x‖≤actualBandCut j
    · right;refine ⟨by simp[actualAmplitudeBand,actualAmplitudeLow,h,h'],(not_le.mp h).le,?_⟩
      rwa [←actualBandCut_next]
    · left;simp[actualAmplitudeBand,actualAmplitudeLow,h,h']

theorem actualAmplitudeBand_range {X:Type*}(G:X → ℂ)(j:ℕ)(x:X):
    actualAmplitudeBand G j x=0 ∨
      (actualBandCut (j+1)≤‖actualAmplitudeBand G j x‖ ∧ ‖actualAmplitudeBand G j x‖≤2*actualBandCut (j+1)) := by
  rcases actualAmplitudeBand_value G j x with h|⟨h,h1,h2⟩
  · exact Or.inl h
  · rw[h];exact Or.inr ⟨h1,h2⟩

theorem actualAmplitudeBand_norm_le {X:Type*}(G:X → ℂ)(j:ℕ)(x:X):
    ‖actualAmplitudeBand G j x‖≤‖G x‖ := by
  rcases actualAmplitudeBand_value G j x with h|⟨h,_,_⟩
  · rw[h,norm_zero];positivity
  · rw[h]

theorem actualAmplitudeBand_outside {X:Type*}(G:X → ℂ)(j:ℕ)(x:X)(h:G x=0):
    actualAmplitudeBand G j x=0 := by
  rcases actualAmplitudeBand_value G j x with H|⟨H,_,_⟩
  · exact H
  · exact H.trans h

theorem actualAmplitudeLow_outside {X:Type*}(G:X → ℂ)(j:ℕ)(x:X)(h:G x=0):
    actualAmplitudeLow G j x=0 := by
  by_cases H:‖G x‖≤actualBandCut j <;> simp[actualAmplitudeLow,H,h]

theorem actualAmplitudeLow_telescoping {X:Type*}(G:X → ℂ)(hG:∀x,‖G x‖≤1)
    (N:ℕ)(x:X):
    G x=(∑j∈range N,actualAmplitudeBand G j x)+actualAmplitudeLow G N x := by
  induction N with
  | zero=>simp [actualAmplitudeLow,actualBandCut,hG x]
  | succ n ih=>
    rw [sum_range_succ,ih]
    unfold actualAmplitudeBand
    abel

def actualDualAmplitude {X:Type*}(q:ℝ)(F:X → ℂ)(B:Set X):X → ℂ :=
  B.indicator (fun x=>F x*((‖F x‖^(q-2):ℝ):ℂ))

theorem actualDualAmplitude_measurable {X:Type*}[MeasurableSpace X]{q:ℝ}(F:X → ℂ)
    (hF:Measurable F)(B:Set X)(hB:MeasurableSet B):Measurable (actualDualAmplitude q F B) :=
  (hF.mul (Complex.continuous_ofReal.measurable.comp (hF.norm.pow_const _))).indicator hB

theorem actualDualAmplitude_outside {X:Type*}(q:ℝ)(F:X → ℂ)(B:Set X)(x:X)(hx:x∉B):
    actualDualAmplitude q F B x=0:=indicator_of_notMem hx _

theorem actualDualAmplitude_norm {X:Type*}{q:ℝ}(hq:2<q)(F:X → ℂ)(B:Set X)(x:X):
    ‖actualDualAmplitude q F B x‖=B.indicator (fun x=>‖F x‖^(q-1)) x := by
  by_cases hx:x∈B
  · rw[actualDualAmplitude,indicator_of_mem hx,indicator_of_mem hx,norm_mul,
      Complex.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc
      _ = ‖F x‖^(1:ℝ)*‖F x‖^(q-2) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by linarith :0≤q-2),show (1:ℝ)+(q-2)=q-1 by ring]
  · rw[actualDualAmplitude,indicator_of_notMem hx,indicator_of_notMem hx,norm_zero]

theorem actualDualAmplitude_norm_le {X:Type*}{q:ℝ}(hq:2<q)(F:X → ℂ)(B:Set X)(hF:∀x,‖F x‖≤1)(x:X):
    ‖actualDualAmplitude q F B x‖≤1 := by
  rw[actualDualAmplitude_norm hq]
  by_cases hx:x∈B
  · rw[indicator_of_mem hx];exact Real.rpow_le_one (norm_nonneg _) (hF x) (by linarith)
  · rw[indicator_of_notMem hx];norm_num

theorem actualDualAmplitude_pair {X:Type*}{q:ℝ}(hq:2<q)(F:X → ℂ)(B:Set X)(x:X):
    F x*conj (actualDualAmplitude q F B x)=((B.indicator (fun x=>‖F x‖^q) x:ℝ):ℂ) := by
  by_cases hx:x∈B
  · rw[actualDualAmplitude,indicator_of_mem hx,indicator_of_mem hx,map_mul,Complex.conj_ofReal,←mul_assoc,
      Complex.mul_conj,←Complex.ofReal_mul]
    congr 1
    rw[Complex.normSq_eq_norm_sq,←Real.rpow_two,←Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by linarith:0≤q-2)]
    congr 1;ring
  · rw[actualDualAmplitude,indicator_of_notMem hx,indicator_of_notMem hx,map_zero,mul_zero,Complex.ofReal_zero]

theorem actualDualAmplitude_power {X:Type*}{q:ℝ}(hq:2<q)(F:X → ℂ)(B:Set X)(x:X):
    ‖actualDualAmplitude q F B x‖^(q/(q-1))=B.indicator (fun x=>‖F x‖^q) x := by
  rw [actualDualAmplitude_norm hq]
  by_cases hx:x∈B
  · rw[indicator_of_mem hx,indicator_of_mem hx,←Real.rpow_mul (norm_nonneg _),
      show (q-1)*(q/(q-1))=q by field_simp [show q-1≠0 by linarith]]
  · rw[indicator_of_notMem hx,indicator_of_notMem hx,Real.zero_rpow (div_ne_zero (by linarith: q≠0) (by linarith:q-1≠0))]

end
end R545.Actual
