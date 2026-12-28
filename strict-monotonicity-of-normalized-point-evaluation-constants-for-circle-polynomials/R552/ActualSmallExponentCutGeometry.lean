module
public import R552.ActualComparisonDomain
public import R552.ActualUniformStrip
public import R552.ActualComparisonSymmetry
public import R552.ActualConformalRectangleMeasure
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

abbrev CapacityCutIndex (n : ℕ) := Fin n ⊕ Bool

def capacityCutQ {n : ℕ} (p : StrictExponent) : CapacityCutIndex n→ℝ
  | .inl _ => p
  | .inr _ => 2

def capacityCutA {n : ℕ} : CapacityCutIndex n→ℝ
  | .inl k => Real.pi+(k.val:ℝ)*(2*Real.pi)
  | .inr false => 0
  | .inr true => -Real.pi

def capacityCutB {n : ℕ} : CapacityCutIndex n→ℝ
  | .inl k => Real.pi+(k.val+1:ℝ)*(2*Real.pi)
  | .inr false => Real.pi
  | .inr true => 0

def capacityCutShift {n : ℕ} (p : StrictExponent) : CapacityCutIndex n→ℝ
  | .inr true => toothPeriod n p
  | _ => 0

def capacityCutL {n : ℕ} (p : StrictExponent) : CapacityCutIndex n→ℝ
  | .inl k => Real.pi+(k.val:ℝ)*uniformPeriod (p:ℝ)
  | .inr false => 0
  | .inr true => toothPeriod n p-Real.pi

def capacityCutR {n : ℕ} (p : StrictExponent) : CapacityCutIndex n→ℝ
  | .inl k => Real.pi+(k.val+1:ℝ)*uniformPeriod (p:ℝ)
  | .inr false => Real.pi
  | .inr true => toothPeriod n p

def capacityCutPhysical {n : ℕ} (p : StrictExponent) (i : CapacityCutIndex n) (z : ℂ) : ℂ :=
  uniformToothMap (capacityCutQ p i) z+(capacityCutShift p i:ℝ)

theorem capacityCutQ_gt_one {n : ℕ} (p : StrictExponent) (i : CapacityCutIndex n) : 1<capacityCutQ p i := by
  rcases i with k|k
  · exact p.2
  · norm_num [capacityCutQ]

theorem capacityCutA_lt_B {n : ℕ} (i : CapacityCutIndex n) :
    capacityCutA i<capacityCutB i := by
  rcases i with k|k
  · simp only [capacityCutA,capacityCutB]
    linarith [Real.pi_pos]
  · cases k <;> simp [capacityCutA,capacityCutB,Real.pi_pos]

theorem capacityCut_left_right_bounds {n : ℕ} (p : StrictExponent) (i : CapacityCutIndex n) :
    0≤capacityCutL p i ∧ capacityCutL p i<capacityCutR p i ∧ capacityCutR p i≤toothPeriod n p := by
  have hp : 0<(p:ℝ) := by linarith [p.2]
  rcases i with k|k
  · have hk : (k.val:ℝ)+1≤n := by exact_mod_cast k.isLt
    have h0 : 0≤(k.val:ℝ) := by positivity
    simp only [capacityCutL,capacityCutR,uniformPeriod]
    rw [actual_toothPeriod_eq]
    constructor
    · positivity
    · constructor
      · linarith [mul_pos Real.pi_pos hp]
      · nlinarith [mul_le_mul_of_nonneg_right hk (show 0≤Real.pi*p by positivity),Real.pi_pos]
  · have hT : 2*Real.pi≤toothPeriod n p := by rw [actual_toothPeriod_eq]; nlinarith [show 0≤Real.pi*(n:ℝ)*p by positivity]
    cases k
    · exact ⟨le_rfl,Real.pi_pos,by change Real.pi≤toothPeriod n p; linarith [Real.pi_pos]⟩
    · exact ⟨by change 0≤toothPeriod n p-Real.pi; linarith [Real.pi_pos],by change toothPeriod n p-Real.pi<toothPeriod n p; linarith [Real.pi_pos],le_rfl⟩

theorem capacityCut_physical_endpoint {n : ℕ} (p : StrictExponent) (i : CapacityCutIndex n) {y : ℝ} (hy : 0<y) :
    (capacityCutPhysical p i ((capacityCutA i:ℂ)+(y:ℂ)*Complex.I)).re=capacityCutL p i ∧
    (capacityCutPhysical p i ((capacityCutB i:ℂ)+(y:ℂ)*Complex.I)).re=capacityCutR p i := by
  have h2 : (1:ℝ)<2 := by norm_num
  rcases i with k|k
  · have hC := uniformToothMap_center p.2 hy
    have hPer (j : ℕ) : (uniformToothMap (p:ℝ) (((Real.pi+(j:ℝ)*(2*Real.pi):ℝ):ℂ)+(y:ℂ)*Complex.I)).re=
        Real.pi+(j:ℝ)*uniformPeriod (p:ℝ) := by
      have he := actual_uniformMap_int_period (p:ℝ) ((Real.pi:ℂ)+(y:ℂ)*Complex.I) (j:ℤ)
      rw [Int.cast_natCast] at he
      have h := congrArg Complex.re he
      simp only [Complex.add_re,Complex.ofReal_re,hC] at h
      rw [show (((Real.pi+(j:ℝ)*(2*Real.pi):ℝ):ℂ)+(y:ℂ)*Complex.I)=
        (Real.pi:ℂ)+(y:ℂ)*Complex.I+((j:ℝ)*(2*Real.pi):ℝ) by push_cast; ring]
      exact h
    constructor
    · simpa [capacityCutPhysical,capacityCutA,capacityCutL,capacityCutQ,capacityCutShift] using hPer k.val
    · simpa [capacityCutPhysical,capacityCutB,capacityCutR,capacityCutQ,capacityCutShift,Nat.cast_add,Nat.cast_one] using hPer (k.val+1)
  · have hC := uniformToothMap_center h2 hy
    have h0 := uniformToothMap_axis h2 hy
    have h0' : (uniformToothMap 2 ((y:ℂ)*Complex.I)).re=0 := by
      rw [h0]; unfold uniformOffset; ring
    have hm : (uniformToothMap 2 ((-Real.pi:ℝ)+(y:ℂ)*Complex.I)).re= -Real.pi := by
      have H := actual_uniformMap_int_period 2 ((Real.pi:ℂ)+(y:ℂ)*Complex.I) (-1:ℤ)
      have hh := congrArg Complex.re H
      simp only [Int.cast_neg,Int.cast_one,neg_mul,one_mul,Complex.add_re,Complex.ofReal_re,hC] at hh
      rw [show ((-Real.pi:ℝ):ℂ)+(y:ℂ)*Complex.I=(Real.pi:ℂ)+(y:ℂ)*Complex.I+(-(2*Real.pi):ℝ) by push_cast; ring]
      rw [hh]; unfold uniformPeriod; ring
    cases k
    · simpa [capacityCutPhysical,capacityCutA,capacityCutB,capacityCutL,capacityCutR,capacityCutQ,capacityCutShift] using And.intro h0' hC
    · simp only [capacityCutPhysical,capacityCutA,capacityCutB,capacityCutL,capacityCutR,capacityCutQ,capacityCutShift,
        Complex.add_re,Complex.ofReal_re,Complex.ofReal_zero,zero_add,h0',hm]
      constructor <;> first | trivial | ring

theorem capacityCut_physical_range {n : ℕ} (p : StrictExponent) (i : CapacityCutIndex n)
    {z : ℂ} (hz : z∈upperHalfPlane) (hx : z.re∈Icc (capacityCutA i) (capacityCutB i)) :
    capacityCutL p i≤(capacityCutPhysical p i z).re ∧ (capacityCutPhysical p i z).re≤capacityCutR p i := by
  have hy : 0<z.im := hz
  let f (x : ℝ) := (capacityCutPhysical p i ((x:ℂ)+(z.im:ℂ)*Complex.I)).re
  have hm : StrictMono f := by
    unfold f capacityCutPhysical
    simp only [Complex.add_re,Complex.ofReal_re]
    exact (uniformToothMap_horizontal_strictMono (capacityCutQ_gt_one p i) hy).add_const _
  have hEnds := capacityCut_physical_endpoint p i hy
  have he : (z.re:ℂ)+(z.im:ℂ)*Complex.I=z := by
    apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  have hl := hm.monotone hx.1
  have hr := hm.monotone hx.2
  unfold f at hl hr
  rw [he,hEnds.1] at hl
  rw [he,hEnds.2] at hr
  exact ⟨hl,hr⟩

theorem capacityCut_width {n : ℕ} (p : StrictExponent) (i : CapacityCutIndex n) :
    (capacityCutB i-capacityCutA i)*uniformSlope (capacityCutQ p i)=capacityCutR p i-capacityCutL p i := by
  rcases i with k|k
  · simp [capacityCutB,capacityCutA,capacityCutQ,capacityCutR,capacityCutL,uniformSlope,uniformPeriod]
    ring
  · cases k <;> simp [capacityCutB,capacityCutA,capacityCutQ,capacityCutR,capacityCutL,uniformSlope] <;> ring

theorem capacityCut_total {n : ℕ} (p : StrictExponent) :
    (∑ i : CapacityCutIndex n,(capacityCutB i-capacityCutA i)*uniformSlope (capacityCutQ p i))=toothPeriod n p := by
  rw [Fintype.sum_sum_type]
  simp only [capacityCutB,capacityCutA,capacityCutQ,uniformSlope]
  have h (k : Fin n) : (Real.pi+(k.val+1:ℝ)*(2*Real.pi)-(Real.pi+(k.val:ℝ)*(2*Real.pi)))*((p:ℝ)/2)=Real.pi*p := by ring
  simp_rw [h]
  rw [Fintype.sum_bool]
  simp [actual_toothPeriod_eq]
  ring

end R552
