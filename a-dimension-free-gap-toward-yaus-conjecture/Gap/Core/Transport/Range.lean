module
public import Gap.Core.Transport.Increment

/-! # Heat mass at a source point and the uniformly admissible central range -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transport
open scoped ENNReal
open YauGap.Comparison YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  {c C T D t l r : ℝ} {Z : ℝ → Amb n → ℝ}
  (S : CommonPhysicalSources hn p h s ι)

/-- A compact positive interval of levels and the explicit admissible time range. -/
structure Range (c C T : ℝ) : Prop where
  hs : 0 < s
  hc : 0 < c
  hcc : c ≤ C
  hT : 0 < T
  hU : 2*T ≤ S.U
  small : C*Real.exp 1920000*(2^52 : ℝ)*T^48 ≤ 1

variable {S} (B : Range S c C T)

include B in
theorem Range.time (ht : t ∈ Ioc 0 T) :
    2*t ≤ S.U ∧ C*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1 :=
  ⟨(mul_le_mul_of_nonneg_left ht.2 (by norm_num : (0:ℝ) ≤ 2)).trans B.hU,
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48)
      (by have := B.hc.trans_le B.hcc; positivity)).trans B.small⟩

include B in
theorem Range.ceiling (ht : t ∈ Ioc 0 T) {x : Amb n}
    (hx : x ∈ centralBand c C s S.scale t) :
    S.scale t x ≤ scaleCeiling s t/2^52 := by
  refine hx.2.trans ?_
  have ht0 := ht.1
  have hC := B.hc.trans_le B.hcc
  have hp := (B.time ht).2
  have hsmall : C*2^52*t^48 ≤ 1 := by
    refine le_trans ?_ hp
    gcongr
    exact le_mul_of_one_le_right hC.le (Real.one_le_exp_iff.mpr (by norm_num))
  unfold scaleCeiling
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^52)).mpr
  apply (le_div_iff₀ (pow_pos ht0 48)).mpr
  linarith only [mul_le_mul_of_nonneg_right hsmall B.hs.le]

def columnMass (C s r : ℝ) := ((3/2:ℝ)*C)*(100/49)*s*r^gainExponent

include B in
theorem Range.column (ht : t ∈ Ioc 0 T) (hr : r ∈ Ioc 0 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hxB : x ∈ centralBand c C s S.scale t) :
    primitiveMass S.law r t x ≤ ENNReal.ofReal (columnMass C s r) := by
  have hu := (B.time ht).1
  have hp := ((S.temporal B.hs hx ht.1 hu).2.2 (B.ceiling ht hxB)).2
  have hs := B.hs
  have ht' := ht.1
  have hC := B.hc.trans_le B.hcc
  have hA : 0 ≤ (3/2:ℝ)*C*s/t := by positivity
  refine (short_bound ht.1 hr hA ?_).trans_eq ?_
  · intro l hl
    have hlU : l ∈ Ioc 0 S.U := ⟨hl.1,by linarith only [hl.2,hu,ht']⟩
    have hd := S.fixedHeat_le_density hs.le hx hlU
    rw [S.density_eq_stressHeat hs.le hlU] at hd
    apply (hd.trans (hp l hl)).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (div_nonneg ht'.le hl.1.le) _)
    apply div_le_div_of_nonneg_right _ ht'.le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hxB.2 (by norm_num)
  · congr 1
    unfold columnMass
    field_simp

end YauGap.Transport
