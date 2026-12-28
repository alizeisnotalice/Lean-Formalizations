module
public import R552.ActualComparisonSymmetry
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def actualChannelX (p : StrictExponent) (j : ℕ) : ℝ := uniformOffset (p:ℝ)+(j:ℝ)*uniformPeriod (p:ℝ)
def actualUniformChannel (p : StrictExponent) (j : ℕ) (η : ℝ) : ℂ :=
    uniformToothMap (p:ℝ) (((j:ℝ)*(2*Real.pi):ℝ)+(2*Real.pi*η:ℝ)*Complex.I)
def actualComparisonChannel (n : ℕ) (hn : 0<n) (p : StrictExponent) (j : ℕ) (η : ℝ) : ℂ :=
    actualToothInverse n hn p (actualUniformChannel p j η)

theorem actualUniformChannel_re (p : StrictExponent) (j : ℕ) {η : ℝ} (hη : 0<η) :
    (actualUniformChannel p j η).re=actualChannelX p j := by
  unfold actualUniformChannel actualChannelX
  have h := uniformToothMap_channels p.2 (j:ℤ) (by positivity : 0<2*Real.pi*η)
  rw [Int.cast_natCast] at h
  exact h

theorem actualChannelX_bounds {n : ℕ} (p : StrictExponent) {j : ℕ} (hj : 1≤j) (hj' : j≤n) :
    0<actualChannelX p j ∧ actualChannelX p j<toothPeriod n p := by
  have h1 : (1:ℝ)≤j := by exact_mod_cast hj
  have h2 : (j:ℝ)≤n := by exact_mod_cast hj'
  have hp : 1<(p:ℝ) := p.2
  unfold actualChannelX uniformOffset uniformPeriod
  rw [actual_toothPeriod_eq]
  constructor
  · nlinarith [Real.pi_pos,mul_le_mul_of_nonneg_right h1 (by positivity : 0≤Real.pi*(p:ℝ))]
  · nlinarith [Real.pi_pos,mul_le_mul_of_nonneg_right h2 (by positivity : 0≤Real.pi*(p:ℝ))]

theorem actualChannelX_domain {n : ℕ} (p : StrictExponent) {j : ℕ} (hj : 1≤j) (hj' : j≤n)
    {w : ℂ} (hw : w.re=actualChannelX p j) : w∈actualToothDomain n p := by
  have h := actualChannelX_bounds p hj hj'
  have hp : 1<(p:ℝ) := p.2
  have hP : 0<uniformPeriod (p:ℝ) := by unfold uniformPeriod; positivity
  have hT : 0<toothPeriod n p := toothPeriod_pos n p
  intro k l hl
  have hk : (k.val:ℝ)≤n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hk0 : 0≤(k.val:ℝ) := by positivity
  have hsep : Real.pi/2≤|actualChannelX p j-(toothCenter p k.val+(l:ℝ)*toothPeriod n p)| := by
    rcases lt_trichotomy l 0 with H|H|H
    · have hL : (l:ℝ)≤ -1 := by exact_mod_cast (show l≤ -1 by omega)
      have he : toothCenter p k.val+(l:ℝ)*toothPeriod n p≤ -Real.pi := by
        unfold toothCenter; rw [actual_toothPeriod_eq]
        nlinarith [mul_le_mul_of_nonneg_right hL (show 0≤Real.pi*((n:ℝ)*p+2) by positivity),
          mul_le_mul_of_nonneg_left hk (show 0≤Real.pi*(p:ℝ) by positivity)]
      rw [abs_of_pos (by linarith [h.1,Real.pi_pos])]
      linarith [h.1,Real.pi_pos]
    · subst l
      simp only [Int.cast_zero,zero_mul,add_zero]
      have he : actualChannelX p j-toothCenter p k.val=Real.pi*p*((j:ℝ)-k.val-1/2) := by
        unfold actualChannelX uniformOffset uniformPeriod toothCenter; ring
      rw [he,abs_mul,abs_of_pos (by positivity : 0<Real.pi*(p:ℝ))]
      have hhalf : 1/2≤|(j:ℝ)-k.val-1/2| := by
        by_cases H : j≤k.val
        · have H' : (j:ℝ)≤k.val := by exact_mod_cast H
          rw [abs_of_nonpos (by linarith)]; linarith
        · have H' : (k.val:ℝ)+1≤j := by exact_mod_cast (show k.val+1≤j by omega)
          rw [abs_of_nonneg (by linarith)]; linarith
      nlinarith [mul_le_mul_of_nonneg_left hhalf (by positivity : 0≤Real.pi*(p:ℝ)),Real.pi_pos]
    · have hL : (1:ℝ)≤l := by exact_mod_cast (show 1≤l by omega)
      have he : toothPeriod n p+Real.pi≤toothCenter p k.val+(l:ℝ)*toothPeriod n p := by
        unfold toothCenter
        nlinarith [mul_le_mul_of_nonneg_right hL hT.le,mul_nonneg (show 0≤Real.pi*(p:ℝ) by positivity) hk0]
      rw [abs_of_neg (by linarith [h.2,Real.pi_pos])]
      linarith [h.2,Real.pi_pos]
  have hh := hl.1
  change |w.re-(toothCenter p k.val+(l:ℝ)*toothPeriod n p)|<Real.pi/2 at hh
  rw [hw] at hh
  exact (not_lt_of_ge hsep) hh

theorem actualComparisonChannel_domain {n : ℕ} (p : StrictExponent) {j : ℕ} (hj : 1≤j) (hj' : j≤n)
    {η : ℝ} (hη : 0<η) : actualUniformChannel p j η∈actualToothDomain n p :=
  actualChannelX_domain p hj hj' (actualUniformChannel_re p j hη)

theorem actualComparisonChannel_upper {n : ℕ} (hn : 0<n) (p : StrictExponent) {j : ℕ} (hj : 1≤j) (hj' : j≤n)
    {η : ℝ} (hη : 0<η) : actualComparisonChannel n hn p j η∈upperHalfPlane :=
  (actualToothInverse_right hn p (actualComparisonChannel_domain p hj hj' hη)).1

theorem actualComparisonChannel_realRange {n : ℕ} (hn : 0<n) (p : StrictExponent) {j : ℕ} (hj : 1≤j) (hj' : j≤n)
    {η : ℝ} (hη : 0<η) :
    0<(actualComparisonChannel n hn p j η).re ∧ (actualComparisonChannel n hn p j η).re<2*Real.pi := by
  have hdom := actualComparisonChannel_domain p hj hj' hη
  apply (actualToothMap_vertical_strip_iff hn p (actualComparisonChannel_upper hn p hj hj' hη)).mpr
  unfold actualComparisonChannel
  rw [(actualToothInverse_right hn p hdom).2,actualUniformChannel_re p j hη]
  exact actualChannelX_bounds p hj hj'

theorem actualComparisonL_channel {n : ℕ} (hn : 0<n) (p : StrictExponent) {j : ℕ} (hj : 1≤j) (hj' : j≤n) {η : ℝ} (hη : 0<η) :
    actualComparisonL n p (actualComparisonChannel n hn p j η)=((j:ℝ):ℂ)+(η:ℂ)*Complex.I := by
  let u : ℂ := ((j:ℝ)*(2*Real.pi):ℝ)+(2*Real.pi*η:ℝ)*Complex.I
  have hu : u∈upperHalfPlane := by
    change 0<u.im
    simp [u,Complex.add_im,Complex.mul_im,hη,Real.pi_pos]
  have hdom := actualComparisonChannel_domain p hj hj' hη
  unfold actualComparisonL actualComparisonChannel
  rw [(actualToothInverse_right hn p hdom).2]
  change uniformToothInverse (p:ℝ) p.2 (uniformToothMap (p:ℝ) u)/(2*Real.pi:ℝ)=_
  rw [uniformToothInverse_left p.2 hu]
  unfold u
  push_cast
  field_simp [show (Real.pi:ℂ)≠0 from by exact_mod_cast Real.pi_ne_zero]

end R552
