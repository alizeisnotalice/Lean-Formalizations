module
public import R532.ActualParabolaOverlapEnergy
public import Mathlib.Data.Finset.Interval

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set FourierTransform Finset
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

/-- True tangent parallelogram at the point (c,c²) of the parabola. -/
def tangentCap (C c r : ℝ) : Set Plane :=
  {x | |x 0-c|≤C*r ∧ |x 1-2*c*x 0+c^2|≤C*r^2}

/-- Transverse linear projection with respect to the tangent at c. -/
def normalCoord (c:ℝ) (x:Plane):ℝ := x 1-2*c*x 0

theorem normalCoord_add (c:ℝ)(x y:Plane):
    normalCoord c (x+y)=normalCoord c x+normalCoord c y:=by
  simp [normalCoord]; ring

theorem tangentCap_normal (C c r d:ℝ){x:Plane}(hx:x∈tangentCap C c r):
    |normalCoord d x-(c^2-2*d*c)|≤C*r^2+2*|c-d| *(C*r):=by
  rcases hx with ⟨h₁,h₂⟩
  have id:normalCoord d x-(c^2-2*d*c)=
      (x 1-2*c*x 0+c^2)+2*(c-d)*(x 0-c):=by
    unfold normalCoord; ring
  rw [id]
  calc
    |(x 1-2*c*x 0+c^2)+2*(c-d)*(x 0-c)|≤
        |x 1-2*c*x 0+c^2|+|2*(c-d)*(x 0-c)|:=abs_add_le _ _
    _ ≤ C*r^2+2*|c-d| *(C*r):=by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      gcongr

/-- Summing fine packets into a coarse frequency interval preserves its
actual tangent parallelogram, with a single fixed enlarged aperture. -/
theorem tangentCap_coarsen {C c d r s:ℝ}(hC:0≤C)(hr:0≤r)(hrs:r≤s)
    (hcd:|c-d|≤s):
    tangentCap C c r⊆tangentCap (3*C+1) d s:=by
  intro x hx
  rcases hx with ⟨h₁,h₂⟩
  have hs:0≤s:=hr.trans hrs
  constructor
  · have hid:x 0-d=(x 0-c)+(c-d):=by ring
    rw [hid]
    calc
      |(x 0-c)+(c-d)|≤|x 0-c|+|c-d|:=abs_add_le _ _
      _ ≤ C*r+s:=add_le_add h₁ hcd
      _ ≤ (3*C+1)*s:=by
        have hm:=mul_le_mul_of_nonneg_left hrs hC
        nlinarith [mul_nonneg hC hs]
  · have hid:x 1-2*d*x 0+d^2=
      (x 1-2*c*x 0+c^2)+2*(c-d)*(x 0-c)+(c-d)^2:=by ring
    rw [hid]
    have ha:|(x 1-2*c*x 0+c^2)+2*(c-d)*(x 0-c)+(c-d)^2|≤
      |x 1-2*c*x 0+c^2|+|2*(c-d)*(x 0-c)|+|(c-d)^2|:=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    calc
      _ ≤ _ := ha
      _ ≤ C*r^2+2*s*(C*r)+s^2:=by
        rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ)),abs_of_nonneg (sq_nonneg (c-d))]
        have hsq:(c-d)^2≤s^2:=by
          rw [← sq_abs (c-d)]
          exact pow_le_pow_left₀ (abs_nonneg _) hcd 2
        gcongr
      _ ≤ (3*C+1)*s^2:=by
        have hsq:r^2≤s^2:=pow_le_pow_left₀ hr hrs 2
        have h₁:=mul_le_mul_of_nonneg_left hsq hC
        have h₂:=mul_le_mul_of_nonneg_left hrs (show 0≤2*s*C by positivity)
        nlinarith

/-- A triple product packet at a fine interval of width r=s² and a
separated coarse interval of width s has an O(r) transverse projection. -/
theorem tangentCap_triple_normal {C c d r s:ℝ}(hC:0≤C)(hs:0≤s)(hs1:s≤1)
    (hr:r=s^2)(hcd:|c-d|≤1)
    {x y z:Plane}(hx:x∈tangentCap C c r)
    (hy:y∈tangentCap C d s)(hz:z∈tangentCap C d s):
    |normalCoord d (x+y+z)-(c^2-2*d*c-2*d^2)|≤5*C*r:=by
  have hx':=tangentCap_normal C c r d hx
  have hy':=tangentCap_normal C d s d hy
  have hz':=tangentCap_normal C d s d hz
  simp only [sub_self,abs_zero,mul_zero,zero_mul,add_zero] at hy' hz'
  have id:normalCoord d (x+y+z)-(c^2-2*d*c-2*d^2)=
      (normalCoord d x-(c^2-2*d*c))+(normalCoord d y+d^2)+(normalCoord d z+d^2):=by
    simp only [normalCoord_add]; ring
  rw [id]
  have hh:0≤r:=by rw [hr]; positivity
  have hr1:r≤1:=by rw [hr]; nlinarith
  have hers:r^2≤r:=by nlinarith
  have hxlim:C*r^2+2*|c-d| *(C*r)≤3*C*r:=by
    have h₁:=mul_le_mul_of_nonneg_left hers hC
    have h₂:=mul_le_mul_of_nonneg_right hcd (show 0≤2*C*r by positivity)
    nlinarith
  have hy0:|normalCoord d y + d^2|≤C*r:=by rw [hr]; convert hy' using 2 <;> ring
  have hz0:|normalCoord d z + d^2|≤C*r:=by rw [hr]; convert hz' using 2 <;> ring
  calc
    _ ≤ |normalCoord d x-(c^2-2*d*c)|+|normalCoord d y+d^2|+|normalCoord d z+d^2|:=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 3*C*r+C*r+C*r:=add_le_add (add_le_add (hx'.trans hxlim) hy0) hz0
    _ = 5*C*r:=by ring

theorem triple_freq_normal {C c d r s:ℝ}(hC:0≤C)(hs:0≤s)(hs1:s≤1)
    (hr:r=s^2)(hcd:|c-d|≤1)
    {f g:Packet}(hf:HasFreq f (tangentCap C c r))(hg:HasFreq g (tangentCap C d s)):
    HasFreq (packetTriple f g) {x | |normalCoord d x-(c^2-2*d*c-2*d^2)|≤5*C*r}:=by
  apply hasFreq_mono (hasFreq_triple hf hg)
  rintro x ⟨a,ha,b,hb,c',hc',rfl⟩
  exact tangentCap_triple_normal hC hs hs1 hr hcd ha hb hc'

/-- Transverse separation of the two parameter intervals yields local
frequency spacing on the parabola, even when widths differ. -/
theorem parabola_normal_separation {c c' d τ:ℝ}(hτ:0≤τ)
    (hs:(d+τ≤c ∧ d+τ≤c')∨(c≤d-τ ∧ c'≤d-τ)):
    2*τ*|c-c'|≤|(c^2-2*d*c-2*d^2)-(c'^2-2*d*c'-2*d^2)|:=by
  have hid:(c^2-2*d*c-2*d^2)-(c'^2-2*d*c'-2*d^2)=(c-c')*(c+c'-2*d):=by ring
  rw [hid,abs_mul]
  have hh:2*τ≤|c+c'-2*d|:=by
    rcases hs with ⟨h,h'⟩|⟨h,h'⟩
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  calc
    _ = |c-c'| *(2*τ):=by ring
    _ ≤ _:=mul_le_mul_of_nonneg_left hh (abs_nonneg _)

/-- If two packets' literal product Fourier supports meet, their fine
center spacing is O(r), uniformly in the fine and coarse dyadic scales. -/
theorem triple_freq_center_close {C c c' d r s τ:ℝ}
    (hC:0≤C)(hs:0≤s)(hs1:s≤1)(hr:r=s^2)
    (hcd:|c-d|≤1)(hcd':|c'-d|≤1)(hτ:0≤τ)
    (hside:(d+τ≤c∧d+τ≤c')∨(c≤d-τ∧c'≤d-τ))
    {f f' g:Packet}(hf:HasFreq f (tangentCap C c r))
    (hf':HasFreq f' (tangentCap C c' r))(hg:HasFreq g (tangentCap C d s))
    {x:Plane}(h₁:packetFreq (packetTriple f g) x≠0)
    (h₂:packetFreq (packetTriple f' g) x≠0):
    2*τ*|c-c'|≤10*C*r:=by
  have h₁':=triple_freq_normal hC hs hs1 hr hcd hf hg h₁
  have h₂':=triple_freq_normal hC hs hs1 hr hcd' hf' hg h₂
  change |normalCoord d x-(c^2-2*d*c-2*d^2)|≤5*C*r at h₁'
  change |normalCoord d x-(c'^2-2*d*c'-2*d^2)|≤5*C*r at h₂'
  apply (parabola_normal_separation hτ hside).trans
  have e:(c^2-2*d*c-2*d^2)-(c'^2-2*d*c'-2*d^2)=
      -(normalCoord d x-(c^2-2*d*c-2*d^2))+(normalCoord d x-(c'^2-2*d*c'-2*d^2)):=by ring
  rw [e]
  calc
    _ ≤ |-(normalCoord d x-(c^2-2*d*c-2*d^2))|+|normalCoord d x-(c'^2-2*d*c'-2*d^2)|:=abs_add_le _ _
    _ ≤ 5*C*r+5*C*r:=by rw [abs_neg]; exact add_le_add h₁' h₂'
    _ = _:=by ring

end
end R532.Decoupling
