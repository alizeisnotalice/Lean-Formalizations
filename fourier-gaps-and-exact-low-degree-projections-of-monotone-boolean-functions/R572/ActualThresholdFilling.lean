module
public import R572.ActualLabelClock
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def lowerAvoidExponent {n K:ℕ} {s:ℝ} {g:Cube n→ℝ} (D:ThresholdData s K g) (r:ℕ) : ℝ :=
  labelMass K r*D.threshold (r-1)
def upperAvoidExponent {n K:ℕ} {s:ℝ} {g:Cube n→ℝ} (D:ThresholdData s K g) (r:ℕ) : ℝ :=
  labelMass K r*D.threshold r
def freeProbability {n K:ℕ} {s:ℝ} {g:Cube n→ℝ} (D:ThresholdData s K g) (r:ℕ) : ℝ :=
  Real.exp (-lowerAvoidExponent D r)-Real.exp (-upperAvoidExponent D r)
def fillingValue {n K:ℕ} {s:ℝ} {g:Cube n→ℝ} (D:ThresholdData s K g) (r:ℕ) : ℝ :=
  (Real.exp (-lowerAvoidExponent D r)-Real.exp (-labelHeight g r))/freeProbability D r

def fillingMargin : ℝ := Real.exp (-7)/100

theorem fillingMargin_pos : 0 < fillingMargin := by unfold fillingMargin;positivity
theorem fillingMargin_half : fillingMargin ≤ 1/2 := by
  unfold fillingMargin
  have h:Real.exp (-7) ≤ 1 := by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (by norm_num)
  linarith

theorem actual_filling_probability {n d K:ℕ} {s b:ℝ} {g:Cube n→ℝ} (hg:LegalBand d b s g)
    (hs:0 < s) (hs1:s ≤ 1) (D:ThresholdData s K g) {r:ℕ} (hr:r∈Set.Icc D.l D.u) :
    s/16 ≤ freeProbability D r ∧ freeProbability D r ≤ 10*s ∧
      fillingMargin ≤ fillingValue D r ∧ fillingValue D r ≤ 1-fillingMargin ∧
      upperAvoidExponent D r ≤ 7 := by
  let A:=lowerAvoidExponent D r
  let B:=upperAvoidExponent D r
  let H:=labelHeight g r
  let L:=Real.exp (-A)-Real.exp (-H)
  let R:=Real.exp (-H)-Real.exp (-B)
  let p:=freeProbability D r
  have hP:p=L+R := by unfold p L R freeProbability A B;ring
  have hGlo:=D.lower_gap r hr
  have hGhi:=D.upper_gap r hr
  change s/4 ≤ H-A ∧ H-A ≤ 5*s at hGlo
  change s/4 ≤ B-H ∧ B-H ≤ 5*s at hGhi
  have hrn:r ≤ n := by have h:=hr.2;have h':=D.u_lt_n;omega
  have hBr:layerInBand n s r := (D.band_iff r hrn).mpr hr
  have hV:=layerProfile_range hg hrn hBr
  have hH:=hazardHeight_bounds hV
  change 1/4 ≤ H ∧ H ≤ 2 at hH
  have hA:0 ≤ A := mul_nonneg (D.mass_pos r hr).le (D.nonnegative_threshold _)
  have hB:0 ≤ B := mul_nonneg (D.mass_pos r hr).le (D.nonnegative_threshold _)
  have hB7:B ≤ 7 := by linarith [hH.2,hGhi.2]
  have hGpos:0 ≤ H-A := by linarith [hGlo.1]
  have hGpos':0 ≤ B-H := by linarith [hGhi.1]
  have hLrel : L=Real.exp (-H)*(Real.exp (H-A)-1) := by
    unfold L
    rw [mul_sub,←Real.exp_add,mul_one,show -H+(H-A)=-A by ring]
  have hRrel : R=Real.exp (-B)*(Real.exp (B-H)-1) := by
    unfold R
    rw [mul_sub,←Real.exp_add,mul_one,show -B+(B-H)=-H by ring]
  have hExpH:Real.exp (-H)=1-layerProfile g r := hazardHeight_exp hV
  have hExpH':1/4 ≤ Real.exp (-H) := by rw [hExpH];linarith [hV.2]
  have hL:s/16 ≤ L := by
    rw [hLrel]
    have h1:s/4 ≤ Real.exp (H-A)-1 := by linarith [hGlo.1,Real.add_one_le_exp (H-A)]
    have hh:=mul_le_mul hExpH' h1 (by positivity : 0 ≤ s/4) (Real.exp_nonneg (-H))
    nlinarith
  have hR:Real.exp (-7)*s/4 ≤ R := by
    rw [hRrel]
    have h1:s/4 ≤ Real.exp (B-H)-1 := by linarith [hGhi.1,Real.add_one_le_exp (B-H)]
    have h2:Real.exp (-7) ≤ Real.exp (-B) := Real.exp_le_exp.mpr (by linarith)
    have hh:=mul_le_mul h2 h1 (by positivity : 0 ≤ s/4) (Real.exp_nonneg (-B))
    nlinarith
  have hR0:0 ≤ R := (by positivity : 0 ≤ Real.exp (-7)*s/4).trans hR
  have hL0:0 ≤ L := (by positivity : 0 ≤ s/16).trans hL
  have hp1:s/16 ≤ p := by rw [hP];linarith
  have hp2:0 < p := lt_of_lt_of_le (by positivity : 0 < s/16) hp1
  have hPrel:p=Real.exp (-A)*(1-Real.exp (-(B-A))) := by
    unfold p freeProbability
    rw [mul_sub,mul_one,←Real.exp_add,show -A+ -(B-A)= -B by ring]
  have hBA:0 ≤ B-A := by linarith
  have hExpA:Real.exp (-A) ≤ 1 := by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (by linarith)
  have hExpBA:Real.exp (-(B-A)) ≤ 1 := by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (by linarith)
  have hpHi:p ≤ 10*s := by
    rw [hPrel]
    calc _ ≤ 1*(1-Real.exp (-(B-A))) := mul_le_mul_of_nonneg_right hExpA (sub_nonneg.mpr hExpBA)
      _ ≤ B-A := by rw [one_mul];linarith [Real.add_one_le_exp (-(B-A))]
      _ ≤ _ := by linarith [hGlo.2,hGhi.2]
  have hFill:fillingValue D r=L/p := rfl
  have hε:=fillingMargin_pos
  have hεsmall:fillingMargin ≤ 1/160 := by
    unfold fillingMargin
    have hh:Real.exp (-7) ≤ (1/2:ℝ) := by
      rw [Real.exp_neg,←one_div]
      exact (div_le_iff₀ (Real.exp_pos 7)).mpr (by linarith [Real.add_one_le_exp (7:ℝ)])
    linarith
  have hFillLo : fillingMargin ≤ fillingValue D r := by
    rw [hFill];apply (le_div_iff₀ hp2).mpr
    have h1:=mul_le_mul_of_nonneg_left hpHi hε.le
    have h2:=mul_le_mul_of_nonneg_right hεsmall (by positivity : 0 ≤ 10*s)
    linarith
  have hFillHi : fillingValue D r ≤ 1-fillingMargin := by
    rw [hFill];apply (div_le_iff₀ hp2).mpr
    have h1:=mul_le_mul_of_nonneg_left hpHi hε.le
    have h2 : fillingMargin*(10*s) ≤ R := by unfold fillingMargin;linarith [hR,show 0 ≤ Real.exp (-7)*s by positivity]
    nlinarith only [hP,h1,h2]
  exact ⟨hp1,hpHi,hFillLo,hFillHi,hB7⟩

theorem fillingValue_mean {n K:ℕ} {s:ℝ} {g:Cube n→ℝ} (D:ThresholdData s K g) {r:ℕ}
    (hV:layerProfile g r∈Icc (1/4:ℝ) (3/4)) (hp:0 < freeProbability D r) :
    1-(1-fillingValue D r)*Real.exp (-lowerAvoidExponent D r)-
      fillingValue D r*Real.exp (-upperAvoidExponent D r)=layerProfile g r := by
  have hH:=hazardHeight_exp hV
  change Real.exp (-labelHeight g r)=1-layerProfile g r at hH
  unfold fillingValue
  have he:freeProbability D r=Real.exp (-lowerAvoidExponent D r)-Real.exp (-upperAvoidExponent D r) := rfl
  field_simp
  rw [he,hH];ring

end R572
