module
public import R572.ActualOverlapEstimate
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def realizeScale (n:ℕ) (J:ℝ) : ℝ := J/n
def realizeOrder (J:ℝ) : ℕ := ⌊J/16⌋₊
def realizeRadius (n d:ℕ) (J:ℝ) : ℝ :=
  realizeScale n J*Real.sqrt (realizeScale n J)/(3:ℝ)^d

theorem realizeRadius_pos {n d:ℕ} (hn:0 < n) {J:ℝ} (hJ:0 < J) :
    0 < realizeRadius n d J := by unfold realizeRadius realizeScale;positivity

theorem feasible_cube_bound {C J:ℝ} (hC:1 ≤ C) {n d:ℕ} (hn:1 ≤ n) (hd:1 ≤ d) (hJ:0 < J)
    (hF:feasible C n d J) : (d:ℝ)^3 ≤ n := by
  obtain ⟨h1,h2⟩:=hF
  have hlog:0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hD:0 ≤ (d:ℝ) := by positivity
  have hDJ:C*(d:ℝ) ≤ J := by nlinarith [mul_nonneg hlog (show 0 ≤ C by linarith)]
  have hDJ':(d:ℝ) ≤ J := (show (d:ℝ) ≤ C*d by nlinarith [mul_le_mul_of_nonneg_right hC hD]).trans hDJ
  have h2':C*(d:ℝ)*J^2 ≤ n := (le_div_iff₀ (by positivity : 0 < J^2)).mp h2
  have h3:=pow_le_pow_left₀ hD hDJ' 2
  have h4:=mul_le_mul_of_nonneg_left h3 hD
  have h5:=mul_le_mul_of_nonneg_right (show (d:ℝ) ≤ C*d by nlinarith [mul_le_mul_of_nonneg_right hC hD]) (sq_nonneg J)
  nlinarith only [h2',h4,h5]

theorem feasible_scale_bounds {C J:ℝ} (hC:32 ≤ C) {n d:ℕ} (hn:256 ≤ n) (hd:1 ≤ d) (hJ:0 < J)
    (hF:feasible C n d J) :
    let s:=realizeScale n J
    0 < s ∧ s ≤ 1 ∧ 1/(n:ℝ) ≤ s ∧ 1 ≤ centralWidth s ∧ centralWidth s ≤ (n:ℝ)/100 ∧
    C*(d:ℝ) ≤ centralT n s ∧ centralT n s ≤ n ∧
    (realizeOrder J:ℝ) ≤ (n:ℝ)*s/16 ∧ J/32 ≤ realizeOrder J := by
  dsimp only
  obtain ⟨h1,h2⟩:=hF
  have hNp:0 < (n:ℝ) := by positivity
  have hD:1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hlog:0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hDJ : C*d ≤ J := by nlinarith [mul_nonneg (show 0 ≤ C by linarith) hlog]
  have hJ32:32 ≤ J := by nlinarith [mul_le_mul_of_nonneg_left hD (show 0 ≤ C by linarith)]
  have hJ1:1 ≤ J := by linarith
  have hD1:1 ≤ C*(d:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hD (show 0 ≤ C by linarith)]
  have hJ2 : J^2 ≤ n := by
    have h2':C*(d:ℝ)*J^2 ≤ n := (le_div_iff₀ (by positivity : 0 < J^2)).mp h2
    nlinarith [mul_le_mul_of_nonneg_right hD1 (sq_nonneg J)]
  let s:=realizeScale n J
  have hs:0 < s := by unfold s realizeScale;positivity
  have hs1:s ≤ 1 := by
    unfold s realizeScale
    apply (div_le_iff₀ hNp).mpr
    have hJN:J ≤ (n:ℝ) := by nlinarith [mul_nonneg hJ.le (sub_nonneg.mpr hJ1)]
    simpa using hJN
  have hsL:1/(n:ℝ) ≤ s := by unfold s realizeScale;exact div_le_div_of_nonneg_right hJ1 hNp.le
  have hTeq : centralT n s=(n:ℝ)/J^2 := by
    unfold centralT s realizeScale;field_simp
  have hWeq : centralWidth s=(n:ℝ)/(16*J) := by
    unfold centralWidth s realizeScale;field_simp
  have hWlo:1 ≤ centralWidth s := by
    rw [hWeq];apply (le_div_iff₀ (by positivity : 0 < 16*J)).mpr
    rw [one_mul]
    have hN256:(256:ℝ) ≤ n := by exact_mod_cast hn
    by_contra! H
    have hp:=pow_lt_pow_left₀ H (show 0 ≤ (n:ℝ) by positivity) (by decide : (2:ℕ)≠0)
    nlinarith [mul_le_mul_of_nonneg_right hJ2 (show 0 ≤ (n:ℝ) by positivity),
      mul_nonneg (sub_nonneg.mpr hN256) hNp.le]
  have hWhi:centralWidth s ≤ (n:ℝ)/100 := by
    rw [hWeq]
    apply div_le_div_of_nonneg_left hNp.le (by norm_num) (by linarith)
  have hTlo:C*d ≤ centralT n s := hTeq.symm ▸ h2
  have hThi:centralT n s ≤ n := by
    rw [hTeq]
    exact (div_le_iff₀ (by positivity : 0 < J^2)).mpr (by nlinarith [mul_nonneg hNp.le (show 0 ≤ J^2-1 by nlinarith [mul_nonneg hJ.le (sub_nonneg.mpr hJ1)])])
  have hf: (realizeOrder J:ℝ) ≤ J/16 := Nat.floor_le (by positivity)
  have hKhi:(realizeOrder J:ℝ) ≤ (n:ℝ)*s/16 := by
    unfold s realizeScale
    convert hf using 1;field_simp
  have hKlo:J/32 ≤ (realizeOrder J:ℝ) := by
    have h:=Nat.lt_floor_add_one (J/16)
    change J/16<(realizeOrder J:ℝ)+1 at h
    linarith
  exact ⟨hs,hs1,hsL,hWlo,hWhi,hTlo,hThi,hKhi,hKlo⟩

theorem realizeRadius_sq {n d:ℕ} (hn:0 < n) {J:ℝ} (hJ:0 < J) :
    (realizeRadius n d J)^2=(realizeScale n J)^3/(9:ℝ)^d := by
  unfold realizeRadius
  have hs:0 ≤ realizeScale n J := by unfold realizeScale;positivity
  rw [div_pow,mul_pow,Real.sq_sqrt hs,←pow_mul,Nat.mul_comm d 2,pow_mul]
  norm_num
  ring

theorem exponential_ratio_parameter :
    ∃ C:ℝ,32 ≤ C ∧ ∀ n d:ℕ,1 ≤ n → 1 ≤ d → ∀ J:ℝ,0 < J → feasible C n d J → 
      (25/28:ℝ)^(realizeOrder J) ≤ Real.exp (-100*(d:ℝ))*(n:ℝ)^(-100:ℝ) := by
  have hLog : 0 <  -Real.log (25/28:ℝ) := by have H:=Real.log_neg (by norm_num : (0:ℝ)<25/28) (by norm_num : (25/28:ℝ)<1);linarith
  let C:=max (32:ℝ) (3200/(-Real.log (25/28:ℝ)))
  refine ⟨C,le_max_left _ _,?_⟩
  intro n d hn hd J hJ hF
  have hNp:0 < (n:ℝ) := by positivity
  have hD:1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hlog:0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hC:32 ≤ C := le_max_left _ _
  have hJge : C*((d:ℝ)+Real.log n) ≤ J := hF.1
  have hJ32:32 ≤ J := by nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ (d:ℝ)+Real.log n by linarith) (show 0 ≤ C by linarith)]
  have hKlo:J/32 ≤ (realizeOrder J:ℝ) := by
    have h:=Nat.lt_floor_add_one (J/16)
    change J/16<(realizeOrder J:ℝ)+1 at h
    linarith
  have hCC:3200 ≤ C*(-Real.log (25/28:ℝ)) := (div_le_iff₀ hLog).mp (le_max_right _ _)
  have hKprod := mul_le_mul_of_nonneg_right hKlo hLog.le
  have hJprod := mul_le_mul_of_nonneg_right hJge hLog.le
  have hCprod := mul_le_mul_of_nonneg_right hCC (show 0 ≤ (d:ℝ)+Real.log n by linarith)
  rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<25/28),Real.rpow_def_of_pos hNp,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [hKprod,hJprod,hCprod]

theorem feasible_mono {C C' J:ℝ} {n d:ℕ} (hn:1 ≤ n) (hCC:C ≤ C') (hF:feasible C' n d J) : feasible C n d J := by
  have hlog:0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  exact ⟨(mul_le_mul_of_nonneg_right hCC (by positivity)).trans hF.1,
    (mul_le_mul_of_nonneg_right hCC (by positivity)).trans hF.2⟩

end R572
