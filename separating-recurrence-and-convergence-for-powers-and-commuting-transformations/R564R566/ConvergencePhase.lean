module
public import R564R566.ConvergenceTable
@[expose] public section
noncomputable section
open scoped BigOperators Topology
open Finset Set
namespace PTZ.R564R566

theorem circleCharacter_real (x:ℝ) :
    circleCharacter (x:UnitAddCircle)=Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I) := by
  unfold circleCharacter
  rw [AddCircle.toCircle_apply_mk]
  change Complex.exp (((2*Real.pi/1*x:ℝ):ℂ)*Complex.I)=_
  rw [div_one]

theorem circleCharacter_at_zero : circleCharacter 0=1 := by
  rw [←AddCircle.coe_zero,circleCharacter_real]
  simp

theorem circleCharacter_at_half :
    circleCharacter (((1/2:ℝ)):UnitAddCircle) = -1 := by
  rw [circleCharacter_real,show ((2*Real.pi*(1/2):ℝ):ℂ)*Complex.I=(Real.pi:ℂ)*Complex.I by push_cast;ring]
  exact Complex.exp_pi_mul_I

theorem circleCharacter_close_real {t:ℝ} (ht:|t| ≤ 1/16) :
    ‖circleCharacter (t:UnitAddCircle)-1‖ ≤ 4*Real.pi*|t| := by
  rw [circleCharacter_real]
  have hn : ‖(((2*Real.pi*t:ℝ):ℂ)*Complex.I)‖=2*Real.pi*|t| := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
  rw [←show 2*(2*Real.pi*|t|)=4*Real.pi*|t| by ring,←hn]
  apply Complex.norm_exp_sub_one_le
  rw [hn]
  nlinarith [Real.pi_lt_four,abs_nonneg t]

theorem exists_phase_digit {p:ℕ} [NeZero p] (hp:1600 < p) (x θ:UnitAddCircle) :
    ∃ b:ZMod p,‖circleCharacter (x+ZMod.toAddCircle b)-circleCharacter θ‖ < 1/100 := by
  let y := AddCircle.equivIco (1:ℝ) 0 (θ-x)
  let t : ℝ := y.val
  have hT : (t:UnitAddCircle)=θ-x := AddCircle.coe_equivIco
  have ht₀ : 0 ≤ t := y.property.1
  have ht₁ : t < 1 := by simpa using y.property.2
  let n := Nat.floor ((p:ℝ)*t)
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hN : (n:ℝ) ≤ (p:ℝ)*t := Nat.floor_le (by positivity)
  have hN' : (p:ℝ)*t < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have he₁ : (n:ℝ)/(p:ℝ) ≤ t := (div_le_iff₀ hp₀).mpr (by linarith)
  have he₂ : t-(n:ℝ)/(p:ℝ) < 1/(p:ℝ) := by
    apply (lt_div_iff₀ hp₀).mpr
    rw [sub_mul,div_mul_cancel₀ _ hp₀.ne']
    linarith
  let e := (n:ℝ)/(p:ℝ)-t
  have hE : |e| < 1/(p:ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr he₁)]
    linarith
  have hp' : (1600:ℝ) < (p:ℝ) := by exact_mod_cast hp
  have hE' : |e| ≤ 1/16 := by
    apply hE.le.trans
    exact (div_le_iff₀ hp₀).mpr (by linarith)
  refine ⟨(n:ZMod p),?_⟩
  have hPhase : x+ZMod.toAddCircle (n:ZMod p)=θ+(e:UnitAddCircle) := by
    rw [ZMod.toAddCircle_natCast]
    have h' : (e:UnitAddCircle)=(((n:ℝ)/(p:ℝ)):UnitAddCircle)-(t:UnitAddCircle) := AddCircle.coe_sub 1 _ _
    rw [h',hT]
    abel
  rw [hPhase,circleCharacter_add,←mul_sub_one,norm_mul,circleCharacter_norm,one_mul]
  refine (circleCharacter_close_real hE').trans_lt ?_
  have hBound : |e| < (1:ℝ)/1600 := hE.trans_le ((div_le_iff₀ hp₀).mpr (by linarith))
  nlinarith [Real.pi_lt_four,Real.pi_pos,abs_nonneg e,mul_lt_mul_of_pos_left hBound (show 0<4*Real.pi by positivity)]

def phaseDigit {p:ℕ} [NeZero p] (hp:1600 < p) (x θ:UnitAddCircle) : ZMod p :=
  Classical.choose (exists_phase_digit hp x θ)

theorem phaseDigit_close {p:ℕ} [NeZero p] (hp:1600 < p) (x θ:UnitAddCircle) :
    ‖circleCharacter (x+ZMod.toAddCircle (phaseDigit hp x θ))-circleCharacter θ‖ < 1/100 :=
  Classical.choose_spec (exists_phase_digit hp x θ)

def alternatingPhase (i:ℕ) : UnitAddCircle :=
  if i%2=0 then 0 else ((1/2:ℝ):UnitAddCircle)

theorem alternatingPhase_even {i:ℕ} (h:i%2=0) : circleCharacter (alternatingPhase i)=1 := by
  simp [alternatingPhase,h,circleCharacter_at_zero]

theorem alternatingPhase_odd {i:ℕ} (h:i%2≠0) : circleCharacter (alternatingPhase i)=-1 := by
  rw [alternatingPhase,if_neg h]
  exact circleCharacter_at_half

end PTZ.R564R566
