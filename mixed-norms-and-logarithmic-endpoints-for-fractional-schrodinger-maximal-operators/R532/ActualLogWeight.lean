module
public import R532.ActualFractionalStationary
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualJapanese (x:ℝ):ℝ:=Real.sqrt (1+x^2)

def actualLogStep (x:ℝ):ℝ:=Real.log (Real.exp 1+x)

def actualLogLevel (j:ℕ)(x:ℝ):ℝ:=Nat.rec (actualJapanese x) (fun _ a=>actualLogStep a) j

def actualLogWeight (γ κ τ x:ℝ):ℝ:=
  (actualLogLevel 1 x)^γ*(actualLogLevel 2 x)^κ*(actualLogLevel 3 x)^τ

theorem actualJapanese_ge_one (x:ℝ):1≤actualJapanese x:=by
  unfold actualJapanese
  exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith)

theorem actualJapanese_abs_le (x:ℝ):|x|≤actualJapanese x:=by
  unfold actualJapanese
  exact (Real.le_sqrt (abs_nonneg _) (by positivity)).2 (by rw [sq_abs];linarith)

theorem actualJapanese_smooth:ContDiff ℝ ∞ actualJapanese:=by
  unfold actualJapanese
  exact (contDiff_const.add (contDiff_id.pow 2)).sqrt (fun x=>by positivity)

theorem actualLogStep_ge_one {x:ℝ}(hx:0≤x):1≤actualLogStep x:=by
  unfold actualLogStep
  calc
    1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by linarith)

theorem actualLogLevel_ge_one (j:ℕ)(x:ℝ):1≤actualLogLevel j x:=by
  induction j with
  | zero=>exact actualJapanese_ge_one x
  | succ j ih=>exact actualLogStep_ge_one (zero_le_one.trans ih)

theorem actualLogLevel_pos (j:ℕ)(x:ℝ):0<actualLogLevel j x:=zero_lt_one.trans_le (actualLogLevel_ge_one j x)

theorem actualLogLevel_smooth (j:ℕ):ContDiff ℝ ∞ (actualLogLevel j):=by
  induction j with
  | zero=>exact actualJapanese_smooth
  | succ j ih=>
    change ContDiff ℝ ∞ (fun x=>Real.log (Real.exp 1+actualLogLevel j x))
    exact (contDiff_const.add ih).log (fun x=>ne_of_gt (add_pos (Real.exp_pos _) (actualLogLevel_pos j x)))

theorem actualLogWeight_pos (γ κ τ x:ℝ):0<actualLogWeight γ κ τ x:=by
  unfold actualLogWeight
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (actualLogLevel_pos 1 x) _)
    (Real.rpow_pos_of_pos (actualLogLevel_pos 2 x) _))
    (Real.rpow_pos_of_pos (actualLogLevel_pos 3 x) _)

theorem actualLogWeight_smooth (γ κ τ:ℝ):ContDiff ℝ ∞ (actualLogWeight γ κ τ):=by
  unfold actualLogWeight
  exact (((actualLogLevel_smooth 1).rpow_const_of_ne (fun x=>(actualLogLevel_pos 1 x).ne')).mul
    ((actualLogLevel_smooth 2).rpow_const_of_ne (fun x=>(actualLogLevel_pos 2 x).ne'))).mul
    ((actualLogLevel_smooth 3).rpow_const_of_ne (fun x=>(actualLogLevel_pos 3 x).ne'))

theorem actualJapanese_atTop:Tendsto actualJapanese atTop atTop:=by
  apply tendsto_atTop_mono (fun x=> (le_abs_self x).trans (actualJapanese_abs_le x)) tendsto_id

theorem actualLogStep_atTop:Tendsto actualLogStep atTop atTop:=by
  unfold actualLogStep
  exact Real.tendsto_log_atTop.comp ((tendsto_const_nhds (x:=Real.exp 1)).add_atTop tendsto_id)

theorem actualLogLevel_atTop (j:ℕ):Tendsto (actualLogLevel j) atTop atTop:=by
  induction j with
  | zero=>exact actualJapanese_atTop
  | succ j ih=>exact actualLogStep_atTop.comp ih

end
end R532
