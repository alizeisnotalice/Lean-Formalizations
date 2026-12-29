module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1500000

abbrev GridPoint:=ℤ×ℤ
abbrev TubeLabel:=ℤ×ℤ

def delta (n:ℕ):ℝ:=(2:ℝ)^(-(n:ℤ))

theorem delta_pos (n:ℕ):0<delta n:=by unfold delta; positivity
theorem delta_le_one (n:ℕ):delta n≤1:=by
  unfold delta
  exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)

theorem delta_mul_pow (n:ℕ):delta n*(2:ℝ)^n=1:=by
  unfold delta
  rw [zpow_neg,zpow_natCast,inv_mul_cancel₀ (by positivity)]

theorem delta_add (n m:ℕ):delta (n+m)=delta n*delta m:=by
  unfold delta
  push_cast
  rw [neg_add,zpow_add₀ (by norm_num)]

theorem delta_double (n:ℕ):delta (2*n)=(delta n)^2:=by
  rw [show 2*n=n+n by omega,delta_add,pow_two]

def gridX (d:ℝ)(p:GridPoint):ℝ:=d*(p.1:ℝ)
def gridY (d:ℝ)(p:GridPoint):ℝ:=d*(p.2:ℝ)

def gridDist (d:ℝ)(p q:GridPoint):ℝ:=max |gridX d p-gridX d q| |gridY d p-gridY d q|

theorem gridDist_nonneg (d:ℝ)(p q:GridPoint):0≤gridDist d p q:=le_max_of_le_left (abs_nonneg _)

theorem gridDist_self (d:ℝ)(p:GridPoint):gridDist d p p=0:=by simp [gridDist]

theorem gridDist_symm (d:ℝ)(p q:GridPoint):gridDist d p q=gridDist d q p:=by
  unfold gridDist; rw [abs_sub_comm (gridX d p),abs_sub_comm (gridY d p)]

theorem gridDist_triangle (d:ℝ)(p q r:GridPoint):gridDist d p r≤gridDist d p q+gridDist d q r:=by
  unfold gridDist
  apply max_le
  · exact (abs_sub_le _ _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (abs_sub_le _ _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

def incidence (d C:ℝ)(p:GridPoint)(T:TubeLabel):Prop:=
    |gridX d T*gridY d p+gridY d T-gridX d p|≤C*d

def slopeNC (d s A:ℝ)(T:Finset TubeLabel):Prop:=
    ∀u r:ℝ,d≤r→(((T.filter fun q=>|gridX d q-u|≤r).card:ℝ))≤A*r^s*T.card

def pointNC (d t A:ℝ)(P:Finset GridPoint):Prop:=
    ∀p:GridPoint,∀r:ℝ,d≤r→(((P.filter fun q=>gridDist d p q≤r).card:ℝ))≤A*r^t*P.card

def positiveWeight (d s:ℝ)(x:ℝ):ℝ:=(max d x)^(-s)

theorem positiveWeight_nonneg {d:ℝ}(hd:0<d)(s x:ℝ):0≤positiveWeight d s x:=
    Real.rpow_nonneg (hd.trans_le (le_max_left _ _)).le _

theorem positiveWeight_le {d s x y:ℝ}(hd:0<d)(hs:0≤s)(hxy:x≤y):
    positiveWeight d s y≤positiveWeight d s x:=by
  unfold positiveWeight
  exact Real.rpow_le_rpow_of_nonpos (hd.trans_le (le_max_left _ _)) (max_le_max_left d hxy) (by linarith)

end
end R532.OS29
