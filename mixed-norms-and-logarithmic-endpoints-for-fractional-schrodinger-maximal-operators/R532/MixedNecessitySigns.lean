module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section
namespace R532
open MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- Independent real signs, used only through a finite average. -/
def mixedNecessitySign (b:Bool):ℂ:=if b then 1 else -1

theorem mixedNecessitySign_norm (b:Bool):‖mixedNecessitySign b‖=1:=by
  cases b <;> simp [mixedNecessitySign]

theorem mixedNecessitySign_not (b:Bool):mixedNecessitySign (!b) = -mixedNecessitySign b:=by
  cases b <;> simp [mixedNecessitySign]

def mixedNecessityFlip {ι:Type*}[DecidableEq ι](i:ι)(b:ι→Bool):ι→Bool:=
  fun j=>if j=i then !b j else b j

theorem mixedNecessityFlip_involutive {ι:Type*}[DecidableEq ι](i:ι):
    Function.Involutive (mixedNecessityFlip i):=by
  intro b
  funext j
  by_cases h:j=i <;> simp [mixedNecessityFlip,h]

def mixedNecessityResponse {ι:Type*}[Fintype ι](v:ι→ℂ)(b:ι→Bool):ℂ:=
  ∑j,mixedNecessitySign (b j)*v j

theorem mixedNecessityResponse_diff {ι:Type*}[Fintype ι][DecidableEq ι](v:ι→ℂ)(b:ι→Bool)(i:ι):
    mixedNecessityResponse v b-mixedNecessityResponse v (mixedNecessityFlip i b)=
      2*mixedNecessitySign (b i)*v i:=by
  unfold mixedNecessityResponse
  rw [←Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp [mixedNecessityFlip,mixedNecessitySign_not]
    ring
  · intro j hj hji
    simp [mixedNecessityFlip,hji]
  · simp

theorem mixedNecessityResponse_oneLarge {ι:Type*}[Fintype ι][DecidableEq ι](v:ι→ℂ)(b:ι→Bool)(i:ι)
    {L:ℝ}(h:L≤‖v i‖):
    L≤‖mixedNecessityResponse v b‖ ∨ L≤‖mixedNecessityResponse v (mixedNecessityFlip i b)‖:=by
  by_contra! H
  have R:=norm_sub_le (mixedNecessityResponse v b) (mixedNecessityResponse v (mixedNecessityFlip i b))
  rw [mixedNecessityResponse_diff,norm_mul,norm_mul,mixedNecessitySign_norm,mul_one,show ‖(2:ℂ)‖=2 by norm_num] at R
  linarith [H.1,H.2]

/-- At each point with a large distinguished summand, at least half the
sign assignments give a large signed sum. This does not require any
pointwise off-diagonal cancellation estimates. -/
theorem mixedNecessitySign_average {ι:Type*}[Fintype ι][DecidableEq ι](v:ι→ℂ)(i:ι)
    {L:ℝ}(h:L≤‖v i‖):
    (Fintype.card (ι→Bool):ℝ≥0∞)≤2*(∑b:ι→Bool,if L≤‖mixedNecessityResponse v b‖ then (1:ℝ≥0∞) else 0):=by
  classical
  let G:=fun b:ι→Bool=>if L≤‖mixedNecessityResponse v b‖ then (1:ℝ≥0∞) else 0
  have hG:∀b,1≤G b+G (mixedNecessityFlip i b):=by
    intro b
    rcases mixedNecessityResponse_oneLarge v b i h with H|H
    · simp only [G,if_pos H]
      exact le_add_right le_rfl
    · simp only [G,if_pos H]
      exact le_add_left le_rfl
  have hsum:(∑b:ι→Bool,G (mixedNecessityFlip i b))=∑b:ι→Bool,G b:=
    Fintype.sum_bijective (mixedNecessityFlip i) (mixedNecessityFlip_involutive i).bijective _ _ (fun _=>rfl)
  calc
    _=(∑b:ι→Bool,(1:ℝ≥0∞)):=by simp
    _≤∑b:ι→Bool,(G b+G (mixedNecessityFlip i b)):=Finset.sum_le_sum fun b _=>hG b
    _=2*(∑b:ι→Bool,G b):=by rw [Finset.sum_add_distrib,hsum,two_mul]
    _=_:=rfl

end
end R532
