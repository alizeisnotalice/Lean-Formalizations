module
public import R532.ActualCFJLZGroupedModeDecay
public import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

/-- Uniform tail of the actual integer-intercept row. We keep a fixed
summable square as a majorant; the bound H^{-(N-1)ω} below suffices
after choosing N and avoids a separate sharp tail constant. -/
theorem cfjlzTubeWeight_tail_row:
    ∃C:ℝ,0≤C∧∀(W v:ℝ)(hW:0<W)(N:ℕ)(hN:1≤N)(R:ℝ)(hR:1≤R)
      (z:Plane)(F:Finset ℤ),
      (∀l∈F,R≤cfjlzTubeRelDistance W v l z)→
      ∑l∈F,(cfjlzTubeWeight W v N l z)^2≤C*(R^((2*(N-1):ℕ)))⁻¹:=by
  let g:=fun l:ℤ=>1/(1+|(l:ℝ)|)^2
  have hg:Summable g:=by
    have hP:Summable (fun l:ℤ=>1/|(l:ℝ)+(1/2)|^(2:ℝ)):=(Real.summable_one_div_int_add_rpow _ _).2 (by norm_num)
    apply hP.of_nonneg_of_le (fun l=>by dsimp [g];positivity)
    intro l
    dsimp [g]
    have hp:0 < |(l:ℝ)+1/2| := by
      rw [abs_pos]
      intro H
      have HH:(2*l+1:ℤ)=0:=by exact_mod_cast (show (2:ℝ)*(l:ℝ)+1=0 by linarith)
      omega
    rw [Real.rpow_two]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le
      ((abs_add_le _ _).trans (by norm_num;linarith)) _)
  let C:=4*∑'l:ℤ,g l
  have hC:0≤C:=mul_nonneg (by norm_num) (tsum_nonneg (fun l=>by dsimp [g];positivity))
  refine ⟨C,hC,?_⟩
  intro W v hW N hN R hR z F hFar
  let u:ℝ:=(z.1+z.2*v)/W
  let b:=⌊u⌋
  let shift:ℤ↪ℤ:=⟨fun l=>l-b,by intro i j h;change i-b=j-b at h;omega⟩
  have hRow:∀l:ℤ,cfjlzTubeRelDistance W v l z=|u-(l:ℝ)| := by
    intro l
    unfold cfjlzTubeRelDistance u
    rw [show (z.1+z.2*v)/W-(l:ℝ)=(z.1+z.2*v-(l:ℝ)*W)/W by field_simp [hW.ne'],abs_div,abs_of_pos hW]
  have hShift:∀l:ℤ,1+|(shift l:ℝ)|≤2*(1+cfjlzTubeRelDistance W v l z):=by
    intro l
    have hb:0≤u-(b:ℝ):=sub_nonneg.mpr (Int.floor_le u)
    have hb':u-(b:ℝ)<1:=by change u-(⌊u⌋:ℤ)<1; linarith only [Int.lt_floor_add_one u]
    have H:|(l:ℝ)-(b:ℝ)|≤|(l:ℝ)-u|+1:=by
      calc
        _=|((l:ℝ)-u)+(u-(b:ℝ))| := by congr 1;ring
        _≤_ :=(abs_add_le _ _).trans (by rw [abs_of_nonneg hb];linarith)
    change 1+|((l-b:ℤ):ℝ)|≤_
    push_cast
    rw [hRow,abs_sub_comm u]
    linarith [abs_nonneg ((l:ℝ)-u)]
  have hTerm:∀l∈F,(cfjlzTubeWeight W v N l z)^2≤(R^(2*(N-1)))⁻¹*4*g (shift l):=by
    intro l hl
    let r:=cfjlzTubeRelDistance W v l z
    have hr:R≤r:=hFar l hl
    have hr0:0≤r:=by unfold r cfjlzTubeRelDistance;positivity
    have hRP:0<R:=by linarith
    have hh:1+|(shift l:ℝ)|≤2*(1+r):=hShift l
    have hSq:=pow_le_pow_left₀ (show 0≤1+|(shift l:ℝ)| by positivity) hh 2
    have hN':2*(N-1)+2=2*N:=by omega
    have hP:R^(2*(N-1))≤(1+r)^(2*(N-1)):=pow_le_pow_left₀ hRP.le (by linarith) _
    have hFact:R^(2*(N-1))*(1+|(shift l:ℝ)|)^2≤4*(1+r)^(2*N):=by
      calc
        _≤(1+r)^(2*(N-1))*(2*(1+r))^2:=mul_le_mul hP hSq (by positivity) (by positivity)
        _=4*((1+r)^(2*(N-1))*(1+r)^2):=by rw [mul_pow];ring
        _=_:=by rw [←pow_add,hN']
    unfold cfjlzTubeWeight g
    change (1/(1+r)^N)^2≤_
    rw [div_pow,one_pow,←pow_mul (1+r) N 2,Nat.mul_comm N 2]
    have hden:0<(R^(2*(N-1)))*(1+|(shift l:ℝ)|)^2:=by positivity
    have hh':(R^(2*(N-1)))⁻¹*4*(1/(1+|(shift l:ℝ)|)^2)=4/(R^(2*(N-1))*(1+|(shift l:ℝ)|)^2):=by rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev,one_mul];ring
    rw [hh']
    exact (div_le_div_iff₀ (by positivity) hden).mpr (by simpa using hFact)
  calc
    _≤∑l∈F,(R^(2*(N-1)))⁻¹*4*g (shift l):=Finset.sum_le_sum hTerm
    _=(R^(2*(N-1)))⁻¹*4*∑l∈F.map shift,g l:=by rw [Finset.mul_sum,Finset.sum_map]
    _≤(R^(2*(N-1)))⁻¹*4*(∑'l:ℤ,g l):=mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ (fun l _=>by dsimp [g];positivity)) (by positivity)
    _=_:=by unfold C;ring

end R532.CFJLZSelection
