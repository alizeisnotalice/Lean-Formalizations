module
public import R604.ActualTwoDimensionalPreparedBound

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

/-- Optimizing the literal dimension descent recurrence from k-1 to
k with ceil(N^(1/k)), for every finite nonempty label set. -/
theorem higherDimensional_scale_choice {N k:ℕ}(hN:1≤N)(hk:3≤k):
    ∃r:ℕ,0<r∧
    ((r+1:ℕ):ℝ)^(1-((k:ℝ)-2)/((k:ℝ)-1))*(N:ℝ)^(((k:ℝ)-2)/((k:ℝ)-1))≤
      3*(N:ℝ)^(((k:ℝ)-1)/(k:ℝ))∧
    (N:ℝ)/((r+1:ℕ):ℝ)≤(N:ℝ)^(((k:ℝ)-1)/(k:ℝ)):=by
  let x:ℝ:=(N:ℝ)^(1/(k:ℝ))
  let r:=⌈x⌉₊
  have hK:(3:ℝ)≤k:=by exact_mod_cast hk
  have hN₀:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hX:1≤x:=Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
  have hR:x≤(r:ℝ):=Nat.le_ceil _
  have hR':(r:ℝ)<x+1:=Nat.ceil_lt_add_one (by linarith)
  have hr:0<r:=by
    exact_mod_cast (show (0:ℝ)<r by linarith)
  have hS:((r+1:ℕ):ℝ)≤3*x:=by push_cast;linarith
  let u:ℝ:=((k:ℝ)-2)/((k:ℝ)-1)
  have hu:0<u:=div_pos (by linarith) (by linarith)
  have hu₁:u≤1:=(div_le_one (by linarith)).mpr (by linarith)
  have hComp:(1/(k:ℝ))*(1-u)+u=((k:ℝ)-1)/(k:ℝ):=by
    dsimp [u]
    field_simp [show (k:ℝ)≠0 by linarith,show (k:ℝ)-1≠0 by linarith]
    <;> ring
  refine ⟨r,hr,?_,?_⟩
  · change ((r+1:ℕ):ℝ)^(1-u)*(N:ℝ)^u≤_
    apply (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hS (by linarith)) (by positivity)).trans
    rw [Real.mul_rpow (by norm_num:0≤(3:ℝ)) (by linarith:0≤x)]
    have h3:(3:ℝ)^(1-u)≤3:=(Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith:1-u≤1)).trans_eq (Real.rpow_one _)
    have hX':x^(1-u)=(N:ℝ)^((1/(k:ℝ))*(1-u)):=by
      unfold x;rw [←Real.rpow_mul hN₀.le]
    rw [hX',mul_assoc,←Real.rpow_add hN₀,hComp]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    have hR₁:x≤((r+1:ℕ):ℝ):=by push_cast;linarith
    have hP:(N:ℝ)^(((k:ℝ)-1)/(k:ℝ))*x=(N:ℝ):=by
      unfold x
      rw [←Real.rpow_add hN₀,show ((k:ℝ)-1)/(k:ℝ)+1/(k:ℝ)=1 by field_simp;ring,Real.rpow_one]
    calc
      _=_:=hP.symm
      _≤_:=mul_le_mul_of_nonneg_left hR₁ (by positivity)

theorem higherDimensional_exponent_positive {k:ℕ}(hk:3≤k):
    0<((k:ℝ)-2)/((k:ℝ)-1)∧((k:ℝ)-2)/((k:ℝ)-1)≤1:=by
  have h:3≤(k:ℝ):=by exact_mod_cast hk
  exact ⟨div_pos (by linarith) (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩

end
end R604
