module
public import R532.ActualRWFourierProfile

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators Interval FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem rwHighMultiplier_weighted (f g:SchwartzMap ℝ ℂ)(h₀:f 0=g 0):
    ∃C:ℝ,0<C∧∀S≥1,∀w:ℝ,w≠0→
      (1+1/|w|)*‖f w-g (S*w)‖^2≤ C*S/(1+|w|)^2:=by
  obtain ⟨B,hB,hf⟩:=rwSchwartz_weight_bound f
  obtain ⟨D,hD,hg⟩:=rwSchwartz_weight_bound g
  let A:=1+SchwartzMap.seminorm ℝ 0 1 f+SchwartzMap.seminorm ℝ 0 1 g+B+D
  have hA:0<A:=by dsimp[A];positivity
  have hA₁:SchwartzMap.seminorm ℝ 0 1 f+SchwartzMap.seminorm ℝ 0 1 g≤A:=by
    dsimp[A];linarith
  have hA₂:B+D≤A:=by
    dsimp[A]
    have hF:0≤SchwartzMap.seminorm ℝ 0 1 f:=by positivity
    have hG:0≤SchwartzMap.seminorm ℝ 0 1 g:=by positivity
    linarith
  refine ⟨8*A^2,by positivity,?_⟩
  intro S hS w hw
  have hW:0< |w|:=abs_pos.mpr hw
  have hS0:0<S:=zero_lt_one.trans_le hS
  have hSW:|S*w| =S*|w|:=by rw [abs_mul,abs_of_pos hS0]
  have hwD:0<1+|w|:=by positivity
  have h1:|w| ≤S*|w|:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hS) (abs_nonneg w)]
  have hL:‖f w-g (S*w)‖ ≤A*S*|w|:=by
    have hF:‖f w-f 0‖ ≤(SchwartzMap.seminorm ℝ 0 1 f)*|w|:=by
      simpa only [sub_zero,Real.norm_eq_abs] using
        (SchwartzMap.norm_sub_le_seminorm_mul_norm ℝ f (x:=0) (y:=w))
    have hG:‖g (S*w)-g 0‖ ≤(SchwartzMap.seminorm ℝ 0 1 g)*(S*|w|):=by
      simpa only [sub_zero,Real.norm_eq_abs,hSW] using
        (SchwartzMap.norm_sub_le_seminorm_mul_norm ℝ g (x:=0) (y:=S*w))
    calc
      ‖f w-g (S*w)‖ =‖(f w-f 0)-(g (S*w)-g 0)‖:=by rw [h₀];congr 1;ring
      _≤ ‖f w-f 0‖+‖g (S*w)-g 0‖:=norm_sub_le _ _
      _≤(SchwartzMap.seminorm ℝ 0 1 f)*(S*|w|)+(SchwartzMap.seminorm ℝ 0 1 g)*(S*|w|):=
        add_le_add (hF.trans (mul_le_mul_of_nonneg_left h1 (by positivity))) hG
      _=(SchwartzMap.seminorm ℝ 0 1 f+SchwartzMap.seminorm ℝ 0 1 g)*(S*|w|):=by ring
      _≤A*S*|w|:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_right hA₁ (by positivity)
  have hDcy:(1+|w|)*‖f w-g (S*w)‖ ≤A:=by
    calc
      _≤(1+|w|)*(‖f w‖+‖g (S*w)‖):=mul_le_mul_of_nonneg_left (norm_sub_le _ _) hwD.le
      _=(1+|w|)*‖f w‖+(1+|w|)*‖g (S*w)‖:=by ring
      _≤B+D:=add_le_add (hf w) ((mul_le_mul_of_nonneg_right
        (show 1+|w| ≤1+|S*w| by rw [hSW];exact add_le_add le_rfl h1) (norm_nonneg _)).trans (hg _))
      _≤A:=hA₂
  apply (le_div_iff₀ (sq_pos_of_pos hwD)).2
  by_cases hSmall:S*|w| ≤1
  · have hW1:|w| ≤1:=h1.trans hSmall
    have hSq:(1+|w|)^2≤4:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hW1) (show 0≤3+|w| by positivity)]
    have hN:‖f w-g (S*w)‖^2≤(A*S*|w|)^2:=pow_le_pow_left₀ (norm_nonneg _) hL 2
    have hU:0≤1+1/|w|:=by positivity
    have hR: (1+1/|w|)*(A*S*|w|)^2=A^2*S^2*(|w|^2+|w|):=by
      field_simp [hW.ne'] <;> ring
    have hWsq:|w|^2+|w| ≤2*|w|:=by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hW1) hW.le]
    calc
      _≤((1+1/|w|)*(A*S*|w|)^2)*4:=mul_le_mul
        (mul_le_mul_of_nonneg_left hN hU) hSq (by positivity) (by positivity)
      _=4*(A^2*S^2)*(|w|^2+|w|):=by rw [hR];ring
      _≤4*(A^2*S^2)*(2*|w|):=mul_le_mul_of_nonneg_left hWsq (by positivity)
      _=8*A^2*S*(S*|w|):=by ring
      _≤8*A^2*S*1:=mul_le_mul_of_nonneg_left hSmall (by positivity)
      _=_:=mul_one _
  · have hInv:1/|w| ≤S:=(div_le_iff₀ hW).2 (le_of_lt (not_le.mp hSmall))
    have hU:1+1/|w| ≤2*S:=by linarith
    have hSq:=pow_le_pow_left₀ (show 0≤(1+|w|)*‖f w-g (S*w)‖ by positivity) hDcy 2
    calc
      _=(1+1/|w|)*((1+|w|)*‖f w-g (S*w)‖)^2:=by ring
      _≤(2*S)*A^2:=mul_le_mul hU hSq (by positivity) (by positivity)
      _≤8*A^2*S:=by nlinarith only [show 0≤A^2*S by positivity]

theorem rwHighProfile_multiplier (f g:SchwartzMap ℝ ℂ)(hMass:(∫x,f x)=∫x,g x):
    ∃C:ℝ,0<C∧∀δ:ℝ,∀hδ:0<δ,∀S:ℝ,∀hS:1≤S,∀ξ:ℝ,ξ≠0→
      (1+1/|δ*ξ|)*‖(𝓕 (rwHighProfile f g δ S hδ (zero_lt_one.trans_le hS))) ξ‖^2≤
        C*S*δ^2/(1+|δ*ξ|)^2:=by
  obtain ⟨C,hC,H⟩:=rwHighMultiplier_weighted (𝓕 f) (𝓕 g)
    (by rw [rwSchwartz_fourier_zero,rwSchwartz_fourier_zero,hMass])
  refine ⟨C,hC,?_⟩
  intro δ hδ S hS ξ hξ
  rw [rwHighProfile_fourier,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ,mul_pow]
  calc
    _=δ^2*((1+1/|δ*ξ|)*‖(𝓕 f) (δ*ξ)-(𝓕 g) (S*(δ*ξ))‖^2):=by ring
    _≤δ^2*(C*S/(1+|δ*ξ|)^2):=mul_le_mul_of_nonneg_left (H S hS (δ*ξ) (mul_ne_zero hδ.ne' hξ)) (by positivity)
    _=_:=by ring

end
end R532
