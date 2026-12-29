module
public import R532.OS23.ProjectionBase

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 3500000

/-- Weak projection base above t/2, from the actual two-direction
count alone. Positive loss exponent independent of fixed tube width. -/
theorem actual_projection_base_all {s t σ:ℝ}(hs:0 < s)(hσ:t/2 < σ):
    ∃e:ℝ,0 < e∧∀W:ℝ,0 ≤ W→∃N:ℕ,∀n ≥ N,
      ∀P:Finset GridPoint,P.Nonempty→(P.card:ℝ) ≤ (delta n)^(-(t+e))→
      ∀E:Finset ℝ,E.Nonempty→(∀θ∈E,|θ|≤1)→lineNC (delta n) s ((delta n)^(-e)) E→
      ∃θ∈E,((projectionHigh n θ W ((delta n)^(-σ)) P).card:ℝ) < (delta n)^e*P.card:=by
  let c:=3+8/s
  have hc:0 < c:=by dsimp [c];positivity
  let e:=min (s/8) ((2*σ-t)/(2*c))
  have he:0 < e:=lt_min (by positivity) (div_pos (by linarith) (by positivity))
  let b:=4*e/s
  have hb:0 < b:=by dsimp [b];positivity
  have hb1:b ≤ 1:=by
    apply (div_le_one hs).2
    have h:e ≤ s/8:=min_le_left _ _
    linarith
  have hEC:e*c ≤ (2*σ-t)/2:=by
    have h:e ≤ (2*σ-t)/(2*c):=min_le_right _ _
    have hh: e*(2*c) ≤ 2*σ-t:=(le_div_iff₀ (by positivity)).mp h
    nlinarith
  have hbE:s*b=4*e:=by dsimp [b];field_simp [hs.ne']
  have hbc:3*e+2*b=e*c:=by dsimp [b,c];ring
  let gap:=2*σ-t-3*e-2*b
  have hGap:0 < gap:=by dsimp [gap];linarith
  refine ⟨e,he,?_⟩
  intro W hW
  obtain ⟨N₁,hN₁⟩:=dyadic_poly_eventual he 2 (by norm_num) 0
  obtain ⟨N₂,hN₂⟩:=dyadic_poly_eventual hGap (2*(98*(2*W+3)^2)) (by positivity) 0
  refine ⟨max N₁ N₂,?_⟩
  intro n hn P hP hPbound E hE hEbox hNC
  let d:=delta n
  have hd:0 < d:=delta_pos n
  have hd1:d ≤ 1:=delta_le_one n
  have ha:0 < d^b:=Real.rpow_pos_of_pos hd _
  have ha1:d^b ≤ 1:=Real.rpow_le_one hd.le hd1 hb.le
  have haδ:d ≤ d^b:=by
    exact (by simpa using Real.rpow_le_rpow_of_exponent_ge hd hd1 hb1)
  have hN1:2 ≤ d^(-e):=by simpa using hN₁ n ((le_max_left _ _).trans hn)
  have hN2:2*(98*(2*W+3)^2) ≤ d^(-gap):=by simpa using hN₂ n ((le_max_right _ _).trans hn)
  have hSmall:d^(-e)*(d^b)^s ≤ (d^e)^2/2:=by
    rw [←Real.rpow_mul hd.le,show b*s=4*e by linarith [hbE],←Real.rpow_add hd,←Real.rpow_natCast,←Real.rpow_mul hd.le]
    norm_num
    have hh:2*d^e ≤ 1:=by
      have h:=mul_le_mul_of_nonneg_right hN1 (Real.rpow_nonneg hd.le e)
      rw [←Real.rpow_add hd,neg_add_cancel,Real.rpow_zero] at h
      exact h
    have hEq:d^(-e+4*e)=d^(2*e)*d^e:=by rw [←Real.rpow_add hd];congr 1;ring
    rw [hEq,mul_comm e 2]
    nlinarith only [mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hd.le (2*e))]
  have hBig:98*(2*W+3)^2*P.card < (d^e)^2*(d^b)^2*(d^(-σ))^2:=by
    have hConst:0 < 98*(2*W+3)^2:=by positivity
    have hStrict:98*(2*W+3)^2 < d^(-gap):=lt_of_lt_of_le (by linarith) hN2
    calc
      _ ≤ 98*(2*W+3)^2*d^(-(t+e)):=mul_le_mul_of_nonneg_left hPbound hConst.le
      _ < d^(-gap)*d^(-(t+e)):=mul_lt_mul_of_pos_right hStrict (Real.rpow_pos_of_pos hd _)
      _ = _:=by
        rw [←Real.rpow_add hd,←Real.rpow_natCast (d^e) 2,←Real.rpow_mul hd.le,
          ←Real.rpow_natCast (d^b) 2,←Real.rpow_mul hd.le,←Real.rpow_natCast (d^(-σ)) 2,←Real.rpow_mul hd.le,
          ←Real.rpow_add hd,←Real.rpow_add hd]
        congr 1
        dsimp [gap];ring
  exact projection_base_quantitative (Real.rpow_nonneg hd.le _) hW (Real.rpow_pos_of_pos hd _) (Real.rpow_pos_of_pos hd _) ha ha1 haδ hSmall E P hE hP hEbox hNC hBig

end
end R532.OS23
