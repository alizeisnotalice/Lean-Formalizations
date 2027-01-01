module

public import Gap.Angular.ActualTransitionGaussian

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

/-- Half of the off-diagonal Gaussian absorbs the inverse time of the
high cutoff transition. The other half retains its summable dyadic
majorant, uniformly in the cap and the number of active bands. -/
theorem moving_dual_transition_absorption {a B D A₀ : ℝ} (ha : 0 < a) (hD : 0 ≤ D) (hA₀ : 0 ≤ A₀) :
    ∃ C ≥ 0, ∀ {n : ℕ} (v W : Amb n → ℝ) (μ : Measure (Amb n))
      {s t z z₀ J K y u f : ℝ}, 0 < s → 0 < t → t ≤ 1 → 0 ≤ z₀ → z₀ ≤ z → z₀ ≤ t^(-(1/12:ℝ)) →
      0 ≤ J → 0 ≤ K → 0 ≤ y → 0 ≤ u → ∀ j : ℤ,
      let S := v ⁻¹' Icc ((2:ℝ)^(j-3)*s) ((2:ℝ)^(j+3)*s)
      let T := v ⁻¹' Icc (s/t^18) (2*(s/t^18))
      let m := ∫ x in S∩T,W x ∂μ
      let d (w : ℝ) := max 0 (|(j:ℝ)| * Real.log 2-B-144*Real.log (1+w))
      0 ≤ m → m ≤ K → y^2 ≤ D*((1+(2:ℝ)^j)*J+(2:ℝ)^j*s/t*m) →
      |f| ≤ A₀*(1+z₀)*Real.exp (-a*(d z₀)^2)*y*u →
      |f| ≤ C*(1+z)*Real.sqrt (1+(2:ℝ)^j)*Real.exp (-(a/2)*(d z)^2)*u*
        (Real.sqrt J+Real.sqrt (s*K)*t) := by
  obtain ⟨L,hL,hG⟩ := actual_transition_band_gaussian (a := a/2) (B := B) (P := 2)
    (by positivity) (by norm_num)
  let C := A₀*Real.sqrt D*(1+L)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro n v W μ s t z z₀ J K y u f hs ht ht₁ hz₀ hz₀z hz₀T hJ hK hy hu j S T m d hm hmK hY hF
  let w := Real.sqrt (1+(2:ℝ)^j)
  let Q z := Real.exp (-(a/2)*(d z)^2)
  have hW : 0 ≤ w := Real.sqrt_nonneg _
  have hz := hz₀.trans hz₀z
  have hQ₁ : Q z₀ ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [ha]) (sq_nonneg _))
  have hQ₂ : Q z₀ ≤ Q z := by
    apply Real.exp_le_exp.mpr
    refine mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (le_max_left _ _) (max_le_max_left _ ?_) 2)
      (by linarith only [ha])
    have he := Real.log_le_log (by positivity : 0 < 1+z₀) (by linarith only [hz₀z] : 1+z₀ ≤ 1+z)
    linarith only [he]
  have hSq : Real.exp (-a*(d z₀)^2) = Q z₀*Q z₀ := by unfold Q; rw [← Real.exp_add]; congr 1; ring
  have hθ : Real.sqrt ((2:ℝ)^j*s/t*m) ≤ w*Real.sqrt (s/t)*Real.sqrt m := by
    rw [show (2:ℝ)^j*s/t = (2:ℝ)^j*(s/t) by ring,Real.sqrt_mul (mul_nonneg (by positivity) (div_nonneg hs.le ht.le)),
      Real.sqrt_mul (show 0 ≤ (2:ℝ)^j by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith : (2:ℝ)^j ≤ 1+(2:ℝ)^j))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hY' : y ≤ Real.sqrt D*(w*Real.sqrt J+w*Real.sqrt (s/t)*Real.sqrt m) := by
    have h₀ := (sq_le_sq₀ hy (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt (by positivity)] :
      y^2 ≤ (Real.sqrt (D*((1+(2:ℝ)^j)*J+(2:ℝ)^j*s/t*m)))^2)
    rw [Real.sqrt_mul hD] at h₀
    have hh : Real.sqrt ((1+(2:ℝ)^j)*J+(2:ℝ)^j*s/t*m) ≤
        Real.sqrt ((1+(2:ℝ)^j)*J)+Real.sqrt ((2:ℝ)^j*s/t*m) := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity),add_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      nlinarith only [mul_nonneg (Real.sqrt_nonneg ((1+(2:ℝ)^j)*J)) (Real.sqrt_nonneg ((2:ℝ)^j*s/t*m))]
    rw [Real.sqrt_mul (show 0 ≤ 1+(2:ℝ)^j by positivity)] at hh
    exact h₀.trans (mul_le_mul_of_nonneg_left (hh.trans (add_le_add_right hθ _)) (Real.sqrt_nonneg _))
  have hL' : Q z₀*Real.sqrt m ≤ L*t^2*Real.sqrt m := by
    have hh := hG v W μ hs ht ht₁ hz₀ hz₀T j
    change Q z₀*Real.sqrt m ≤ L*t^(2:ℝ)*Real.sqrt m at hh
    simpa only [Real.rpow_two] using hh
  have hT : t^2*Real.sqrt (s/t)*Real.sqrt m ≤ t*Real.sqrt (s*K) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow,Real.sq_sqrt (div_nonneg hs.le ht.le),Real.sq_sqrt hm,Real.sq_sqrt (mul_nonneg hs.le hK)]
    have ht₀ : t^3 ≤ t^2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) ht₁
    calc
      (t^2)^2*(s/t)*m = t^3*(s*m) := by field_simp [ht.ne']
      _ ≤ t^2*(s*K) := mul_le_mul ht₀ (mul_le_mul_of_nonneg_left hmK hs.le) (mul_nonneg hs.le hm) (sq_nonneg _)
  have hE : Q z₀*(w*Real.sqrt J+w*Real.sqrt (s/t)*Real.sqrt m) ≤
      w*(1+L)*(Real.sqrt J+Real.sqrt (s*K)*t) := by
    have hA := mul_le_mul_of_nonneg_right hQ₁ (mul_nonneg hW (Real.sqrt_nonneg J))
    have hB := (mul_le_mul_of_nonneg_left hL' (mul_nonneg hW (Real.sqrt_nonneg (s/t)))).trans_eq
      (show w*Real.sqrt (s/t)*(L*t^2*Real.sqrt m) = w*L*(t^2*Real.sqrt (s/t)*Real.sqrt m) by ring)
    have hC := hB.trans (mul_le_mul_of_nonneg_left hT (mul_nonneg hW hL.le))
    rw [mul_add,show Q z₀*(w*Real.sqrt (s/t)*Real.sqrt m) = w*Real.sqrt (s/t)*(Q z₀*Real.sqrt m) by ring]
    have hD' := add_le_add hA hC
    have hP := mul_nonneg (mul_nonneg hW hL.le) (Real.sqrt_nonneg J)
    have hQ := mul_nonneg (mul_nonneg hW ht.le) (Real.sqrt_nonneg (s*K))
    nlinarith only [hD',hP,hQ]
  have hp : 0 ≤ 1+z₀ := by positivity
  have hF₁ := hF.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY' (by positivity)) hu)
  rw [hSq] at hF₁
  have hF₂ : |f| ≤ A₀*Real.sqrt D*(1+z₀)*Q z₀*u*
      (Q z₀*(w*Real.sqrt J+w*Real.sqrt (s/t)*Real.sqrt m)) := hF₁.trans_eq (by ring)
  have hFa : A₀*Real.sqrt D*(1+z₀)*Q z₀*u ≤ A₀*Real.sqrt D*(1+z)*Q z*u :=
    mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left (add_le_add_right hz₀z 1) (mul_nonneg hA₀ (Real.sqrt_nonneg _)))
      hQ₂ (Real.exp_nonneg _) (by positivity)) hu
  have hFb : 0 ≤ A₀*Real.sqrt D*(1+z)*Q z*u := by unfold Q; positivity
  exact hF₂.trans ((mul_le_mul hFa hE (by unfold Q w; positivity) hFb).trans_eq (by unfold C w Q; ring))

end YauGap.Geometry
